import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s19302 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9297996766251510611992) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 909832139498405930) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139655) (lf 7674728333653995716650) (lf 44535523139655) (lf 44535523139655)) (lf 16980599027)) (node (node (lf 2885804043) (lf 1080956277062467624) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688749) (lf 8707493781512778776584) (lf 62125695688749) (lf 62125695688749)) (node (lf 696345) (lf 8707755023276515573828) (lf 696345) (lf 696345)) (lf 3326221)) (node (node (lf 10182981046450943836164) (lf 8855392014166615818286) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 7231889365801174908940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852564549) (lf 3359067)) (node (node (lf 103914386137229) (lf 945860934235734024) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564859) (lf 8707628904894762926116) (lf 1564859) (lf 1564859)) (lf 7449731119) (lf 138549404860460))) (node (node (node (lf 1335435) (lf 9298239960631389061144) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 860288695843356722) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1974481) (lf 1062952873400696880) (lf 1974481) (lf 1974481)) (lf 114852675792889672658419772)) (node (node (lf 42334217805837) (lf 100060658843692) (lf 42334217805837) (lf 42334217805837)) (node (lf 11289920813158002606098) (lf 8707610875103090622472) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 51132995575837) (lf 3227941)) (node (node (lf 14429659287) (lf 7822284280641524072506) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 8117396131735627300876) (lf 12953526441) (lf 12953526441)) (lf 1892551) (lf 3457393)) (node (node (lf 104463940632718) (lf 1098983321835044876) (lf 104463940632718) (lf 104463940632718)) (node (lf 1614019) (lf 7305757420083579682852) (lf 1614019) (lf 1614019)) (lf 16175194349) (lf 1080966176089964602))) (node (node (node (lf 13221568645) (lf 9297996768450533867548) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 990896933730746424) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 7305757427780161077298) (lf 46734814781461) (lf 46734814781461)) (lf 115457138689183988937637950)) (node (node (lf 13892706443) (lf 1135012667535654956) (lf 13892706443) (lf 13892706443)) (node (lf 16443220147) (lf 8707691939896383438856) (lf 16443220147) (lf 16443220147)) (lf 17181671632) (lf 3326257)) (node (node (lf 101165338640520) (lf 8855401031261475225664) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150620029082) (lf 9002920912068589207564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7181262891) (lf 3506557)) (node (node (lf 88255274378863047984037892) (lf 860278799299035172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294601) (lf 8707854084876131860516) (lf 4765294601) (lf 4765294601)) (lf 16443662515) (lf 756688303235072024))) (node (node (node (lf 13355835527) (lf 1134999473395957800) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 936859785985917002) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 8707854095871248138296) (lf 990909030104334484) (lf 990909030104334484)) (lf 8658034801)) (node (node (lf 5570453523) (lf 1135026961187029036) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675520901268) (lf 6272559594774731063308) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 1876163) (lf 3473729)) (node (node (lf 14698373275) (lf 105012756471820) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227884572) (lf 7674728321559367811092) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 110016382146554406048989228) (lf 92369915838504)) (node (node (lf 127005338443943) (lf 860285396503117862) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162635) (lf 8707755006783841157158) (lf 59928820162635) (lf 59928820162635)) (lf 8121147479) (lf 83570937135128)))) (node (node (node (node (lf 155655) (lf 864774699392434200) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 1098983323848310826) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967755) (lf 9002902914162754109482) (lf 131405666967755) (lf 131405666967755)) (lf 16846315739)) (node (node (lf 9597722763) (lf 837765192095219756) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605737) (lf 738665108900970504) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133398278219) (lf 8707800059272789360708) (lf 51133398278219) (lf 51133398278219)) (lf 3293461)) (node (node (lf 14295408787) (lf 7084387493895012302902) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023607) (lf 828739301008605196) (lf 66524816023607) (lf 66524816023607)) (lf 2007269) (lf 3539291)) (node (node (lf 846763051944411276) (lf 860277698176778252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222010417) (lf 891802890870849572) (lf 35738222010417) (lf 35738222010417)) (lf 16175194287) (lf 95668450983982))) (node (node (node (lf 7158066364012550996100) (lf 783712100156801052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 909832140035276850) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 990899676335603760) (lf 120410953392339) (lf 120410953392339)) (lf 139105067180253)) (node (node (lf 10537246853) (lf 1135007169977434156) (lf 10537246853) (lf 10537246853)) (node (lf 16308953267) (lf 8707628889501600137224) (lf 16308953267) (lf 16308953267)) (lf 16980353243) (lf 3162407)) (node (node (lf 14429642887) (lf 954865383637680186) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 7453331359479384997900) (lf 1531963) (lf 1531963)) (lf 16577781927) (lf 3228021)) (node (node (lf 1335331) (lf 105013292957716) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 9002857874867945439268) (lf 1613893) (lf 1613893)) (lf 17248952529) (lf 1080971125838446656))) (node (node (node (lf 11074183301) (lf 9298023790048298139676) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 909832140706365500) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704818709) (lf 8707709980683172020280) (lf 5704818709) (lf 5704818709)) (lf 2105535)) (node (node (lf 14026924173) (lf 131948912148524) (lf 14026924173) (lf 14026924173)) (node (lf 12685090981) (lf 9002857859474782650376) (lf 12685090981) (lf 12685090981)) (lf 2097360) (lf 3277107)) (node (node (lf 3959660571) (lf 1080969471739166784) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 8707601874500905631764) (lf 35738222026797) (lf 35738222026797)) (lf 15906726059) (lf 3441023)) (node (node (lf 15369314469) (lf 860288694903832612) (lf 15369314469) (lf 15369314469)) (node (lf 663621) (lf 8707628905994274553894) (lf 663621) (lf 663621)) (lf 16846315699) (lf 8855193843688383250456))) (node (node (node (lf 7305658333200028598407) (lf 8855220874082240544808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 990906280049344592) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 8117450201319434911804) (lf 1761367) (lf 1761367)) (lf 2105597)) (node (node (lf 14161191059) (lf 7084369475098456277038) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 8707529812508821061644) (lf 31339772796967) (lf 31339772796967)) (lf 1892547) (lf 3178821)) (node (node (lf 33537319477269) (lf 134153237332063) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091067) (lf 8707773011286746021908) (lf 16980091067) (lf 16980091067)) (lf 139104396091627) (lf 100066497314860)) (node (node (lf 8486285992611741450374) (lf 891817740720455718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 1062942977795948586) (lf 42336231399437) (lf 42336231399437)) (lf 16577880247) (lf 783709903146827800)))) (node (node (node (node (lf 1138821) (lf 1080947480969445400) (lf 1138821) (lf 1138821)) (node (lf 828755251310133384) (lf 103360468844592) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1071971074416623758) (lf 846777889042399280) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16846119099)) (node (node (lf 11476787339) (lf 954858784151683116) (lf 11476787339) (lf 11476787339)) (node (lf 11215908654132681343016) (lf 7231862342004387381256) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1126020867820241050) (lf 3391773)) (node (node (lf 14295408773) (lf 7600923349557583544374) (lf 14295408773) (lf 14295408773)) (node (lf 35737953443865) (lf 936825693676109836) (lf 35737953443865) (lf 35737953443865)) (lf 15906676933) (lf 3260771)) (node (node (lf 221207) (lf 860285394758287372) (lf 221207) (lf 221207)) (node (lf 96718788228421268019740704) (lf 6936804524210208047140) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040911023) (lf 1080959579020197934))) (node (node (node (lf 1409392645) (lf 1080949679992438812) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981793255562) (lf 1062954527366152242) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929188018558074372242) (lf 1062958370958917680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104664527069)) (node (node (lf 3154239495) (lf 1080966172666970156) (lf 3154239495) (lf 3154239495)) (node (lf 133603213631667) (lf 891787497708060680) (lf 133603213631667) (lf 133603213631667)) (lf 16980353237) (lf 3244331)) (node (node (lf 13745439023113) (lf 1135009369001230394) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 9002857861673805905932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131956832239784) (lf 3252619)) (node (node (lf 417827) (lf 882810540257738772) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 8117450188125295378468) (lf 125357547602052) (lf 125357547602052)) (lf 7852679251) (lf 1135020366734786638))) (node (node (node (lf 2617319431) (lf 837761893560320040) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350157) (lf 1098983325056270396) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327135043605) (lf 8117450199120411656248) (lf 64327135043605) (lf 64327135043605)) (lf 2023663)) (node (node (lf 114358739894408) (lf 113257751363628) (lf 114358739894408) (lf 114358739894408)) (node (lf 16443187365) (lf 8707745983091911983112) (lf 16443187365) (lf 16443187365)) (lf 827459) (lf 3506487)) (node (node (lf 10537361555) (lf 116556286296140) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 8707628896098669903892) (lf 68723570860077) (lf 68723570860077)) (lf 15772246187) (lf 107212584615960)) (node (node (lf 30239321546759) (lf 909832139095752740) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081294923) (lf 1062940778772693030) (lf 50033081294923) (lf 50033081294923)) (lf 13724936103172250681444) (lf 837753097467297816))) (node (node (node (lf 11342520455) (lf 7084387486198430908456) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971407) (lf 1098993770618060882) (lf 131403384971407) (lf 131403384971407)) (node (lf 135254360244374) (lf 9002902924058358759484) (lf 135254360244374) (lf 135254360244374)) (lf 2105537)) (node (node (lf 14161240211) (lf 7822257252446690033710) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 6936714439023520940044) (lf 101717107957927) (lf 101717107957927)) (lf 1990851) (lf 3162443)) (node (node (lf 85837127537679366701088780) (lf 860280996443275272) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 8707610890496253411364) (lf 16980091037) (lf 16980091037)) (lf 131957302051044) (lf 10939367468)) (node (node (lf 26940786663461) (lf 990896932522786854) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 7231952432688632627242) (lf 59928820162629) (lf 59928820162629)) (lf 1112522164304265398) (lf 7084369463003828371480)))) (node (node (node (node (lf 1138823) (lf 7896161310237346398232) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 115461539381296) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583965261) (lf 1062950674377408560) (lf 7583965261) (lf 7583965261)) (lf 70926889492541)) (node (node (lf 13624500363) (lf 95665565057068) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 8707601867903835865096) (lf 1466419) (lf 1466419)) (lf 68725718605901) (lf 3473695)) (node (node (lf 5838921751) (lf 9298023804341949300790) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 6936804511016068513804) (lf 12953526455) (lf 12953526455)) (lf 1892455) (lf 3309933)) (node (node (lf 1564827) (lf 909832137485139980) (lf 1564827) (lf 1564827)) (node (lf 140750441922744) (lf 7674674287159932289060) (lf 140750441922744) (lf 140750441922744)) (lf 70926084186161) (lf 864793393975787578))) (node (node (node (lf 4630683653) (lf 8855220867485170778140) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350187) (lf 891817741928415288) (lf 33538393350187) (lf 33538393350187)) (node (lf 5704933445) (lf 1098992666072973360) (lf 5704933445) (lf 5704933445)) (lf 9445872513900345131228)) (node (node (lf 1171591) (lf 963875879145439276) (lf 1171591) (lf 1171591)) (node (lf 12416606357) (lf 6936804508817045258248) (lf 12416606357) (lf 12416606357)) (lf 1135028616763703452) (lf 3457327)) (node (node (lf 3825410069) (lf 927847084408291392) (lf 3825410069) (lf 3825410069)) (node (lf 102816351084699) (lf 8707745985290935238668) (lf 102816351084699) (lf 102816351084699)) (lf 16107995304) (lf 3219847)) (node (node (lf 1466531) (lf 945860935041040404) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 9002902910864219226148) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7718199347) (lf 702645107706527768))) (node (node (node (lf 10134560903) (lf 954855485616783400) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 945863686705791044) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704470319253) (lf 7674755362948341383224) (lf 134704470319253) (lf 134704470319253)) (lf 2105473)) (node (node (lf 1204243) (lf 116556286296108) (lf 1204243) (lf 1204243)) (node (lf 16443220117) (lf 8707754990291166740488) (lf 16443220117) (lf 16443220117)) (lf 106994141370981130044981282) (lf 3350935)) (node (node (lf 12550627475) (lf 131949449314380) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 1098959680723877908) (lf 68723839311901) (lf 68723839311901)) (lf 68727060930605) (lf 783715955829489692)) (node (node (lf 88859811120685952419553314) (lf 1062954526426628132) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 981897982089117834) (lf 8707691956389057855526) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980549875) (lf 954846689523761176))) (node (node (node (lf 11342651529) (lf 8043645199630836695080) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664260750) (lf 6789032397843495747592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 991319) (lf 8707800054874742849596) (lf 991319) (lf 991319)) (lf 3211529)) (node (node (lf 46731190542357) (lf 8855301942174068244526) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 8707601870102859120652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876069) (lf 3162451)) (node (node (lf 86322065875085) (lf 860290892048072712) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 6936741473815424745508) (lf 516155) (lf 516155)) (lf 1957999) (lf 119857706909740)) (node (node (lf 31339370061861) (lf 860285396771553322) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132458639373) (lf 7305757423382114566186) (lf 51132458639373) (lf 51132458639373)) (lf 2056315) (lf 8855256894083166552088))))) (node (node (node (node (node (lf 155653) (lf 864774696439644184) (lf 155653) (lf 155653)) (node (lf 101716168335497) (lf 936853737262678058) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 8707746001783609655338) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980599019)) (node (node (lf 2885902347) (lf 1080956277599633448) (lf 2885902347) (lf 2885902347)) (node (lf 35737416622121) (lf 6051198663690790535176) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120868889) (lf 9002902928456405270596) (lf 8120868889) (lf 8120868889)) (lf 3178773)) (node (node (lf 10182981046451145187332) (lf 8855419035764380090414) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515577) (lf 7674611223571009454092) (lf 1515577) (lf 1515577)) (lf 7852564517) (lf 3391835)) (node (node (lf 121506572181645) (lf 990896930509520904) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 828752495148138532) (lf 1564855) (lf 1564855)) (lf 16175194347) (lf 819750800632234030))) (node (node (node (lf 1597579) (lf 756690502258327580) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 860290894866645042) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1728595) (lf 891820483057057840) (lf 1728595) (lf 1728595)) (lf 114852675792889672658288700)) (node (node (lf 9887797121271134789642) (lf 954863182198259756) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11289920815357025861650) (lf 6936741458422261956616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 68725718556701) (lf 3260709)) (node (node (lf 12282159251) (lf 8855301948771138011194) (lf 12282159251) (lf 12282159251)) (node (lf 12953526425) (lf 8707691942095406694412) (lf 12953526425) (lf 12953526425)) (lf 1892519) (lf 3482023)) (node (node (lf 2214830105) (lf 860277698713649172) (lf 2214830105) (lf 2214830105)) (node (lf 1630403) (lf 7453331372673524531236) (lf 1630403) (lf 1630403)) (lf 16175194321) (lf 1135009371618508858))) (node (node (node (lf 10000375941) (lf 7822284264148849655836) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 1062954527768805432) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135158293) (lf 7231970454783723536440) (lf 64327135158293) (lf 64327135158293)) (lf 2105595)) (node (node (lf 11745222791) (lf 116553870311468) (lf 11745222791) (lf 11745222791)) (node (lf 12013838485) (lf 7231970428395444469768) (lf 12013838485) (lf 12013838485)) (lf 1802448) (lf 3162419)) (node (node (lf 101165338624136) (lf 963875881427320896) (lf 101165338624136) (lf 101165338624136)) (node (lf 9224227824150619963546) (lf 8707800028486463782924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040960235) (lf 3539325)) (node (node (lf 10773348921001831055364) (lf 860280998322323492) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 663623) (lf 9003074047650059616292) (lf 663623) (lf 663623)) (lf 16577880275) (lf 6420223625954293252120))) (node (node (node (lf 11208417415) (lf 7084333443002902364200) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 945866985240674378) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098995421161226388) (lf 7305793462074738245692) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8658034753)) (node (node (lf 10134659219) (lf 131949449314348) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476094877844) (lf 6936642381429482881036) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 1876131) (lf 3506497)) (node (node (lf 8043618171440365453450) (lf 105014501302310) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900736126696652828) (lf 7748515297854340235284) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 110016824881924623630434348) (lf 864783498371137576)) (node (node (lf 127005875314855) (lf 860288695038050342) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921869) (lf 846770192460939306) (lf 44535388921869) (lf 44535388921869)) (lf 8121147447) (lf 1134990677302935576)))) (node (node (node (node (lf 155659) (lf 9298023787849274884120) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 105015306240048) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967751) (lf 8707800044979138199594) (lf 131405666967751) (lf 131405666967751)) (lf 16846315707)) (node (node (lf 10403029131) (lf 864786790262095916) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 6567779555349635563528) (lf 62125695672361) (lf 62125695672361)) (node (lf 104576584825608357357961242) (lf 9002956971651933814852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326229)) (node (node (lf 10537345173) (lf 7822257256844736544822) (lf 10537345173) (lf 10537345173)) (node (lf 31339772715033) (lf 846753699786522636) (lf 31339772715033) (lf 31339772715033)) (lf 1876165) (lf 3318163)) (node (node (lf 990895282651873428) (lf 860278797688422412) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96718788228421268288241712) (lf 936838887815643172) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16040943823) (lf 954858789453594670))) (node (node (node (lf 1089541) (lf 864776894657429532) (lf 1089541) (lf 1089541)) (node (lf 129205167022219) (lf 936853737799548978) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092925651) (lf 1062957271447273520) (lf 133605092925651) (lf 133605092925651)) (lf 139105067180221)) (node (node (lf 85771370446980) (lf 864793387331960876) (lf 85771370446980) (lf 85771370446980)) (node (lf 12550824083) (lf 828737101985349640) (lf 12550824083) (lf 12550824083)) (lf 14832853149) (lf 3211559)) (node (node (lf 14429905047) (lf 9298113878533520130106) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 7674692288364302270476) (lf 33539064487979) (lf 33539064487979)) (lf 15503777959) (lf 3277173)) (node (node (lf 303139) (lf 860285395295158292) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 7305793448880598712356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1153054011731837136) (lf 1135012670153392192))) (node (node (node (lf 13221666949) (lf 9298113862040845713436) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350181) (lf 936853738470637628) (lf 33538393350181) (lf 33538393350181)) (node (lf 7852433429) (lf 7305793459875714990136) (lf 7852433429) (lf 7852433429)) (lf 2056439)) (node (node (lf 14026924169) (lf 8053686316) (lf 14026924169) (lf 14026924169)) (node (lf 12685090965) (lf 7305793433487435923464) (lf 12685090965) (lf 12685090965)) (lf 843877) (lf 3309875)) (node (node (lf 6107144219) (lf 9298239982621621616704) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 747678905225494548) (lf 35738222026781) (lf 35738222026781)) (lf 16040943819) (lf 3506559)) (node (node (lf 1026913085091496068) (lf 860290893927120932) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436383241) (lf 801731996492890150) (lf 5436383241) (lf 5436383241)) (lf 16309182643) (lf 756688308335345688))) (node (node (node (lf 1122313) (lf 783718702192640040) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 1098992671106433104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135254360342726) (lf 8707746011679214305340) (lf 135254360342726) (lf 135254360342726)) (lf 17249050817)) (node (node (lf 12013723795) (lf 7822239238048180518958) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508531) (lf 6272631652368769122316) (lf 65424767508531) (lf 65424767508531)) (lf 1892515) (lf 3260741)) (node (node (lf 33537050976269) (lf 860268901815189512) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559197) (lf 9002956945263654748180) (lf 12953559197) (lf 12953559197)) (lf 139104396091621) (lf 102265520603180)) (node (node (lf 8486322021408760414342) (lf 909832139229970470) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625469003) (lf 6936777505910978658346) (lf 59929625469003) (lf 59929625469003)) (lf 16577781975) (lf 8855220865286147522584)))) (node (node (node (node (lf 1204357) (lf 83570937397272) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 107764957872176) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 882806686598234160) (lf 1712209) (lf 1712209)) (lf 2072701)) (node (node (lf 13624270987) (lf 963865983540641836) (lf 13624270987) (lf 13624270987)) (node (lf 91882494649641645491191848) (lf 7305649318299359805448) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1126020867820175514) (lf 3490077)) (node (node (lf 7822122132367603810436) (lf 7822284278442500816950) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524816023593) (lf 990868890009862156) (lf 66524816023593) (lf 66524816023593)) (lf 15906676901) (lf 3309923)) (node (node (lf 86441664369572614215221262) (lf 860288693293219852) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151800) (lf 7231952429390097743908) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040714415) (lf 95668451344430))) (node (node (node (lf 2483134469) (lf 85769960390684) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578863022218) (lf 1098983324385181746) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206032956583854226) (lf 1062960569982206000) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139104664527037)) (node (node (lf 5301723143) (lf 105558217064492) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 936823494652854280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 14832803997) (lf 3260715)) (node (node (lf 31338296188949) (lf 1080969471202000960) (lf 31338296188949) (lf 31338296188949)) (node (lf 94905178124558541550600218) (lf 7305793435686459179020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 131956832239784) (lf 3424633)) (node (node (lf 1351843) (lf 891817739512496148) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 8707745998485074772004) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7852679219) (lf 1135026963804553306))) (node (node (node (lf 4764803079) (lf 864783491727196200) (lf 4764803079) (lf 4764803079)) (node (lf 59927477755949) (lf 891820491177246788) (lf 59927477755949) (lf 59927477755949)) (node (lf 134705007206611) (lf 8707746009480191049784) (lf 134705007206611) (lf 134705007206611)) (lf 2023615)) (node (node (lf 13959807116) (lf 1135020364117164076) (lf 13959807116) (lf 13959807116)) (node (lf 16443187349) (lf 9002893888271801679880) (lf 16443187349) (lf 16443187349)) (lf 876647) (lf 3359035)) (node (node (lf 10537361547) (lf 1080981565829988428) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 882786895388868628) (lf 68723570860061) (lf 68723570860061)) (lf 9224444023324234301610) (lf 783715955561054232)) (node (node (lf 56628540153895) (lf 936853736860024868) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829040082955) (lf 1098969576328527910) (lf 58829040082955) (lf 58829040082955)) (lf 13724918087124272316500) (lf 864774695634173976))) (node (node (node (lf 92919001325703) (lf 8855274917277769089064) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 1099008064269221996) (lf 131403384938639) (lf 131403384938639)) (node (lf 712789) (lf 7748542341442337062972) (lf 712789) (lf 712789)) (lf 3162371)) (node (node (lf 14161436819) (lf 8855274920576303972398) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 7231862344203410636812) (lf 101717107957911) (lf 101717107957911)) (lf 1990819) (lf 3359055)) (node (node (lf 85837127663781805736280076) (lf 105012487651336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 9002758795676143108132) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 138554573168874) (lf 113260637044780)) (node (node (lf 31338833174565) (lf 1062954526560845862) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388872717) (lf 7674674290458467172394) (lf 44535388872717) (lf 44535388872717)) (lf 70926621122617) (lf 819738700165857304)))) (node (node (node (node (lf 1204359) (lf 954846691940007960) (lf 1204359) (lf 1204359)) (node (lf 32438613270539) (lf 120959097602096) (lf 32438613270539) (lf 32438613270539)) (node (lf 16174948559) (lf 882808885621522480) (lf 16174948559) (lf 16174948559)) (lf 68727329366109)) (node (node (lf 7453250302387237781643) (lf 1135002771930857516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 9002749773083725561864) (lf 32439284424723) (lf 32439284424723)) (lf 51133398229021) (lf 3490079)) (node (node (lf 10268893331) (lf 100063611813942) (lf 10268893331) (lf 10268893331)) (node (lf 12416639145) (lf 7231952416195958210572) (lf 12416639145) (lf 12416639145)) (lf 6912794663) (lf 3342701)) (node (node (lf 1237135) (lf 945860934504169484) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 8707691955289546227748) (lf 565315) (lf 565315)) (lf 62129722499121) (lf 102265520750650))) (node (node (node (lf 4630814725) (lf 7084387479601361141788) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 909832140437930040) (lf 26941055131661) (lf 26941055131661)) (node (lf 7852433491) (lf 1062970465587003440) (lf 7852433491) (lf 7852433491)) (lf 9445872513900345131196)) (node (node (lf 1433743) (lf 981890277923356716) (lf 1433743) (lf 1433743)) (node (lf 16443187379) (lf 7231952413996934955016) (lf 16443187379) (lf 16443187379)) (lf 778331) (lf 3178801)) (node (node (lf 3825410057) (lf 8855392024062220468288) (lf 3825410057) (lf 3825410057)) (node (lf 138001260109995) (lf 8707754992490189996044) (lf 138001260109995) (lf 138001260109995)) (lf 1925227) (lf 3375485)) (node (node (lf 1351717) (lf 990896931314827284) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 8117477209723059650596) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577896691) (lf 6862891440528599253016))) (node (node (node (lf 11208302727) (lf 981877083783659560) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 990899682979577924) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206597) (lf 8117477220718175928376) (lf 134705007206597) (lf 134705007206597)) (lf 8658067577)) (node (node (lf 3422724115) (lf 1135023662652096556) (lf 3422724115) (lf 3422724115)) (node (lf 16443023509) (lf 9002902895471056437256) (lf 16443023509) (lf 16443023509)) (lf 1892581) (lf 3375425)) (node (node (lf 14698111123) (lf 138546787582028) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 7674674278363839266836) (lf 68723570745373) (lf 68723570745373)) (lf 62129722466349) (lf 837759151358033948)) (node (node (lf 88859811084653856798556166) (lf 1098983323445657636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 7305793449980110340134) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980549861) (lf 963853888912719896))) (node (node (node (lf 756688309476966532) (lf 8855301938875533361192) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664227982) (lf 6936606350433440595976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 712729) (lf 8707854098070271393852) (lf 712729) (lf 712729)) (lf 3293449)) (node (node (lf 10182728842672787832836) (lf 864786794020339758) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925158) (lf 8707610877302113878028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7852630117) (lf 3277139)) (node (node (lf 121506572230805) (lf 882810539452432392) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 7231889378995314442276) (lf 516151) (lf 516151)) (lf 7584211023) (lf 131952334995500)) (node (node (lf 26940786647049) (lf 860288695306485802) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 7674692304856976687146) (lf 59928551661581) (lf 59928551661581)) (lf 8389615707) (lf 819738703118647320))))) (node (node (node (node (node (lf 286725) (lf 7600923333064909127704) (lf 286725) (lf 286725)) (node (lf 12416524455) (lf 945860936517435434) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929432590) (lf 7453376411968333201450) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980599003)) (node (node (lf 5033517067) (lf 9298239969427482083368) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688745) (lf 7674512142180183867400) (lf 62125695688745) (lf 62125695688745)) (node (lf 991257) (lf 7674755369545411149892) (lf 991257) (lf 991257)) (lf 3195157)) (node (node (lf 10268876947) (lf 1080959576134516782) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558569) (lf 8117333081340843999244) (lf 35737953558569) (lf 35737953558569)) (lf 6778560549) (lf 3473755)) (node (node (lf 121508719730837) (lf 1098983321566609416) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 846766893926055972) (lf 1564847) (lf 1564847)) (lf 16175194343) (lf 837765199141748782))) (node (node (node (lf 1335443) (lf 7084306414808068325404) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 882810542271004722) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 909834881834975280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 114852675792889672121417788)) (node (node (lf 9887797121271134789636) (lf 1080963973643681836) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12550856883) (lf 7231889363602151653384) (lf 12550856883) (lf 12550856883)) (lf 68725718491165) (lf 3309861)) (node (node (lf 14429642899) (lf 864793391090106426) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 7231970430594467725324) (lf 12416524441) (lf 12416524441)) (lf 16040911047) (lf 3539313)) (node (node (lf 4362346525) (lf 860278798225293332) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 7674692301558441803812) (lf 1663171) (lf 1663171)) (lf 17248952557) (lf 954868679756505152))) (node (node (node (lf 11074117765) (lf 8855301932278463594524) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 1098983324787834936) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241820741) (lf 7305757431078695960632) (lf 6241820741) (lf 6241820741)) (lf 2105591)) (node (node (lf 13892968591) (lf 117653516156972) (lf 13892968591) (lf 13892968591)) (node (lf 16443138213) (lf 7305757404690416893960) (lf 16443138213) (lf 16443138213)) (lf 2097372) (lf 3195187)) (node (node (lf 1269787) (lf 9298122889031309770816) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 8707854071681992327180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846266603) (lf 3359103)) (node (node (lf 10773348923200854310916) (lf 105014366699556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436399625) (lf 765703199339659302) (lf 5436399625) (lf 5436399625)) (lf 16577880243) (lf 6715371531134182948888))) (node (node (node (lf 13355901063) (lf 7600842277067709333544) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 1062960575552520266) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002017000365523092) (lf 7453367414664683094076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8657969217)) (node (node (lf 10403094675) (lf 1135039055815114796) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675118133396) (lf 7231790286609372577804) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 1925351) (lf 3522881)) (node (node (lf 1286173) (lf 105014769737770) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 8707745989688981749780) (lf 12953559227) (lf 12953559227)) (lf 110016824868412175078228012) (lf 1134999476013858856)) (node (node (lf 6715398561535624495238) (lf 860290894061338662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458688581) (lf 882798990016774186) (lf 51132458688581) (lf 51132458688581)) (lf 7986667575) (lf 6715398552731947221016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954846689524023320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749833) (lf 105015708942384) (lf 11342749833) (lf 11342749833)) (node (lf 936862535504150670) (lf 936846584397054000) (lf 936862535504150670) (lf 936862535504150670)) (lf 16846250203)) (node (node (lf 11476770955) (lf 95662612267052) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446957) (lf 6789140484234552836104) (lf 62126769446957) (lf 62126769446957)) (node (lf 104576584825608357357895706) (lf 9003074065242245660740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277083)) (node (node (lf 14295441557) (lf 837769594302578742) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136297) (lf 882782497342357516) (lf 66524279136297) (lf 66524279136297)) (lf 1876133) (lf 3514795)) (node (node (lf 990895282651824268) (lf 860280996711710732) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 96718788228421268288241696) (lf 1062939679261065252) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040943791) (lf 954858784151855150))) (node (node (node (lf 1409359877) (lf 85767007600668) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 945860937054306354) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 118211795902611) (lf 1098986069003108400) (lf 118211795902611) (lf 118211795902611)) (lf 141304224653533)) (node (node (lf 3154239499) (lf 102259682132012) (lf 3154239499) (lf 3154239499)) (node (lf 16308986035) (lf 846751500763267080) (lf 16308986035) (lf 16308986035)) (lf 121510733455517) (lf 3162411)) (node (node (lf 7896026202252887867526) (lf 963872582892437562) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 32439015923739) (lf 7748479264659274694668) (lf 32439015923739) (lf 32439015923739)) (lf 16175128745) (lf 3309941)) (node (node (lf 319523) (lf 860288693830090772) (lf 319523) (lf 319523)) (node (lf 125358554259650) (lf 7453367401470543560740) (lf 125358554259650) (lf 125358554259650)) (lf 1990771) (lf 1135012667535679552))) (node (node (node (lf 13221798021) (lf 1134992876326813724) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 945860937725395004) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327672045637) (lf 7453367412465659838520) (lf 64327672045637) (lf 64327672045637)) (lf 2056431)) (node (node (lf 14026907785) (lf 138546787221548) (lf 14026907785) (lf 14026907785)) (node (lf 16443220153) (lf 7453367386077380771848) (lf 16443220153) (lf 16443220153)) (lf 876645) (lf 3326259)) (node (node (lf 6107389979) (lf 1135012667536113728) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 6936741465019331723284) (lf 68723839311931) (lf 68723839311931)) (lf 16040943787) (lf 95668450910254)) (node (node (lf 1368103) (lf 882810541331480612) (lf 1368103) (lf 1368103)) (node (lf 565257) (lf 828753594659766310) (lf 565257) (lf 565257)) (lf 2007157) (lf 783709901133545496))) (node (node (node (lf 9740061028098481635332) (lf 7084369471799921393704) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96218744414351) (lf 990907379560972370) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211594469526) (lf 9002893916859104002108) (lf 118211594469526) (lf 118211594469526)) (lf 2105585)) (node (node (lf 14161207443) (lf 819750797746552878) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 738667307924226060) (lf 30239992635415) (lf 30239992635415)) (lf 1990891) (lf 3293509)) (node (node (lf 51129237020685) (lf 860277697908342792) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123837) (lf 747687701318516772) (lf 16980123837) (lf 16980123837)) (lf 1135039063399416036) (lf 105564055535660)) (node (node (lf 8486322024707295297670) (lf 936853736994242598) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 8707664936990316838954) (lf 59928551710733) (lf 59928551710733)) (lf 16577781943) (lf 783709906099617816)))) (node (node (node (node (lf 1335429) (lf 1134990677303197720) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 111063492804656) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434573) (lf 891813885987192880) (lf 62127843434573) (lf 62127843434573)) (lf 68727732084845)) (node (node (lf 11476885643) (lf 981880382318559276) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795126824) (lf 7453223270889304653832) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1126020317460381850) (lf 3522845)) (node (node (lf 3691192343) (lf 8855301946572114755638) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 1062926485121531916) (lf 66524816023577) (lf 66524816023577)) (lf 16443547845) (lf 3342691)) (node (node (lf 1269911) (lf 860290892316508172) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151800) (lf 7305739405685070168100) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8855513644349823500462) (lf 1135002774548742190))) (node (node (node (lf 4630618117) (lf 6862972507520915324956) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 860290895269298232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 990906273405468720) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139104664395965)) (node (node (lf 5301985295) (lf 927847081589604396) (lf 5301985295) (lf 5301985295)) (node (lf 12685090995) (lf 1062924286098276360) (lf 12685090995) (lf 12685090995)) (lf 16980353181) (lf 3391789)) (node (node (lf 31337759285257) (lf 105561169952832) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 7453367388276404027404) (lf 103916399648939) (lf 103916399648939)) (lf 15436906664) (lf 3449251)) (node (node (lf 1368227) (lf 909832138022010900) (lf 1368227) (lf 1368227)) (node (lf 5839118407) (lf 9002893903664964468772) (lf 5839118407) (lf 5839118407)) (lf 7986896947) (lf 1135039058432458864))) (node (node (node (lf 4765048839) (lf 92364077367336) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 909834889686761540) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785941) (lf 7453376419664914595896) (lf 121510330785941) (lf 121510330785941)) (lf 1958079)) (node (node (lf 13959807112) (lf 963886874261880876) (lf 13959807112) (lf 13959807112)) (node (lf 12684927125) (lf 7453376393276635529224) (lf 12684927125) (lf 12684927125)) (lf 942183) (lf 3506491)) (node (node (lf 12550643867) (lf 117655797940300) (lf 12550643867) (lf 12550643867)) (node (lf 35738221912093) (lf 936830091722620948) (lf 35738221912093) (lf 35738221912093)) (lf 1941613) (lf 1134996726496591896)) (node (node (lf 30239724199943) (lf 945860936114782244) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291179273090748661770) (lf 6936804525309719674918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13724936101522781798484) (lf 83567984345112))) (node (node (node (lf 10268778629) (lf 864783492532666408) (lf 10268778629) (lf 10268778629)) (node (lf 855780147877691534) (lf 6051162634893771505672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120885333) (lf 8117477222917199183932) (lf 8120885333) (lf 8120885333)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 864786791067549742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 7305649320498383061004) (lf 101717107859607) (lf 101717107859607)) (lf 1597603) (lf 3408207)) (node (node (lf 85837127663780156267462668) (lf 860285394489851912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 765702099828031524) (lf 1564735) (lf 1564735)) (lf 138554371817700) (lf 116559171977260)) (node (node (lf 31339370061863) (lf 1098983323579875366) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162573) (lf 8707691958588081111082) (lf 59928820162573) (lf 59928820162573)) (lf 8121131065) (lf 7600878297068635340824)))) (node (node (node (node (lf 1597575) (lf 963853891194765336) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 129755190755376) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712335) (lf 891816085010481200) (lf 1712335) (lf 1712335)) (lf 68727329366077)) (node (node (lf 1155085) (lf 837769590141796396) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 7231871349203642138632) (lf 63225878470707) (lf 63225878470707)) (lf 68725718605853) (lf 3178789)) (node (node (lf 10268893319) (lf 927841586850152502) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 7305739392490930634764) (lf 106115288719513) (lf 106115288719513)) (lf 1958119) (lf 3285391)) (node (node (lf 1564823) (lf 990896930777956364) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 9002839860469435924516) (lf 614467) (lf 614467)) (lf 111225898279995991998988336) (lf 927843788759089210))) (node (node (node (lf 9463472261) (lf 8855274910680699322396) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 936853738202202168) (lf 59926672416811) (lf 59926672416811)) (node (lf 5704933397) (lf 6936804531906789441586) (lf 5704933397) (lf 5704933397)) (lf 9445872513900345000124)) (node (node (lf 1695887) (lf 1080969471201902636) (lf 1695887) (lf 1695887)) (node (lf 12685041829) (lf 7305739390291907379208) (lf 12685041829) (lf 12685041829)) (lf 778319) (lf 3211569)) (node (node (lf 828746454143238280) (lf 954868682172563520) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010609527555859234970) (lf 7674755338759085572108) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315742795) (lf 3391869)) (node (node (lf 10773096719422698307588) (lf 1062954525352886292) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436399685) (lf 8707773020082839044132) (lf 5436399685) (lf 5436399685)) (lf 16846332147) (lf 7084252369413516525592))) (node (node (node (lf 13355786375) (lf 1080956277062205480) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 1062957277017636932) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510330671253) (lf 8707773031077955321912) (lf 121510330671253) (lf 121510330671253)) (lf 8658067569)) (node (node (lf 5570207763) (lf 117655797940268) (lf 5570207763) (lf 5570207763)) (node (lf 846777896962130068) (lf 8707773004689676255240) (lf 846777896962130068) (lf 846777896962130068)) (lf 1925349) (lf 3408193)) (node (node (lf 12550627467) (lf 963886876543598676) (lf 12550627467) (lf 12550627467)) (node (lf 11658630518499585654812) (lf 8707709960891962720276) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 68726792233005) (lf 864780749122306076)) (node (node (lf 100617059377319) (lf 860280998456541222) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 7674728331454972461094) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16980549845) (lf 981868287690637336))) (node (node (node (lf 1138699) (lf 864783495485456424) (lf 1138699) (lf 1138699)) (node (lf 26941189365801) (lf 7231754255613330292744) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885273) (lf 7453376426261984362564) (lf 8120885273) (lf 8120885273)) (lf 3457291)) (node (node (lf 10182981046451145187346) (lf 9298023799943902789678) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653869361651925142) (lf 765688905688498188) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693637) (lf 3293523)) (node (node (lf 103914386186381) (lf 891817738707189768) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 7305676355290286866468) (lf 516143) (lf 516143)) (lf 7584210991) (lf 10939727916)) (node (node (lf 31338833158153) (lf 860290894329774122) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625468941) (lf 8707709972986590625834) (lf 59929625468941) (lf 59929625468941)) (lf 8389615675) (lf 7084387477402337886232))))) (node (node (node (node (node (lf 90119) (lf 8855301930079440338968) (lf 90119) (lf 90119)) (node (lf 11342766217) (lf 1062954526829281322) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300615) (lf 8707755008982864412714) (lf 114912858300615) (lf 114912858300615)) (lf 16980598971)) (node (node (lf 80396297311661228071944203) (lf 819750793317302316) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62126769446959) (lf 6272631650169745866760) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 8707773037675025088580) (lf 1794139) (lf 1794139)) (lf 3277077)) (node (node (lf 10537312403) (lf 9298239972726016966702) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558553) (lf 8707628891700623392780) (lf 35737953558553) (lf 35737953558553)) (lf 1941733) (lf 3490139)) (node (node (lf 121508719730829) (lf 860268902083624972) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 882795691481890852) (lf 1581121) (lf 1581121)) (lf 16175194319) (lf 864786796906020910))) (node (node (node (lf 1597587) (lf 8855193845887406506012) (lf 1597587) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 891817741525762098) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 936856480001851440) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 114852675792886373586534460)) (node (node (lf 10537246859) (lf 100063611633708) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 7305676339897124077576) (lf 12282388627) (lf 12282388627)) (lf 14832853205) (lf 3326245)) (node (node (lf 12282159239) (lf 9298023806540972556346) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 7305757406889440149516) (lf 864792845495894168) (lf 864792845495894168)) (lf 16040911015) (lf 3178869)) (node (node (lf 4362346521) (lf 860280997248581652) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 8707709969688055742500) (lf 1728707) (lf 1728707)) (lf 16175177937) (lf 1080969474624847936))) (node (node (node (lf 13221601413) (lf 864776898415689756) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723179) (lf 882810542942093372) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852433477) (lf 7748479288848530505784) (lf 7852433477) (lf 7852433477)) (lf 2105583)) (node (node (lf 9597722761) (lf 119852807847980) (lf 9597722761) (lf 9597722761)) (node (lf 16443138197) (lf 8707709954294892953608) (lf 16443138197) (lf 16443138197)) (lf 17181671632) (lf 3227955)) (node (node (lf 1946378251) (lf 8855419045659984740416) (lf 1946378251) (lf 1946378251)) (node (lf 1548349) (lf 7231862348601457147924) (lf 1548349) (lf 1548349)) (lf 15906726091) (lf 3383707)) (node (node (lf 11342749829) (lf 860285396368900132) (lf 11342749829) (lf 11342749829)) (node (lf 581641) (lf 6936741474914936373286) (lf 581641) (lf 581641)) (lf 16846315731) (lf 7084306412609045069848))) (node (node (node (lf 13356032135) (lf 7822203205952626606120) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 945870283775557712) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098999269653250196) (lf 7674728343549600366652) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17249050865)) (node (node (lf 12013707411) (lf 138546787581996) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675520786580) (lf 7453151215494289850380) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1990887) (lf 3547567)) (node (node (lf 33537051025429) (lf 107764958093380) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107357) (lf 9002893894868871446548) (lf 12685107357) (lf 12685107357)) (lf 110016824881924623227781164) (lf 95668450738220)) (node (node (lf 8486322024707362447522) (lf 882810541465698342) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551710789) (lf 891806189405732906) (lf 59928551710789) (lf 59928551710789)) (lf 16577880279) (lf 7084333434206809341976)))) (node (node (node (node (lf 1106053) (lf 963853888912982040) (lf 1106053) (lf 1106053)) (node (lf 12416524425) (lf 105015977410608) (lf 12416524425) (lf 12416524425)) (node (lf 1071971074416656526) (lf 1062947375842476080) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16846250171)) (node (node (lf 13624254603) (lf 927837185984806956) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 6936714436824497684488) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510733439179) (lf 8707800062571324244042) (lf 121510733439179) (lf 121510733439179)) (lf 3375389)) (node (node (lf 14295474325) (lf 864791189114060854) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136281) (lf 909804095509233676) (lf 66524279136281) (lf 66524279136281)) (lf 16443613413) (lf 3162467)) (node (node (lf 270363) (lf 105012756086796) (lf 270363) (lf 270363)) (node (lf 96718788228421268288176160) (lf 8707664933691781955620) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16040911055) (lf 981880387217866798))) (node (node (node (lf 2483101701) (lf 954848888547016732) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 990896933328093234) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361344659) (lf 936857579513495600) (lf 133605361344659) (lf 133605361344659)) (lf 141304224653501)) (node (node (lf 5301723147) (lf 954865381221548076) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 882780298319101960) (lf 102816619585683) (lf 102816619585683)) (lf 139103053766813) (lf 3195179)) (node (node (lf 1253401) (lf 9298122885732774887482) (lf 1253401) (lf 1253401)) (node (lf 67623924949035) (lf 8707709956493916209164) (lf 67623924949035) (lf 67623924949035)) (lf 16108011748) (lf 3342709)) (node (node (lf 352291) (lf 860290892853379092) (lf 352291) (lf 352291)) (node (lf 116561454579844) (lf 7674728330355460833316) (lf 116561454579844) (lf 116561454579844)) (lf 8255348851) (lf 138549404860492))) (node (node (node (lf 7231862348606289805445) (lf 783718697226567720) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 1062954528037240892) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327672045589) (lf 7674728341350577111096) (lf 64327672045589) (lf 64327672045589)) (lf 2056383)) (node (node (lf 9530605704) (lf 1080977167783411756) (lf 9530605704) (lf 9530605704)) (node (lf 12416491669) (lf 7674728314962298044424) (lf 12416491669) (lf 12416491669)) (lf 942181) (lf 3424567)) (node (node (lf 85232590957988797898440714) (lf 963886874261880908) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064438813) (lf 8117333085738890510356) (lf 33539064438813) (lf 33539064438813)) (lf 16846250155) (lf 89620398571544)) (node (node (lf 30239724216359) (lf 891817740586237988) (lf 30239724216359) (lf 30239724216359)) (node (lf 663561) (lf 846767993437683750) (lf 663561) (lf 663561)) (lf 68727597867093) (lf 819738698689380376))) (node (node (node (lf 10268778631) (lf 819747499211669544) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971431) (lf 1062964973599031378) (lf 131403384971431) (lf 131403384971431)) (node (lf 135254360342678) (lf 8707755018878469062716) (lf 135254360342678) (lf 135254360342678)) (lf 17248952513)) (node (node (lf 12013756563) (lf 7084387489496965791790) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 6789140486433576091660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925283) (lf 3342661)) (node (node (lf 51131384569877) (lf 860278797419986952) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 6936723459416915230756) (lf 139101174472861) (lf 139101174472861)) (lf 1135039063399416036) (lf 105557613084716)) (node (node (lf 1384489) (lf 945860936248999974) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 6936804527508742930474) (lf 51132727140421) (lf 51132727140421)) (lf 16577650871) (lf 6863008534118911098904)))) (node (node (node (node (lf 1597573) (lf 927825094175735832) (lf 1597573) (lf 1597573)) (node (lf 25841543503883) (lf 114362027737136) (lf 25841543503883) (lf 25841543503883)) (node (lf 7583965263) (lf 936849882931986480) (lf 7583965263) (lf 7583965263)) (lf 68727732019261)) (node (node (lf 13624369291) (lf 1080959575597105196) (lf 13624369291) (lf 13624369291)) (node (lf 11216124835161333661736) (lf 7674584199774221926408) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1810525) (lf 3408159)) (node (node (lf 5838675991) (lf 864791192066850870) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 8707664920497642422284) (lf 66524279021593) (lf 66524279021593)) (lf 15369543845) (lf 3244397)) (node (node (lf 1269903) (lf 882810539720867852) (lf 1269903) (lf 1269903)) (node (lf 140750441922748) (lf 7453313358275015016484) (lf 140750441922748) (lf 140750441922748)) (lf 1974385) (lf 1135007172595253302))) (node (node (node (lf 2483200005) (lf 7084333436405832597532) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 882810542673657912) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 1062963868517138480) (lf 1744981) (lf 1744981)) (lf 139104127525053)) (node (node (lf 1171595) (lf 954868679756480556) (lf 1171595) (lf 1171595)) (node (lf 12416606373) (lf 6936777487219280986120) (lf 12416606373) (lf 12416606373)) (lf 139103053717661) (lf 3408175)) (node (node (lf 1677893641) (lf 8855365002464456196160) (lf 1677893641) (lf 1677893641)) (node (lf 103916399583387) (lf 7674728317161321299980) (lf 103916399583387) (lf 103916399583387)) (lf 16108011688) (lf 3187075)) (node (node (lf 1400995) (lf 936853735786283028) (lf 1400995) (lf 1400995)) (node (lf 1035945575865442498) (lf 8707755005684329529380) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8255332403) (lf 138549404860536))) (node (node (node (lf 9597689991) (lf 927833887449907240) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 936856487451033668) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470319301) (lf 7674737348549831868472) (lf 134704470319301) (lf 134704470319301)) (lf 1153058960071049406)) (node (node (lf 13959790728) (lf 1080980466318344236) (lf 13959790728) (lf 13959790728)) (node (lf 16443220133) (lf 7674737322161552801800) (lf 16443220133) (lf 16443220133)) (lf 942187) (lf 3277117)) (node (node (lf 14698127515) (lf 1135024762163740748) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311917) (lf 1062930883168043028) (lf 68723839311917) (lf 68723839311917)) (lf 68727060930637) (lf 89620667007004)) (node (node (lf 56628540203047) (lf 990896932388569124) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 7674674288259443916838) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13724936103172250566740) (lf 927825091356885016))) (node (node (node (lf 11342520453) (lf 7600923341861002149928) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260774) (lf 6272523563778688778248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167513) (lf 8707773033276978577468) (lf 5839167513) (lf 5839167513)) (lf 3293443)) (node (node (lf 1220629) (lf 7822284274044454305838) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 7674584201973245181964) (lf 100617327796375) (lf 100617327796375)) (lf 8929278100447367282850) (lf 3490127)) (node (node (lf 85837127663781805736230924) (lf 860288693024784392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 6789167521225479897124) (lf 532543) (lf 532543)) (lf 138554573168868) (lf 117658683621420)) (node (node (lf 26940786663433) (lf 105014769352746) (lf 26940786663433) (lf 26940786663433)) (node (lf 59929625468997) (lf 7231970447087142141994) (lf 59929625468997) (lf 59929625468997)) (lf 13872528070710259515448) (lf 7822239225953552613400)))) (node (node (node (node (lf 1204363) (lf 1080947481506611224) (lf 1204363) (lf 1204363)) (node (lf 32438747488267) (lf 134153237332016) (lf 32438747488267) (lf 32438747488267)) (node (lf 16174948559) (lf 936852081955274800) (lf 16174948559) (lf 16174948559)) (lf 68727329235005)) (node (node (lf 42333143932939) (lf 864791188308672556) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289668611578869858322) (lf 7305658325498614562824) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 68725718556749) (lf 3195173)) (node (node (lf 12282175639) (lf 1080963974181027894) (lf 12282175639) (lf 12282175639)) (node (lf 101717107875993) (lf 7453313345080875483148) (lf 101717107875993) (lf 101717107875993)) (lf 2023655) (lf 3375473)) (node (node (lf 1564815) (lf 1062954524816015372) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 7231970443788607258660) (lf 680003) (lf 680003)) (lf 13577380161132323012656) (lf 981886984287633466))) (node (node (node (lf 11074084997) (lf 837755300651417628) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 945860937456959544) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158341) (lf 7231970451485188653106) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513899808129212)) (node (node (lf 11745222795) (lf 105561169854508) (lf 11745222795) (lf 11745222795)) (node (lf 12685041813) (lf 7674674271766769500168) (lf 12685041813) (lf 12685041813)) (lf 17248788689) (lf 3244337)) (node (node (lf 101165338640532) (lf 9298113881832055013440) (lf 101165338640532) (lf 101165338640532)) (node (lf 9224227824150620029098) (lf 8707773006888699510796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315742763) (lf 3416479)) (node (node (lf 10773348923201055662114) (lf 1098983322371915796) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 581701) (lf 8707800041680603316260) (lf 581701) (lf 581701)) (lf 16443662547) (lf 9297861658262689251352))) (node (node (node (lf 11208351879) (lf 92367030157352) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 1098986074036666436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 134704470204565) (lf 8707800052675719594040) (lf 134704470204565) (lf 134704470204565)) (lf 8658067521)) (node (node (lf 3422773267) (lf 1080983764853276716) (lf 3422773267) (lf 3422773267)) (node (lf 1098981675520901284) (lf 9003074032256896827400) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 1990885) (lf 3440961)) (node (node (lf 14698111115) (lf 1135039055815180400) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696767532) (lf 7453367392674450538516) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 110016824881924623630630956) (lf 1134996726765027356)) (node (node (lf 96218610196615) (lf 105014500917286) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388921925) (lf 8707745999584586399782) (lf 44535388921925) (lf 44535388921925)) (lf 1135041812513980628) (lf 1080947480969183256))) (node (node (node (lf 2885787659) (lf 9298023796645367906344) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622125) (lf 7453115184498247565320) (lf 35737416622125) (lf 35737416622125)) (node (lf 991317) (lf 7674737355146901635140) (lf 991317) (lf 991317)) (lf 3293453)) (node (node (lf 10182981044251920580612) (lf 1080959575597350958) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 6936741460621285212172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315693605) (lf 3342675)) (node (node (lf 121506572230797) (lf 909832137216704520) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581247) (lf 7674611236765148987428) (lf 1581247) (lf 1581247)) (lf 7449927727) (lf 13087211564)) (node (node (lf 31339370061833) (lf 882810541734133802) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 7305793452179133595690) (lf 1695823) (lf 1695823)) (lf 8255135803) (lf 837753101628162072))))))
set_option maxRecDepth 524288 in
private def p19302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6fe0d581be844306bc11041c583560712151c1b105450e361bb838c87170ddc1c543ab87360eaa212c39f0849123625d848c880712f420146e58dce1b920c9c70d03251a4e38686928def1c3437b46d98e1a1c1a360c6d90d811a9e36c86a68d031b6434046cd8db21b32006c70b001919fe385867e8dfb1c2c37e40878e46021a38ac7230e411ae639186b88e271cfc39e47038e7e1c0a35ac73f0d691a6e3a3869a8e031d1c38046d38e8e1b4a0a7c71d029d1c4638e872a8daf1c7436b46bf8e621afa35ec7390d791a6639b86988ce71cdc33946f98e6e1be2320c74b0c811c3e3a486408d371d1432044d98e22136234cc70f09b11a3638a84d88cfb1c4c26c41938d36064a33bc6990325053e346814e810f19f4043400d8cee0032339c6730019343e025845d07650cc61bc833086670de4199448b8976122a202c4bd0809109e1cf842690df0e04437439586fe0e5264ac1b51a4d0e861d08c9499ef0e046924ce7874e34b2672c3231a4533862858cf6999f150468d43a5874a3392664c3a519cd331e1d28ce0998b0e6c6624cbb89fe3322659c05d199d2cf61d28b3c87630e841d84ca9870a32ea649c4af1951322e2868cb284ef0e1413b422d836e08b2118c1b7046108be0db822e875f0e841d743b387420eca1d6c3a107590f661d283d887af0e941eb42fb87060bea17fc38305fd0c061c18300868b0e041a2433f87020cfa19ec381067907ae0da81ea83db06d40f64233836e08ca21ac3a7086907960da81e487770e8c1dd42f987060be217ec38305f90ace0dc82b2846b06dc11a43b987460ee21dbc3a3076d0f6e1d283da87bb0e941ee4433874e10ca1c9c37f07252d9e2898ce889eb06dc649401d89ea007239ac383198d149e0238cb085eb06d417a405f81aa017c0f4427983ca07ac29382788d2f1a5c0c946cf8e6a1b3a2b5c6890e5915a62b4856b09ed09ce32b82730341181e0dc86070c020aca5b1c0c3017e00a2496c4b10989245e21d844b088e2d8a218c3a7086121f61c280bb19751a56373869490df181c19f486d8a4614d22c1c5850b0613da3e2c383023e0be2399c7350e650c5e18b886d0f8e0c243e2486d862a0c3c4364317862e0c3418987f09013148c29845178a2e343a3e5cb67087a322a218c5cb08610c4618887ca886303cc21847fb92860d2c496401d89d200740f5434187020d02188c7fb06220c1c43747fb90fa0c2c48b47cb8ff61f2c18288089a5b03a42194d2b8a52349a694c2b3005208a40ae83429a4f016c0f545298a52149c32b42a183620a82576c25304ba2bb2692c60706810e5633583948cf71c2c33d41e7836a148c0f34d2386fe0db41ca434387020d0a690c3810c0e0d0a649c551013208ca13dc38504f52bf657e8c9315fe08f45974c93992608e45834afd95fa2c2c1238b14993b094464e4d1f84ee34762c8858d09ed19c60d7807f044d0e663388398806b00d468c4d1b835e02141134d1989fa0eaa376c70b0dd9345e0ca81409a2b037401b8443197e32f407f46898e161a22689c3170ba53446377868b8db21a2a687c04d0395343628385230c05342e20e8d09817a103a683c37f0ce20e52682c671072d340e05d80d286df0dbc680c66b072d33fe32f838c99fb13ec30e856499f713fc29f81af00fe33241128cf98d5a1a7267bc50d0a0e2eca67acb870b362eba679c671099133c609b844b01fd33be0428224991b129c25488da8d871cdc36140d1817a03425dacbb50a0613fc6464bb5976613ec5da4ced8a1a072a675c50d19d301140e54ce7811e0f62672c15702a60f62647c577005205440d046918e7e1a42379c12102811bc637886f28c07180c30084f6990b02ec06a41cb8366072a0f4c1b503d12cf604783da966f2cf46448b3719092cf659e83e907ce2d0a59ecc8f07f62cf2671c37f07312cde1f683e7166d1c7e062871e99c3023c1ee4cdf808632e40144cdd896613121d8c04b0761336e05d80ce99b3114406d810099af1a7c33cc7390cf1070e0d5869d03853356303865699a706ac0e14cd18e2e1a82667c4e109b60ee2227c61b089e1752664c1ab00663322666c1ab047e071238bc7310e2d332e30e85d49993096c0e24cc78bde04ac17e4cc58a0200e422883aa998716942d086569983110c06e8100997f140c0e24cbd8d461a1e38e86869977162413d4567874a32ea17ac523040a0bd403181ea8ac7159c26685629977154404c83da9973039407181a0996f0e8428883b08e3f164c20746fb870a09e2378c7470e3d1b2639b86f0800b001400186c88d5b1cdc35646758cea1bea364c32b0b660a8a362c6750d911aae35587390d8932d639c86aa996714242858bb499630e8428583b084eb0e1413a4caf87420ec2357c6ab0e721aba5a3cb4717260b2c5cf4cad8a1a142c57946a98e6e1aa2358c7310d6115de0928129005115ce2bb84dd0ae532ae09381230051046e08e811b00510e5e1bf8396995318140ab8490994f141c2d54ca58da61d1c39d438f86ee0e3a651c07100ee00a2650cc9f15fa096c5f44c9f849e093411b8b0696eb2bb45c6824916e9327612a823b17f9326e64d8c5d07f6313264dc3ed07d2314a0e0c1ab03810ac60da84e7056207b264cc649192f017c03181a0992b011c1d94c9384ba094c1238afc9923091c129825916e9) (ReplayFast.packedGroup 6 0xb5416b8da713c226944fa802d048a1b2a3e3c52713cd0e461c889e485a30e041c2837f05a10c2e07b80310092277401a89e3033a0e041c2837f12de04f409a82d18ffa1f9c10a87d280930e041c28d9e8063344c4c5804905aa269401882d713ea0af44f0803513c606741bf8da705a2145c67689e7007e14044b7813d061604d43e342d1833e0b42689cd131316012416a89a500620b5c4fa82bd13c200d44f18da70d9613ec4f98d3913ba08ec4ef4da785ae27d416a844b1349344e0248da713160b544d2803105ae27d415e89e1006a278c1228d129b4f0b5401a89e3033a0e0c1bf88bf113e0c3c18687d310a6083409e424585ae27d428089e7009b0134658404993162794122803513c606641bf8049134a06240b5882b07230e244ef40498092067c67682d1841a033a122c25d048a36a2104c8bf060e229a01ac19f05920b4415b82cf13ca27d44f089a51b4e262c01a89e70a2e0824067403582d616cc06d839b08a20e4434186870d861bac1518035065636a64f98d3913b9369e1058cea9a730e041c28d389a27112c365c5b301b615ac15086cb0d861a2439380ff062a174a2b5c309060e15aa185c5b301b60c2c15086cb0d861a243938d1301fd0c2e185830d0ad703fc2b585d29b4b27944f189f50c9e19241c1837f13e618ec30e8919061a2532687c3fb1a1e279a6d1c381070a14ec29e8235013227aa6d0c32b0a7e19c26c5cd8b13cd367e046822c9b3b00dc07f8d9b997a334a6c5c50b033a362a6ccc5210775365e38886a29b2b27cc12d898a9b270cac4ee4041808232ba6c8c5b30ba536360fd89de9b170ecc6aa804b0279353e2df8ce683cb0e0c1c2805b03c9106e20d8d4e86f30de42fe869a8b9306dc0da82768b8b17242e246258bfa18920dec037037936163368421098d35f6259883b0962249c1ad88aa9aef10746a9c647099134fe2108d4e99af335c6694d1b82c218442484147816e02e4014409f813e051c0b945e5829217f419841198bca0464177427986b6085469f401d86fe02ec6be801d0df609d4323839719c60dac1908278993335cc05548098d4e1a3218cc3531a35007664c80bb1afa02346c68d8b1012007405d8d7d011a36346c583651a0e0c6404680ab001e148c0f5401d993202ec6be808d1b1a362c1bf80a906d6341c1cb8319003a0554404c23309ba202264ccd7d011a35da00ec01d0c8632640d081eb1aa636126c7ccab00520a9c17e4d8d84f6191c1cb83651a59337e04681b719bd362e1908ce31a0e35f4046866f0176191c13d81e106ca08cc6c4c4dd0a5d35f605d8cdb1afa0c846718647040e09ea5c1c30f022a178c1774b0997062c241278aee9707096c12a8b829b0f2c8c1268b9a9aa706dc1148d5306813616272823281db03c407681a09b07156c2ab88e69b031f8c2ab87de904336042ad88209afb35f433785369b0315742ac88109afb02ec66d8d7d072e338c1b283230632360413d805b192a1394119801100f5360605d826f1a5a004400c807a9aff15642ab88ca9afb1bec13a86470b22338c1908319192935de05d866f1a8632a467183650466139426e8d769af70db46804279863209e46bcc00f003202aa6bbc2050a6935d625984c29ae70e040aa81a09ae305541a14d6f8c86182c3078ca709ed35b612089c49ad72e14585824117c535a60468d678a9208c229cc08d01a514de29b84db0a713596214846e818b164c0624d638bf618926b0c12305f1357e0958470818b031413d4d5d82aa062a6adc69502e5346e0a485fd1a3605ca245c0c5091535161c08d449ab3015c0144d57832e03526aac041075d354e07580289aa319a4264438f871e05cc34986e299f719a467d4d4f8cda1322576c66915d935360548c8e8e37052438d4d4b82a2054c0144d4982b2068269ec12108e11c6e1a98d3c8deb1c0c37a46818d021c6a6a3c21517c516061f48c2a88070f442c084029a8b182c1a085c58b8a195a6a1c66f072d09a62c082689a831814254863e9a7f052469ec5fd066534ee33684c69a7315241174d37871e189469ac7130db934ce37b86409a63011c1d74d2f80f2050a696c27504f616341194d2b89521312694c5ff07a21232693ccab05fd349620984c09a4701e40674cd9823e0bf236cc57d050e3364392859c8cbb155c32e84a5029617ec1e886250db2123268fc6910d2d346e31286958d2a1d0a68cc25b1605345615782f89a1b016c0f44cff8a4607a267dc4b5098d33c60ab84928e8314ac1dd46d98db21d02677ccd10ac933660d28ccd8cca0e3a65fc0bb0df52bb625a84c48e8f02ec3a347158e2a167a3e5c03d0e97023c05547498d2605ca392c6e50e491d1e2c486fa8917164c37d426b8b0209aa1ccc5fb091501661bf839880af015c02c81a08cfb003433e47458326190239fc58904ed1cf60dc8d2884e70e141394279836a09e239cc3851a3d1cde0da8d2a8e63245c3e5472b805a33c2227c4fb089d00d61fd8034862f09645764311862e0c42391c1b51a191c861bb8cfe8e3b06ac68a470d87363462385c25b19f51c1e2a08cee8dcf00dc65f43d58a0633321c8c03919b10a7e0d8829e837b06ac0de437b86ee0e42134c37d04d1088e0d78222844f06bc1134225835e0892177c37b05dd07660d681d883b706b40ed426b86fa09aa1cec39d07a9)) (q (ReplayFast.packedGroup 6 0x1a7436186a30e2200b44e080370d4a1a2408080ff0afe24844fa880913e60c2c3508717005600344b1838106ea0e141a583590abe19944ee89e30576278414f85b90b6e16d408a89ef05de114c36788f10afa1c3a4eec5d1016227c40b6802d138200dc4a1c6a512571a243d642eb8ba202c44f8816d0d3a1b0c3518711005a270401b86a50d12040407f857f124227d440489f306161a8438b802b001a24ac4f2834b02d60d64151898b0aca278417582bb13ce278c1f8813513da24f6066896e9257003416682c113c6278418382a0924300340d280310baa174c1ac865f062a27941c689e30dbe0ad436789e117060a82404c02d138200dc2e880b113e205b4352868901fe040434e86c3001a0e04318813913c60b3415d89e513c20d2c1ac82a3125616e422989ee8f8f16b4151457f805a270401b85d1016227c40b686a50d1203fc27c850513ce01042bf416d805600b44e08037038a13e428289e7008205b2015c02d13820e041bf867f005627944ee8243048227cc4c587a58c6e06ae0c38372816300b44e08037001a06ac05889f50a061e9440486e68f4b02c44fa8031005a270428185d1006e1a9435186890e221e92058c5d1005a270401b80b112de05b43528689020203fc0b781350f8d05b64b7802d138205b46c681bc8f8f279416689e2816300b44e08037001a1f1c4f3850501621a940e2880999a60a244ef40b1805a270428285d1006e1a243768101075605bc1fb89e513e618cc05847c78a2a01023d6c13901fd1e9608085d50c2602c23b7c18707020dfc31a83728da3112c4fa45f382ca116e309837285d71454175443b87060e141bf83a191d20c3c3f3416d805a05b44e0400d805a2704006816d805610ea07bc13505a100ae01689c1009234e46ca400d805a270400685050a06279c4fa802b01ee05b21b1c047196d05b632484c481ef0dfc22d88b6816305941c0837f02de0dcc4f2402b801a10dc01689c10a0a279c27c83ac801b00b44e0802b006e0dfc0e286a50d461b5c07b89f50a1205b400685f301620d8c4f28371105502c621b802d138200dc0e286a10e2e02c44f2816b13160e8422489e6816318cc31a89f313e20c2c2508564801b1a242e8802d138200dc0d5896307020dd41c1838506fe03fc08081a30162248447b89130f4a052408a893d001a2e0a058c689005a270401b85d1020203fc0d181ab12c60e041ba8383070a0dfc2ee894d0f5a249c48c88fd1706052408a800d8da2064c05880ad001905b6309816d0be703dc4fa84370a1200ac21e89ef0b7e177a0b6c0f713ea00b44e0802b006e071435286ed0d12174407f81010be605b238ec9e5059a04e44f145f3833a194c1bf85f308a611bc242847b128517ce1bf88b685d7116c1d0416d805600b44e0803713e205b4252898b07561f1a07bc031005a27040158037038a1a8c38886a50d1203dc22582ea806316cc01889e085d700ac2e8838306fe0bac48745d181ba036c4f7832f13c10bae2e9802d138200dc07f85d1061e278a07bc02d138200ac01b81c50d4a1a2407b82eb13c2036c22585d1805a270401b838306fe03fc0978327041e15fe09b896e85d700b44e0802b006e071435187110d3a1be4018832f13de110c38e80dd0ba6061623e842481ef173401689c1005600dc0e286a30e2203dc4f182e300620cbc4f784430e3a175409a861312de0bac0c2898a865f0e041c1832d81e6172c15942eb85d627cc283804113ce0fcc1f489ed13d6169c186c5470ad90bae1fd89e7048b142c0204185805a27040158037030a07144f186a30e22173407b82e3006232ea0c2c43708a234c44f3403187020e0c2d685b1056603cc4f7402b934a00c44f9802d138200ac16c89f50a060614175898b04b609120c2c2d913ea0e041bf86130c360dcc0c289f085d7269401889f3061600ac15f89e105b227d42d9802d13820b2c4f1834712c6193c1c0864906ea0e0c1c2837f013a0604024837313ba18e4121849711161dbc455889f10560cbc19682eb02ea1a3c45f8503035617cc186869b037e15fc4044031805a27040188d390877277411b89de806300c41bf88be806300ac16c89f5059617d44f1402b805a27041c0838313ca19fc01889e105720b1c07389e313ea0acc28185ad0ba210ec01581c50d461c4465dc5f50ba500ae01689c1005600ec65b89e688770e041c180e70566172c4f782c7087627d22e8c03113c20e041c180e70566172c4f785ad005a270416389f50a060ae44f189e50c9e19241bf89f30c76187448c8cbb0d461c442e885d5061e10dc21f8d8b101532ee01689c113ea140c4f2867f1b4a06fa122c30b005a270465d824519dd0c2e29f8da313b900c668789f313ca19fc327864906fe00c416989f50c761874460403193be00b44e08d0f13e613fc4f2867f13c607e40df869d0d5a00c468789f313ca19fc01689c107020dfc4c580331b4222ac18589dc9a1f279433f838106fe22ac69c8d928cff00b44e08259047e36a2185c02d138213fc65d8da30d4a1a8433f8717048a02941a98564848b0ff41fd89f113ce142c687403592920c3c48a403187020dfc45580491b2500b61c0837f0062011402489dd19da277c106802d0616269416182d513c227941958239115500b6018804519da08344b789df006a278c1c489e5057a) (ReplayFast.packedGroup 6 0x2d9c1cd82c71352286401c84510b62037410689a9001a06b40ce8383070a04f44b98051026a03fc16886830ad619cc3e782170fc910f652e8d3913fe0af415b8a47146e10ee50982c7801a0e141bf843c853302c4006838506fe0a6428084fb139a297415e82b71a72284c5238a37087a27fa14cc0b1065e0e041c1829909fa116c2e082b3058a0b1c06c89d50876268a22dc00d070a0dfc4ed8a73057a0adc69c8a51148a287c504843d8472277221dc441007213f426784d1001a06b41c083830b820aec159801b058a26244ec89c91316270c3d686830df210942138469090e00b44e880850ce601546cc89ce853327341628a5e81630cbc00680b10a0a140c27f899714b2297c52e82bb05820b1c4c58a37148e26c44ff81f3006e0a6411f81bd0d4a1a2421e87ac87df07c44c7429788f61092099c03b19a610ec00640b1852e00ec05881bb065e00341c0837f130a07cc09989b9130e0fbc4df843f0b62334c35286a313521bb438883ab0baa184c22d8373001a193c0cc8385030e012424889bb134e126413182371129116e18182e687df0cbc4dc800d03e600ec1608cd3135e1a9435086ed0d7e10e41d589a90496278c4d3845d131626d41f389bc826700344c281f3052e00ec05881bb19a61a9435186890cf61bb438889e513d604cc2248299001a00ec198c1f31286334a14cc0d912dd04ce197838107060dfc2288cc50662260406e85b1198203fc2e985d502660c3c18a829906a62422198c0cd08a20e0432a864907060cc4097807901fe14dc06c8ca70566139c29a4331819a00f422885cd06060cbc0dc838107060dfc188807105ce0fbc19880ff01b203741598a6709e20f7c014808f14c50cc6228813306610fbe228832f07020e0c660810114ce03641f883ef056629bc53684ed09be18dc2ba4331868e0e041bf81650532116c2eb42998b9a0cbc14c838107060dfc18783151212244c0a48465092e05cc34786d3066217942d785d493d7003401d81f319a61a94344832f1336037422087ac930b0a5c01d80b1065e27ac4c2899b130e264c4f682bb1341261601d832f12d627bc4f8898513da0f344c0498585760f344c249f1879a25da4f7c0cd0c9213224f6c9e719a525ae1e6896b019a0f244db49218a0e24824f5c00d03e226a400681f1131e00340f889eb143e0aec50649eb801a07c401d832f13d607144f38a1893d700340f8804913ee283411f82b5141d0a5e058832f001a265c52c89b1006e0a5c4f38cd313d307c450949e78b62110c06e869d0d4a1a8c37c86890e22109407f847d0ba50a5e01b800d14be0aec1608a37148e07cc66986a50d4219ec35f89e512f603345098a5707120a5c1258a5d13c6262c4ff429784b2166c14b49e580a204d403649df888616c466540b18cfe13b415c82bf0162265c51b8a470a5627fc11f89de93c7098c1c4829093bf14ac4ff8a47001a0e141bf8a1313bb098c4e3c389111502c615c800d007602c439786a719a610ee0f881f3141902c615c867f0b5a0b1c19780b1133626844c9843f197502c615f82b90cfe137c27684e701ce0b1c19782990372271c4ee89df0a5602c421d85f513f510ee21d85f51469278618483150fc910ee01d84f109be139c00681ad07aa08fc34e86ad0876098c1498707147614d40478ca2887717d45064293801a0e141bf838904c610ec08688f6816300ec00680b114a228240f9823f19a61a8435f852f0b2e287c1c48263052514ae1c083850a55277e19782c713ba19fc2d685d300d60f244e049dd888e10e453849c7857219fc26f84e7001a07340dd82110a6927064c280cd14d526964ff899984c6284a4c5c381070a1524295497d803e0aca2b0c1bf19a2158249ac24f048627da1cec39d0d391b264c6845d13310e76364839c86270c1c44340b1948a0b1c510400d801a0c4c49a80b083cf060405540b187060e140f382070162294c1e3897a92df03741c08383065e0acc2e08a7092c7036c06e89c7065e275249ec5a70ae124d61c1838503ce081c05883cd077e25f2490c5a70a5d20261878315113d1c76272856c8e1f136c368c4e50ae119fe1c0838301ce0aca2e8c50f0c62177a2bfc7110ba514ae046823488bb0e041c28551013208d2189c50b0625113634e81be8763204c1d7c3af1235070e33981c2875f0c1c1c8c30f12690c4e0068caf07060e14007852303d902c61c18385006314ac03381ec805b151c663400d801a279c05889a50057142c1d8400d805627c400683e513d60fe44c583f713e6151c1f789ed167a101c4f480cd078225ba006c02b13e202c44d2800d005a11341c8402d805a270401d85050162269400683ab0dde1bac353871119a6071433f89e505960b644f189f5062600c42e9402b805627b41d783c913cd0ebe058804b134900ae05889a50096279c01583bf13d100ae05889a50096279c015805d079a25ba015c0b1134a012c4f3800d0056111c1c8c9f505a60b641c889e2805714841dc840713d602c44d2802b005a270402589e7007614140e286a50dda0eac1f483cd127a262a025c04b08ba0eba175c04b075d02c605882eb0da10c2e02e83ba85d702c421b844913ce05b628a83ac8163174401689c1006e02c44f8816d0d3a1a9435186c30d121c4408080ff0afe24844fa871d05d6174405889f102da))) (q (q (ReplayFast.packedGroup 6 0x28bc52082e911d6098c50d412f8b72109a005c293004e002c52389af0076141451180db02d21a9409782dc82d3003466981f1141d04be224838306fe1a2407f812f026e0c9c043c20f12f1002e14980270016265c4c889870076141406d80df038a1a7435286a30d421a9c36186890dda1b5c38b82dd05ca05a415185ad010e267c28785d10bbe2674309816f06c1021e36186ad12c2021c36483e708920eaa0b4c0db00fa1124080407d86561b244c680db07360e0c1c2837f02de0d4c1a5899d02ce267c318891911fa0a7403e416787ce14f42b2407d801a06b41c0838503ae075434686730a7601f411a40df847e09644c68d39133d002e14980270016037a07dc04913fd037e4d88037144a259c16e82e502ce05a452e84ff04b202b434e86a50d461a8435686c30d121c5c04389ff0a56137427685de810f1b5c18180db001a0dd4195853f010e0a8c14f8223044e186430b85b505da073c131826704ca020c32080fb0326068c06f41699316143c4ff823f0656284c06d800d03e206f434e86c30f8e177a0b3c9b1001a0e040cc83850c26176c0b38a5d131618c44ff8a5b03160cac0b789991069059e01b896709fe0964056869d0d461a8435686c30dae1c5c04389ff0a5614ec272843a810f036c0068375065614fc111822705460d7c1b0829f0abe099c13280830b6a16dc332816905da1d12005c2e5001626ac0438167089200341c28a0b04c622420b3c03b0a0a02b435286ed13f2112422e898b075628a41f38a30810f08fc02489f8801700ec28280ad0d421c5c34e86c30d5a021c224800b047e01244d3400b8016269c22e898b0a5626d44de853b09ba13b41f385650c26177a005c32b02ce088c11084d700160a8a0b3c2d10019053e28785470ae9037e19586d706ba069c32f837b0dc61b6c0c9869b01be020c2fd814e81f70e041bf80fb06b221c419287fc815b003466981c503e208fc05640878a0a00ec00684250882021c66981f1015b01244fb408781b60e6c00681ad06ea0e0c1c2837f0d3a1a9434486ed020203fc1d5816902ce10f41a5891311ee0bb414e81d703aa1a64339853b07a602b4295808712ca19da21ec3810879110606d850500760e0411f832b038a1a9434480ff087b12144944425801a0e041c28049134e0cac47882d184c626a215bc1c507ce0a6635286ed07550a4e4e6898907920f344e980cd12d9085e28485de83570a8c366868c830b101c1db40d983b2135415040b18bba0dca013c0b1042e262401389db05760b044e489cb0092270c16389c4804f02c410b8989004e01244e1402781620cbc10b89d50b620a644c489cd087e0a4c33f89a307020e0c159801301b2007c01c8027037206140d589d9005a121c21386ff0d160ada0d5c0b1065e085c4ea85b1053226244e6843f052619fc4d1838107060acc00980d9003e0b442ea861306fe277c22781aa830b275421f85b105a2174c109839b001a06b4327865513a215040c286eb09b2109466285190aa60f7c49089d2830b00e43438675030a03fa212c39b001a06b437584d9198a14641f384f70a0e2762168c039087e1cb434482b7820205940554293865e275421f85b109da137c29589c305a2276414984250baa1c9c37c8427090e331c4e880850a82122415b89d70aea18dc21e89ca884b13b426f86130ae90a4e197896313460ae415f89c9139613b429589c313aa10fc2d8843d084a174c14989c4887b08e44e244258e5e1b0429589c3001a27140fa89e2856f1ab429589c3056e0032168c4ed0a56270c19789d5087e16c4006853f05a2002c4b189a3057e272c30e82470baa1c9c35682b7856e0892168c4ed0a56270c29f84df09ce0cbc4ea843f0b6210944d182bf1396187412385d5087a1ca437e8717084e0b4467e442589da0cbc4ea843f0b62109439685d50c261102212c5b1084911061c0837f0c3a186c0d5c9cb0356275a21ec7190877157c2cb852e884b110437e86ed084e3314168c48707ce331c4e842b784c6271210bc21705860a64197800d035a0af415b82d1087628dc4d68a3f132628d41cd84510b62037402489df13f61c9c396853f0df21a6437684250a32146c662846914720fc41f383b7147a101c51d443b85a20af410b82c505860a64197843d132e291c024843b13fd10f621e8987135e01244d382c7135110f632485550c9e18ec21e849101ba114401c845b132912461bf8049092227f44fb861d0712094c460449181ba16c42288039001a0e141bf8491141e08f413184b70ad6222a25bc383070a221a248c0dd08a200e422dc9df12561cb221ec99b149a012450c82c714090b4615b82bd058a26845288a4500920b445044217858a02c410b845a85a30b1c50f4217887a085c4cf82b714860af45278049140e0b1c50e42178532085c16882b71325119635481da85a30af44ca8d39131a0b1c4c742179a720cbc5b382c3057a0adc10b89a7140a27ec01c845101ba0b4407f8135041a25c2168c0dd0b62114434186870d121be4375872d084e33142ea84870c2600b42b98a010b4e0f7c50142178b9a00341c0838506fe085c4d68a3508a2283411c82631122222c4448465069a0d2c44d84b71051085e5b38217135e293401c84510b62037450789af001a06741c1838504c6083409e8979026a0b442b587e4842f) (ReplayFast.packedGroup 6 0xa6e2c584f682d300ec0b44299811a08ca14bc5b3054109a62df843484cb1bec0f642279b2e334a0d5c08d0461038607085b9035502ce2a48232815b02b437740af815e02cc33941e383c613da111c0b504d1087e10f837a844319941c5421f8e2a1b8210ecd350c45076630881610685074e1ac83530ff9074632f85fb1a6d070e0338740837b199c66a41ad863e0bfa02ac05503b5064e272892082df14841dc414f84ae0712099c5490ae104c62a883dc825f14fc124867081bf0bc40f540d9883a0ee2058c07d038102b634580fe813f025c04c8342810700dc19580db044e1acc35686c50d3a0a8c26781c48103007c055407d996a1a7a005c293004e002c21b80d90076141404082e5010626444c3899501be036c0e2869d0d4a1a8435386c30d121c5c080816f00fa267415184530b72266a041c083079a0f244bc80cd1495020e01d8505015a1a94344808312d610dc06d810101fe05bc04f83cd07920a6204fc19d0ca6114c237838106fe121423d87fa8107141401d819d0ca60dfc4d58a23015a1a9434485dd0106027c0b78353069628bc4a6845308de11e44a2409f935610dc324809e8107288c4d584370c92020c04fc10101ba027c5164083886e06741c0865306fe05bc51784531afa28b4237835901ba24bc23d80fe810303640058293004e020417185050076020c282803b086e04cc35286ed075602c43b789bb025e0f940a789b4816300ec09986a50d120e041bf81311442064c0b280b0832710dc09c810282671414099413181b600ec21b800d0d3a1a94361868901fe064c17481310541064e1e683c912ee033451e41318b7219240c9809f88a61312041c437001a26444c3899301b60cc2040c293001610dc01380811322261c13285b301b600341f781c281030a4c06c800b004e0204166846707020dfc3d240818092141401d839b086e00340d6819d0ca60b3404089ab134e26f44df82430a7e16cc0e2869d0d4a1a6437685190a360eac4d983f107ce26dc4da808f080e0f646b283b681030b3402483470a0a00ec1cd8437001a06b41ba81bd01b60744504896914e6090c0e2869d0d4a1a24376810101fe0eac0d183f707e2270402881310ce602040418d1f013d0746282803b03a2074c10f81c483a701241108a0683a30124282803b043e24d40e241bd8a0a00ec21b800d035a27e45188a3304861b9c4f386a5145a1bb41d583f707e20f9c5178a2b1452123c6648407077e289a097c9bb07ee26f206cc00b086e0a4c013800d144a265c4d880d905d228dc09780db001a0b3452f85b313d2070a097ca25001a26c406c80db006e291c09780ad099a133c27f8a5d131627fc11f832b037a0a8c0e786c70d62088a097ca47144a26c406d8037086e1a7435286f90d12040407f816f14b60b9406d843708a629642dc829681b300344f4803701b600340e980d880170a4c005812f03a1036606c869d19a6133c26582a10d56076206cc6a90d8603620e9c049134907464cb804913fe009c51289b101b60a7414d81d3053e0adc1668a5f0a060e143c6838111e200dc00688910386087410d81d0856f01244ff89990019070e01b85030386334a14fc04913fe00341c18385133223aa14dc04913fe26c4006819d07060e14225829a853b01244ff89b1001a06741c183850b660a6e52f82cd146e04fc50982e90272098c3f241d3936200340ce8383146e04fc174829a825f002c1498027001a06741c1812f1322261c0e9899305d204fc224829b82721fda0e9c44903a6099616689a083a7009c4c880db0a0a00ec00685b303860fbc66941d1835a07440e9867c825f04bc222812f089226ec3b78447137d06160d2838e825f012409789a7009227e406d8505007600340c289fb059a28242d981c319a607c44fb41c387020dfc35286a30d121c4408085f30ba906160068383070a0dfc17488eb1226228c13f89f6825f061409781c3079a25d20e1ca0b001a0e140f8826310ce083c1714185838609940978185046e287a132c0db0a0a00ec1cd800d035a0e041c285b3043e1b9c669829d03a2074c0e788f10436087433e421f8b66036c35286a30d121c4407f81d5890a174a0e1c185046e26a20c2c29d001a0e041c288af11220a6c10f81c2825f04bc0c289ab001a0a7417482cd13590616282803b001a0e041bf818504ca036c14e82e9059a290c319837302ca061c0808a410d0e0f9437583aa8387141401d839b035a073c0ea81c2853b0e041c18385121623ac10a88a28533260c0668a6884cb141401d800d07020dfc518863306e60b340c38a21145e07cc1f2829919a50616282803b04860ada0b4c3ab0dde1a9c0e2412f825e141401d8a29136a036c0b48a650486071435286890dda0b3407f83ab147604d41f8897f019a29820b4c505007600341c0837f0c660dcc166816502d228ea097c12f029e06145184221846e28720c2c00d07060e1450e826311d60b341748a4282d304040f98d9a829f18cc0a7412f8a0a00ec12181691356061434e86a50df21bb41d583f71376061c31a84b9090e123c4dc80e1025d0616282803b038905a61218505007606743248653059a071434e86a50df21a2437683ab07ee05a40c3863509720efc243848f099211bc1108a270a420612110c0db01fe04bc0c9c139147d05a60068383070a)) (q (ReplayFast.packedGroup 6 0x14da057c09f056a0b2c16683030a1a0d1c26e85790a1614dc0f7820f040a0c6c19280ff0b3202bc3f087d30f9e0ddc14385e30f9a164c21887d7097a06c41c686df0db61ccc34d85f703d2185414c83690fc506c626e81a503d21ee41b38298815f0d1c18182cb0a1602bc5a383cd150502be27c834706060b3416582b50a1603fc2cc859b026e0bcc14381a7071a1b8c37b8485151606c4548839b0af202ba179c485117d02be44c8593015e23420d6c4dd09b632140d640ff97662f0c5a48b8f15322dc401c845101b6014409b80ff0d0a19e403640af826e2a6c5488a8b08a200e41df85b301b6174c20280af0e4d0a3e1e483bf096e2efa138c08d04e908a61148287051e213a114c853050a222a0f4c1e903cb066c06741ad81aa039e05e859481bf12c431c40a58592027e27084dd0c9a191c06f80a5035a094c11e850d09222e445bc8509011a18ec118826f03ca039c129823d16f21374248808d046209bc5b781f5013d0796129859b092a2e94066835c835b191c06f80a50726193428681ad117a07941c485090c7611745ce41e58c8e0e4c45e864d1722142431d8ba911ca238c18a85cf0fbe235c08682e6835b191c052839309ba19340d685090a1618ec0f288c1050e0e2444d8b930b2623341fd83e715de2cf45cb41e58a12155c30e82f3173906b632380a5072619343288b910a1218ec0f2827111820a1c473889b06120c5445487e303ba06b20f2c50b173e14245d48b910c8e0e4c0f282290aae0f346bf8a8f062a01e43ea41e58c8e0e4c0f242f3871222ca052c509014907a626e84db0caa13c4067829f01761652052c64d0c8e18ec286848904a607a405288e50c3a0bca052c647072e0292234c3c11771029632686470c76143424481e904a611a430e88c1050e226c05d850b041e239c0528d23090a1f8a052c2530b362304143889b014a164c46984dd09d2233426884d907ce0f3454a44d9975a0f4423f8c8d11c113462688bb107d62eb2268c3e707ee2eea052ccf501470f3454b4001814a0004051446983d20bce1078a9b079a322a0f4c2530c8e134447284690c3a07a468288bc83d3217427084df0caa19341ac82831062225c6b88155017607a40d0834116e60bcc07582b903ee062454d80a900ae1cf2268c647072e191c12981e504e112262868488899f003c0328c98895b01740b74495851a1564145839710fd12262858b9f0a6e083c139c3cd151d09c6430828f072e23020f2c55711660a3c42a40df89c21374323853f0a12037c1c9850d17360e240f28271047212445c0808d046209bc073c35d05ce0b7c0738ca284e32e6c5e182298bea22fa0f2c53f0a12037c2868b9b07122f0c32383930c9a18ec27084dd03ca08e42488b81011a0a640f4823116e2164c13881f5045221ea0f2cb9b17860e2432383930c9a18ec32888bd1182214c30f82e705be07fc14281f517822a644458b7103ca0a9417b88ab06a620ac0bd827281bf037c0e4820f1532142c243c3cd176510c605d827481bf1934323863b0a7e138426e80df047214342488bc31702023414c81e904622dc42c982710452134419c82ab003a133c144865510f607dc54c803d1ab108a611c8b810922023432a864d0c8e0a341458489072e055443a856710fe21dc1a08bbd0152187c1e881a1178221e42bb8495095a10c206fc64d0c8e18ec29f84e10caa14345e180df11ca21742348d05117a0a0c1ac8897106202ec6b8815503d208a40d0834116e203ac15c81f703122a640548d5881bf142c5d9853f0c9a191c06f8387051e0a1c26c850f090e218442783430682187c2c98bc110ae0ae45a4845110b2159c42a84ad177a0f4442d40df8a162ecc29f864701be2dc41cb8853050a07dc4458a990b260efc6598bb681bf191c1cb8853079a037a29fc50d174d14ae28c894904fe241228cc28d050223ea287c85310c20d3442844ff96520f9c59244fb87d22cba278c197019d027e26e864d0c8e13c442e88810c761244129823d0a2a2e7c5bc83e707e20a645d18ba50c9a102404f83da89e32174440855d110913a62048b3c89b3218426c885102aa0e5c24344d9869a0e5c42944d780ba0ee2268c64d0c8e0d040aa8397099e0a244a5835b1089133e442835710f512de2478bb689231244129825115f112465788255174d123e2058cb283d3137426d81e889130a341cb845b90fe0d6c41240df89ba136c3238a9900b6343406f826f08b62e3c5c08469072e0cac14788aa852f036c14b448790c2208c1ac885288d32394458834d072e22f222ec61d11c907a613781e9003208c222dc64d067e0d04137809504610e7e1cf82530472302a1cfcc79047a2fea070c39f01c1116627f856088a719346b7444f8cca1b620f2c1e50e6d05a62828168888b00dc66941bd870206f20b3c4fd02cd100e05a8402829b053469444418cde338a0d6c11f035910f61a985e4887719a449641af835e1c1a150c03f0541109e22c8d4e884b19ac67243ef849608dc5fd43d387a609fc141876087a71d8c13e876c871f14fc11243759a5a08b21b0c5ef1abd0d7e28e851f0cad0d7628682108663023404486fa85e313a4270852e85db14941dc42d18caa19440948471056f01840d042a381720682150c20d19d90a7e05e81a0853b0a741fb83e718e90a7663483eb18c9) (ReplayFast.packedGroup 6 0xcc58d40ff8c8e338c26e84db0b2a222c20e80a517ae06ac1318bf280ab191c2718ce3117e14dc00380790fa601dc03881ef00e6138426e84f909b61944187889f037e0bfc3508d8f033604ac35f83bb052209842ca841d081a0292029c2070ca20c5429f4007800e138c29b81ef00e6137427c84db057e165413082950d7a1a7c0df4007800e138c07f81e9035a137426d85950812102c2718053000e14dc0f7807309f206ac285820502ce2a745658acd00aa2a920b3c03b03821a7435683bf03b5014e00384e300a603fe05d81d5019d014e271807309f214dc0f781ad09ba136c2ca840b0812014c285844d035607a2029c537040a001e0f484db035a138c03981bb0a6e084419b850b0a12191c67181ef09ba13e427480ff04c209bc0038053159a16e4552405384de098426d833709f200ec0e0869d0d5a0efc55381af15a9001e0f7802f03821a7435286a10d5a19ec37686bf0e2e0a44003816700a601b41bb8c4d035e2fc20b3cc7d035e2ffa003c1ef078211a40b381af071e3154003837700d9059e6028c0907ce059c2e088ca81ff13740d684e909b6138c03981bb0a6e084419b850b0a12191c671841301fe12242df8617031e17d456f46178c2e2aec2fa8ad28c2f0f9c1df8ad48b7f03fc1e683c7189617d4641453d91160c543e6439d98b20e745f944d5877e2b5a1bbc31506ed076e5538a9f03b62b52226c02f03821a7435683cd078e2ffc5ed81db18f90e7629e80850739015613180550d5e06ba0edc263035d075626e80730a6e06b427480c9040a142c28481ef09f209842c98431017e0a642df81d5099e076c54e844d1595076e01d81c10d4a1bb41df8adb15aa111c1f3870c83ab137429b820508620a6405f859304c20324285850903de01cc27c802f03821a7435286a30d5219ec38884cf079a0f1c5ed8c8300a2076c03684d5090207522dfc4dd040a10c414c8213017e164c13081ad0192142c0f784f90c2e16fc568803b03821a743548055099e2b6230bc4dd08620a6405f85930192142c23484cf899e05ba1cec03b07ce0e740e04615807600cc59c45f7890a238a03ec05500fa334a2f2c12b05fd113622680548baf102c2e9c3c116751136354844c88cb119434e45d1879a2ce22e0c5cf075516661e585988b7f2aa41378aa08b7306bc356844c8163313c28d803b0161146e5eb8c5700ab146c02a45b7834a0d6439045b58e061b722d6c289045221722ccc50b1805162e0a58d5b1ac515962348ad9077e2b42234c3cd078e3202147cbdf051e2a821cdc3cd18d50a3e1e08be0831f317c0668ac082eb191c26240e782ea063c0bb40c388261322057c36b072d027e1dc80c304e901ce29b846900e6027c0e4828f01ce0f2405740e78b6a3382052c4dd09b6340c073409f8a6e11a40528073013e13740e48071019a031c284850b040e15940d5839b079216622b2c4e109ba1954218829919be158619a82e28abf0564651440d811e1032234c1e9014a01cc26e84db0a6e0d74285850d08d20cdc2b081ab0abd158626d83370a1a142c137855e88d3143428584dd08d2162c1378561079616620f5c06303d5157e2b08599078216b2247c47908fe2062147c48f051d09c62af8270851f159414783bf0b6b095465640a5814a083c29b40e781ce034a2d7c93304fe23fa2ccc599176516b65be823d176d159657a8255176d02be5df825515ed029603984dd09b6029428580af0b2a15942c5c50b09ba035c0d585610736162c1e58599847a2dea057c09f014a02bc28580a381460f3c1e48a908147028c5d7458b99c22a641e58bbe85130a2414682810516218a057c50b09b60ed419b80ae8ad705841a24289851221ec13f88688acb102c1da4271970208ec57c40bf817e09c22b0ca99047a2a1a2afc255047a2baa234cbbf0736095413781ab15ed0e6e5df823d16fd037e326864701bd0a26144827d11f102be2c980ae857f10740d64073813e143403984690a6e157c26d86510a6e084428588e307360afc02c88bc857f0c5418487df057e22921cdca8d17260e6c1e583371731157e4718495890a01e43ef446980e614dc19288e3090a1f7a1cdcb9307362a32142c7cd050a1f02168c00f02f902be17683b70032030c05782d0880b1abc0ed40af815e10c2147c28f19c10ed61da8a91077e2a4a1dac3c7079a2eaa19bc40b00ce0ee20bec08b02fa02aa057c3371a5901ce32380af19c602bc28686510a6e1424202849508d2081c0d884d90b2614fc3e9807302de0ed229fc30900f21f3c17f812b0a1f11e43ed43b58fa622d428783b51a7a22e2287c5f51771136603c87d3050e1f32234c50d015e14dc202849509ba136c234859509a302f420e80d4857f047c66c82bf027911a610885090b26077c0b784d10bea322c2348a9a89a31f840a186f3021a237425ec47311b112562858b9b1726166c5cc84950a162e4c1e68a8c880b101425e848506c322fc07f8071060e164c23d88a702de0d8446e44bd842212141bb40ff81fe22fa25bc06702dd10162858b9b1726166c5cc8405092b123c1df8b94891322cc22ec287111910165cd8a8d0422166c5cc850b1726137426d84050b2a102c1cd44058b26077c0b7839b87822e521bbc8bf050e0c1c44c81dd114d0bce18487ce836301e43f040ff850e2262057c0af0642)))) (q (q (q (ReplayFast.packedGroup 6 0x12f426e859481f32f541318bee81871954326864701f1022604580890341018603083b880fb022c17e405388d2191c029807d1a7e07a40614105817a102c06a407d80fa13e207cc52903d9039e08d8105005102be1278bfc80fb014c2d1807c814305e4055407d80f20c9406a819b0281014e094846900a634fc03e81db045101f6094846900a634fc03e407389e610ca029c4690252191c145805304fa34fc03980c311060e5c28c83651af60d1c0d18873110a196c05784a5110101ce0508d3f0252014c13f828b0b32191c03985ad1291028669f812900a609fc145864700e62524234812904fe191c039884503460afc32680e7092a24cc06f80a11296196c1ad84a50aba162c05789471246129c0b084c7168a124c20e854b1679039e094827f0c8e01cc42281a30f521e9c1be82bf0c9a24ec07c80e71296125449980a10942052431f863b095217644a3829b0976052c49b8171016a1a3c34886970e02045c08a814d128224541428922829304a413f8845127624cc25080a101f2068c1a3836902ee1534491868f042a052436985b906660c642ff8b4f0952251a073c0e712650c6602180ab0603007c089427987de2e9411c8b7e834f08f45ae40af84f205242df86d504aa1d22029c28b08d20afc32686471a7e0c6441c84950b2611a469f828b11fe0c6441c89050252191c48380af0aba23e40d3835706021b74389805319ba240218cc28b08d234fc18c89070bea191c49645f59a7e0a2c23489050906240218cc1a3051611a469f89050252191c32d88ff0aba1294050831911e6039c48085f511f20d9468245f586b6196c0d183010dba1c4c6b184c5094e240a073c65b01cd175e25a8d848b8312c46c245bf86b609e465286248b73028407c84a115c22c1416a863704e114660578073104d0a2e234812905020a2c323848510d601cc28c454d8a9a08ba2d6c4831275166e15f84948b33191c66e40e78b9e039a2c2c58504a608e45fa458597de08f46244579847a2de227dcc9d15f90dde5848d86852b1474299412988d204a42c284fb06ee166414a44fb8b0a04a427d84690c8e15e41bb892d098a13242538d3f0826225c06188bd11ca237c464837d0cc612ec2fd831f083a229446785e31a66100a2ccc07909d10c7e03c811f063e05022c2c4fb0b0a34fc47145859a7e13ec23f88d6820b041409e4583836a06cc108437786ee04a609484fb1a7e1f7a094c485089a13ec4718587057e1dfc3be85830b0a194409480548b2712d41b8863e8b1f33a40e5803f01ad14fe0cd80d48a37066c06944fb8b2e13e615f84bc89d30c941d344e189c222d2244c489008601dc06744e1850e223a06fc5dd01bd13660da81b905f5133e2a681aa897b147429744af850e20a224ac5430ae10a6e2c7829a855b0ab41a0402398ee13ec6354017802e008c05544898caa32e408944698b12164415f852e889b11343f0848111b11136242847f0fb110ae0218112874f04340a14129885611bc235812907710e8e1d383a308d508264048208881b1d3c3a884f688131df43bf84f685fb05fc05542a985520bf203dc03d00f50ffe1ff847909790ffe46a847f11b90e760db81b508610e3e15f857086ef191c0f4412588e204942354361812208c219bc14d0dea100a180c357062a1c8215fcd3f000d0a5642f88bf05062262148c3b900c2033a02fcd0d00bd014e32d85cf00a5039e050835b01f2039a138cc9f04e10a1618d8284851f12bc67840e78aba129407386950c4d0a16152873484c304ac18042298fd609f43e441e98646338a0edc28505160a043e141d5817e34b20d8c315060e247a0d7c31b05cd06b62588466831f11e445c4125824a10ca003c507000d059e0ca830081df12a424940c38b5a0a2411488bd0506225a058c7d30f9a0a1c3ef407d8c8e01b4039c32119c501b60368281051a1f9a036c80704fe1faa01dccd700d9001e05884e300e614dc003824f00fa083c05d80cf09ba08142188299011a142c05d859304c207bc01d40b180fa14dc10784dd09b616542718073000e093411b824f0a16137405881ab01ae2a042eb8b3881632aa42cc8c030782302c2058c0680fb138c0398007049a08dc12785370162136c2c981bb00fa135c13081ef09f2142c10380c3037601f410384310a1201c405d84e309c2137432a80bf0532337c6518159034203ac171407d8422142c13784db155216646018c0b07820cdc603403b89f2133c147846915a22b6401d807c81872bec59d861500f902c626e84db1aee1652029c49f0c4d001e02988e300a6001c24a8536814b03bc0d0405588f62372029c0070a6e083c32380c309c614dc003864719c60154029828700e6081c28581ef09f2136c05288990b2610c426b80b1019a159c07f88ca814b0a1c2718537000e081c285807903de01cc27c84db014a164c21884d7016203342b384850faa03fe64d8b2316360f9c58f40a5850e138c285864719c614dc03b807103de01cc27084dd09f2136c32a859509b20ffc05e841d014a317c627847d0356224c1ce808f191e02aa029c05306c206c202ac537000e191c671820709ba015407f84130b36105c0528bd9116a164c44581ab04c62fd207fc4e30a6e001c103850b03de01cc27c84db01fe09842c9829109ae1aec35e86a90d3e146c0e080cd0076) (ReplayFast.packedGroup 6 0x257a0fbc1f7054e255423b8812854f11d424141f7901a253c23e89508333139426e8530820b13ac271853080eb130c2598d3f00ea14da07dc4e51b1101d603c8148802702a40d885a3098612cc2648645015201d407d801309ae139c21985bc81f7146c238407580ea130c259814880ff0a9c17c400180fe2974509800104aa08f407d8996800300345098001146e07d403f8a5d070a04140fb83870332213a0fbc38109ea012452a83ed132d04160008105146d06665098001146e0664006819f07060e1444382e9060e28943e68027013a348a0f8c3070fbd0666006838107060e141bf888b113e0e1c174822f045a2894276897c820b0e0c1bf88a111660c2446540018702284c03f8a5d020a13d4024899714aa0fb40cc81f10002291c1418287070a08bc12a853b059211644e641f18332284c03f8a5d020a01244cb8255001a067c1c1837f113e073c429820f019d000612a8287115a0d2c1a680008333284c03f8a5d020a01244cb8255070213d452a83ed070a2232082c07f14ba284c4ff8387047a041452382cb020a291c52e82c9139a1c2c0054105870a0e04444837f1116193c3248347069a0cac44d8105144901fe509838103320e141bf807f068e34e44ff838704720b1c4458889146e0cac1a58a2510520ae42a5802680ff07c44bd8a13148e34e41c389ff001a06741c1838500fe08ec11b8027139a289416a82c9136204f451b813505d21f9203fca13001a07c44bd81f700a2291c69c838713fe101416489cd005e0b2c03f800a880b0e0c1c28a13148e34e41c3888706fe222c00681f112f607dc42781cd033a28dc108830705aa04f43e641f1942634e41c389ff001a0e0c1c2837f054227340f88237109e222c443820f146e0c1c03c87cc870f003413189fe844f0e1c1794225860a073c5e641e78a06089c24941c18086079a03fc07f038213342658405044907060e084650d3a134c356822488cb11940e0415782ae12ac0c542d985b20b3409f415f8cd212a4260415b82be056a2cec03d0b39024e04983da8b7f137c25d45bd8a3611ba241c483101d0c2e290830a8b77138c27985de82b7056c01445b98c12183427b4411817a104204bc09707b90c0600883008b63147c2f384f68b5b19a426045a38956130a22ac45519cd0306060808f1aa6103a2cec08f005101be0378140826302640984599857e329a2cacc9703d9071667c81c48b2717ac238458d89ca137429a458b877e2ac22b1c5c70b86195a033c16f0a4201840338ca884d716f42dd8656816b02d4135455f8a0e14ba2a6c3250a6d152e04e81888003158c3408000885f10bc649452586be14ba27cc4f90a6d11862e4802916c6016c13d426988ce09a423044f9842212f6291852e8977139c297410389ce018207ec4db0e39000e081800301f909c628384e50a610906138824082f3060c0bc40178aaa005a077c60501dd0a3e302828e87eb17bc2f243e3807a033467d80aa87c32cdc1f183f107ea0f8459a444787c2313201fc03f039509065ba84f91942090458a4249849214945a18241177d097625d844708922d62121c25d04850f8e25e83e307e6321a25ecb3907be2cfa12ec25d048e09645754243897a2bc41218afe897b096c25e452980ba0bb221cc731122e112421c8b6a8397144c0e545258492302a068c41d01a1092612482431a31092657b824916fd13f612b8b0689f32dd41218ca0897b092412e8b78872b07940a0436d86da0e5225dcc2d08962d4a0bcc04308aa05e2040c0130101124e2d885d4800f34fc003448984fe2192003c0070a6d11ce23983cf07922aba239cab3079a309a199c53f1aae035414f806085770c243fa428b83720a2a142c13500d9041615d863a8187172c142401789fa2ed2003cd3f002e0c9403c811702821bcc0f2810509d234c419284bb018609bc25e8201000e0ffc11fc3b501be090c28c83bf17c904566098c1507822aaa06fcc2b18620f0455a4017822e124c08b80df022a0e7432880170bb617642398d1c802f005c03b81150176045c32686470ca218ec1b4820f0542081c25e8d2d09be007c08982e3056617940a441db847e13e200bc11501760e7408b8493019e005c0ed85db0665076e08a811701be02ec06784930b1a1224323864d0c760da414c843103ba12f4102820109be076c17145199712090c5f3423f99222fa411f8b8c822b354c20e811489f32f8c61082431709131e10487d289770d7425e44b18366071c01444a5861e2442179c20905e61f82154c2a910620d2441e44a1802a008405544938c9a191c2c9448f839215c21bdc66506f511ee18483150fe511ce1d1814888d319942ce440b8a0e15c21f7cbf715460f2c5fd437d8e4a3332154c355069622c20f1c31b09b204ac2f282a903c5076e0ed82b28667176468e43198ffe0c1c48642fd85fa0d341ac883e85fb21341a58930831b043c0c6429b896218f2145c1db00510a16079843284fb12a431c40c3823e030a08bc5a1022d08a63fe83090fdd07a631884c483b71954052c0eb014905760ae855e836302f420e80d282f303a4089417787d22d920b8c0b900d105363fc8309100d00d60d880348187018c0614149829211ec242848112b90526247881b08e62072094c50b097904162928105076d045e28384bc822b1954326864706be)) (q (ReplayFast.packedGroup 6 0x76a042c1b70366001403a8037042a2de4127855503b5020e0428082816b2ff412781da810b06e40db833d02aa1282041c075072e001203ac075000a04140dc81b706ae0d6c0b282f90eb901d60028105037206dc3d5807506920d543d182f90ebd01d60028037020a1eac13f81b700ea1d9404181cf0f2e059c6a387a28107001401b81050f5609fc191407580ea0c940414075806e001403a8215043206cc0dc82df05ba1e8c0b0842702ce1e5c08287ab006e06a40da87b70b760c2422f8c3d17222f546238c4303ae14140704075820a1eac0dc81b5036e2f1c5f58bef05d21e5c3e287b7062a1d52002c075000a13cc27184ef09d60214192840c810b12143be4075816a1d3c3c08075037206cc3be8315010a0b7416f83590b76043c3ab40b5800a06d40d980790421021601b81b5036e03e460840838eaa12143db4075820a1db2002c1050eda00dc3b08283000a041427981b90366138c27781b509d606dc3c0876b00ea197c5e78a11170a2f8c0e7826703e61da41c582610db61ddc1bc85e1081101d610d876c800b041401b81b9036e058419f833d02ce17e40a28155025e1eac3b287970f661d7c1418305034a073c0028075091a126c3d74075806e1c1438486b90dca02d41bd87b108361ed2002c12f0eca059c3cb8329006e073c08287ab050606e40d981b5036e01d45e78b6d178a2f2c6678541010a020c35986ad16961b1434e82d3000a2f4a097c1b9036e0cf40aa812f0ead001600283d4825f041409783590ed904be01b8185025e073c3b0418582ce1da2097c1b503662dbc0dc81b7178e0cf40aa833f0bf205841948105006e0f4c3b687610ef21d5c182849d034a061410e81d10066140c0e2812e820b03c46a1810482cf06e40da81b7067e0cf43258166806f0e7401b421b869a1daa0c0c1810eae0d2c3b5418186920d543ad41658eda1eac1a88798815f1dec3d383490f4101462198438806f06e40d984e309de06a40da81b70e9a0c743c38767015e1e2412487910ae20a342ad8365094206040c3836b02ca1e5461d8b8d17d22f446078b570932127c01b80db0f1e1e2c08081610d061e1410d867300a22ad40668d7486cb1d9c12484ef09c615c41b2436b815e0dc425042498a620dac0578767036606dc2108d85049218dc02e4531815e12840c38d8486d702bc209836b0942061c69d436b86d602bc02e86370cce34921b5c76706cb06cc0db8240815f0dac3b381b3036e0e5c1b281db0a6208dc0574531836606dc220c579174d0e5e0d981b7072e109421ecaf104762de2212c237049a2bfa1cbc1b3036e35aa1b2c4e309de0d942b8436b8ece0c743c3834906ae1e14298879486cb0d943ac85d700b90d960b284a0868b181431e4323836a2f3a18ec31d06ca1d4a18ec1b9036a0c8c18e878286470c8c1b58759068a1e1421287950bfa1e4c22087910cc214ec1cb81b309c613bc0da87670ade1564310873b0da610f42a18b7105d22e6a2a1c53b0f260c8c22087910cc20e5c1a28785084a1e542fe87670ab2188439d86d309c613bc2b7836b0a96150a1b5c1b90366042c1b582dc8a971d9c1a28785036a1d6421e871b05d208dc5e84543836e2fd411b8c188a770d143c2876706a20d3c3ca836f0eb10e5e1cb8d7b0f290e5e2e681b903661e4c2e7878b06ca1d4c086832305c50d962428792868b06e40db8365072e0cfa0b0c161068914c60dc81b706d221ba294c523040e325227ac341067a153c0d5421f8af6087a10ec65f043a0e2a26ac52909ea0f2426a452989ea2b2c1e18ace89eb0f1c1e783cd18fd0d160dc81b70c220d12273cb0f184a0fec619421f8cca087a234c5070ad903a62be80e908d1134e1f9843f1681133614e8c7718d60f9463d41dd81760772265c07902790d9e1b38d5c898f08c412044c38cca0a1c2cf42f19a7e0bc217cc1550679097615282fb05f2192c12e43978c860e5a255c1950315120e0a88107031511de2b082e688eb18b4314865688e3158c219431d863a1f12232c5370a4212b42328535083e19b465344658b0e14a2136c053072502ce1368d49016511666a581a101a6029c65544558a86152465f440f87ce31621ecc0c50acd02f62a483d8812702f40494405866202aa201c32b11110f66059822f012209ea1d1c547091d0e4e05d827a870f02f42c3841f081d0c5e2a4829883d7047c0f54257868e095c125849084af0c5c5c68257162909862f7826085e7143443642d9840e14d20eec1dd04f50ab62e282b2829f140c0a7429f806a207a12ec1950681061632f814b093a0612113c6b50d6d089633783928443182c156417b86ca03c61908d0681d31bc420140758506089202ec4ef09c615d202bc4eb09c614ba009c4c300ae060c2d184c90c8a192400980e900e9015e2d184c309661324322801300ea0e8c3248659092e33cc69f8cfb0542017428d818700ae06e42dd82e480e7089c263405d8ae635541d1846f08e2017403981a1053e02dc06380bb07b206241f0834701e205ec45988c9119a231c465888d118617ec2e782870c4609743a182cd0dca0b646c782f3044105ee2b9824106ce08b2078c1b704821dc202bc0c7014e05fc02b8d4c80e703c40398d4a81d305ec28d846f01d213cc22a40e9874611bc0d080e9028d066628381990ad90a9e6c188e30aba) (ReplayFast.packedGroup 6 0x1fc1b18d6902ce074c2d3827903ea0f2c54741f5812201fc6b4836302ce074c2d3827900be083c23281f480ff074c04882970a9209cc1b0807f0549074e16e82b10a0e074a16ec09109220b7411c8253056e2e0216ec09109222e9c11e8b79056f03ec0d542b180be0a24107809105ba08e41588d6906c60adc54342dd80be0a241078091151e0ac46b48363056f0f340b342b181220abe2838133052d0aae2d7828d050223d20aac1551af10a7611c825317010a5e21e823904a22baa0b3cb9f04722dea048c05f049608dc127824d0122059a121c52718d5024628380911a86074e68080fd0a5d024611b824b00be02446b4836317ee090c10781d28487092c0488d69046e0d8c5fb82890b4e0f2413c40918a0e092c2128d670a9209cc04882a500fe15c20b3cbfd165e06ac27284dd0a6a083c093c29d158d01fe2d08d670a9202f404a807e80bf0aac121805f053e059c04c805f04862e8c68382970556133c0d580cd1a1213945d284d7024e2e82155c1670486341c2488d670a92024404a822f0a0e0a9415785708487059c02f824f04860aac6b48ac71ad20a72121c24f1a0e059c04c805f052e0aac6b484cf0356033463b8d0909ca31e426b8c6f024f10040938242855709341278d0702ce017c5978d670a92024404a822f054a0aac157c5a100fd0aae127805f049a2cbc09f8166854b0a242d380d2853f2a3c29383cd173d0a76293839a84e7148c0028d670a92141c00c8095045e0174158860b0681090e244887682cf059c02f8b7904762bc411e8ba706c62e7c139805f02ce2de411d8af1019a2e9411e8ba706c60f245cf41f5877a2e820b3c05f046e093c2128bfd06c62fdc0b381d3879a2a8a0b3c05f046e10941278bfd019a09e41b183c917ed017e125823904a6094402f8b8115d60d8c5bd8167019a0f34543416786c62dec1e48b7e829b141c368852e81830f2c543405f829a017c2a4822f1ace025402980050a0e15d433381bd1a8a147c060414d80be04fe2a4840a821723ec140894880ff001429685070b4a351402e405f84a601fc1258257021606ac04684dd0a9e017c12b808d045a06ac272824b04a6049c1088a99027e011c243413f84ae04fc05c8063193104fe002802903da056415784f4824f02341168005007a01c408284f5055600a2085c1f503fe2dc40e98a9880bf01fc1c48d0700be0a2422d8667048501fe0a6824b0472094c1288b77173635a4577405f9a0e0a2403f805f08420014683810b0bda191414485990a69017e093852300bd049e68384210511042e1448421024d01fe0028311021601fc09f412787060bfc0cd81270a7e146c01e8166852f05340fc81f503fe2dbc0e98a8e829b2e4411b824f049a2fbc6248d69163100d601a814d053d0a3e49c830712390a2e17f851f0a5d0a0e28c8c3084cb0ddc13242678a061112132cb091831098626380728493163411842438a6a16341af838104690886283830c82db115c0b6421d860e0c5448d411f8706047c0d040c383b2030a10dc6691a55038629185290b4a038402e85e90cad08662c6823283e712ec2ef41e380ca0ee20ebc335054a09920e9c05b040e33fa0e8c527019d073e110805c815b331437486c301b616cc14b8501198a02b4375830f0afd02b666280390159071627684df0ae106fe0e987bb069a1ef20dcc2b3056a07620d4c3fd1855058624e816080cb019415b40998132154411841859af2033a03fc1950312029c054807e82c3052c1cc85b50b6d05762a385110a4232bc007801107760f740ae8161198614ba0c0cd97037d01a627585230a4201a401440a18086022e04580a082cf0bc422c416585e216720b0c2f10b71057617885b082b70bc40ad414f85e211820a3c2f11a9905161788d26825f0bc4145411d85e2078a08dc2f109610416178815c81cf0bc407340f985e2051a074c2f119bd0386178845281830bc42b440b585e21ce2057c2f10e450216178860281070bc4655407f85e2046a03ac2f10aed01be1788ca280530bc4014405d85e213da01bc57d098500ce20e80c0804b00cc0a74021823a01ba00ac12300fd001602e8037004a1dec04180af00ea0014271802109de005467d841d0ae21dc41ed8caf053a308201bc075036e00dc042821503662de427184ef0ae202d2057c025096a0012042c025000a021401b81b9036e0014437805d0f4204143cc82870f3601d401284e3004213bc00a8cfb096a10741ed879d195e0a3c14e80e90f3d02162098cfa810700940028037050e0dbc3b6407589c601d42cb84eb0a5d01d60dc81b7000a21bc02e8d01015d017601285d70009009602e802501061d5a02ec1b9036e001443780250eb600dc0d984e309de01743ae8d430eae12842b88243042a01d202ec1b9036e00144378180804b34140dc81b7000a21bc01b84f3004a138c01084ef002a128402e876b0eda1dc40c081b10ee60f6c04285c11b0a10843ba83b3092e12a41f08779086618c41e8833718ca134c63940858ee206e40db800510de1dac01b84e309de15c43bd8085082a1de424d833680bb00142508d05037206dc437805d0f3206041cb40858cd23502041c4a1072d01d60d981b709fa2e0202ec34f072d001601b80050106085403a81b700ba02145fe4083810600140828037036606dc3cc827f00ba))) (q (q (ReplayFast.packedGroup 6 0x2ce42e98a80804700f400d851716ce072c01f80110046359c01685a70096006c01e802d0b4e072c01180111ace00fc5b385170472094453b8b0107962c0a016c023003604bc1444023803600f428980230b4e163a011c01b007a144c29985230209006e03d852d007a082c112802d04020a8443e801b09f6028c06b8099083e013403e80c100b6008c1e0805f076e01841fa8d23037a020c1c8890e80fb00f4150801b009a00b412982510ba22a0200dc07b007a080443e852d0416089401682a1038e006c07385850216055408d85270192107c07583c102b2078c0ca80a100fa132c0488082803701ec029852d007a082c112802d04020a8411c825301ce16145038bc915520e240ae83330b52107c0f183b702de01fc0ca80a107ea006c2658b51055a04d45f682e90fe1039e03d803d040221f4029852d041600b40e38005009202340d5822d09da153c12e80e70cda16aa078c35b1015039e2d480c90cae02ac2f880751ae502ce1e0805e80f700b401e820b04020a840e480f10166039c05181e5051601ec08f84fa80f70794129825107122bec540807b05862c5c1748915050223a2073c0b3005a00f415080e709ca14840d5815d02b2042c1e0852701d5057601e82a10472094c6038aa90782149c601415593fa08f4527407d81120684055807d02aa1332048c135034e02420acc15d17f1046e01e82a102160e7c1e5815881cf00f40e4852e816700f4100826c80bf31bc12a8b2680b731ac12a8b24809702cc0c483ef079608ec595402d805a00f410582010542071c0e4800501ae079407885a719620a2c24a839300b6012c290817100be2ae462183c11889012e02d802d007a0a8406b85a70402072424a8393038e32c4278804b01660f340c4405b81e200b401e82a101ae169c10081c9092a0e4c10581e50516071c658800504a2016c29081710236017e02f8d23016e039a08dca7916360f0458e405b807a08040e4802d0542035c2d384950726071c0b380f109e2012c02d402d86c600f415080050326169c296853f1aae074c151802d070e0752016c1c70392023c2a3802d0e96046c02e842f0ae9064e01e81c9032600f41d183630542072429f8d5703a60a8c24a848f1a1213940eac3b909a9074e0cf80d48327064c2b841cf81aa067c199411f807a013408f82aa837b09fc4f0819991da0c1c3f64189964a08ec5fb416789e2001406781070311057611e8c6e82b301340754155880e0e9202fc05f00d9053e2ba860100b904be6808198820f041c07c404b9ace012c05e412789e20622025c22b0095047e04c81330045042e563823d154503ae5fb823d18d5016e02d83430c1e012a060cac704aa29ea059caa3047629ea02dc05b051a0aa2057c919061e202a051c0a304a6094459140a39632095462440238046095427f4091954604d45a6405f806a0a3402f4083900609fc3f4407b84a60944591828915d2132c142405b80b60a0403d405b80b6211203dc8ef069e20da02fc10b0502017a033c1cd001a0684041859480bf0c3c474405b86b60d3c4a58d211245012e00281c9039d00f6033803d019a012c14f8067007a033403d804b04a607d201ec05f007a0244033807b023e023405d887d03aa09ec15f8591015e14ca01ec07b023e017c1378067012200f40468523040e016c10c409180f6019c025809104a62a3c5d283cb0181024654c83cf177d01ee02f807b10fa041203dc07b0b4e024203dc06700be028c059807b0e8d02ce051806700be166c198803d029e0e1465f8317016605640758cf70ae5028e03383630096028a08fc04b053a1102070c0e106ae0d544254105817611540de40e1927e0d6c421407b8b120cc401e814f070a001405980830a51019e0258491052e1524283893d01c20944025849100be0e140028af700f62bcc1228a75020a0f1457a806702ba1c7a03dc04b01c2094457b807b079629d203dc04b01c2094457b849100be01ec06284ad077a2bd2082c04b055e1242070c04b09220a5c2a48507127a012c02f8105018a2e9408f80e1151d047e256824517420ef45cf410580961244048807b151e169c070c04b079e2e92048c5070979012e02f824b046e093c126804b165e2ff404680bb012221f413d8375057e0a5409380af8c9a001401e8071020a04bc1a04091849e092c025824d165e090c04880cd040e31e423283bd18dd02461e68ac68117010c074808b192d012e02f800502aa15240b3858900960c5c28385a5015e32a40cb8090815f169c2d28507062e16242a48385000a148c070805d1aae3512025c05f02ce21f402f81670b1205542a4824d04960e1400285070b4a148c02e826b0ac62cc459685750c2602bc661863d0bd214a453d802f03f6079c21f8443164a012c571407b8a0e148c16c405b8176016c03d8c95029e056408f41bd871e09ea0b3c13f02ab08dc125805f091610941b18bf702aa1cfc25b8bf90b4e0ef413c415580be11541c78cbe8123351402e851f037a15d202fc1d31a86017a03fc16f02aa078a02fc16704a601fc048805f092208e45c081ab09ca137429a820f03eb2a641e685271765059e048805f00fe12445d3823d16f206ac27284dd0a6a083c14f40c18a4e2e7a03fc1d30122017c2d3807f1ad20d8c13c816703ea08e4060820f08ca0ef45be41f58122) (ReplayFast.packedGroup 6 0x82c02781ab02ea0e4a027c02103ae119c2264007840a082c027800706d20e4c02881411a7e03ec045822f048200840d6844c8283079469f808b002101461028321009e149c1b88d79010234fc2df805109a2096a028c43b0436014403c40c1812a006c12a838d0dc61a4c0b9814b112a0a1c46f404f840a082c69f805701f611a40a084f103ca004402780cf004202ec1b080f904820304226842d00a9004669f80fb004204a42858cb1072614bc00880b30462090402a41418642081426885270282355c29f82a302de13520a0c527082605040818347004234fc00d8053089a0e4c23380b1030e121412b427192a21214406426f92b611e44ab416382c625341ad884684d719a4303863a84bf074c242815a8487008469f8821004234fc1214257913222fc46588e310660a9c2274255918222f445a882b0cba22ea04ac01b012a20aa03ccd3f00f1094e69f8053072607f2058c01b004234fc05841fd803622cc22e88c880bb047c09b805c80f3006c02988b711ae0e4c1438890804334fc03c82530286008412b82eb0de607f412a425d8cd218ea12dc16f0205087e45f88e3106623440d2821e83fb006c1ff411f823e07f2056ca0d015a287a12ccc3f156e0f046204095895e20c200bc017176900fe04a80a5067200fa12bcd3f00f2094c1d342559b32040a03cc0790a6d058e0b1835706aa2132129cd3f0a990586466882d116605844634237803608dc12041fd95a22b341f68a7c83930aec40241bd83fa07240de409b813611b20e5c01b03950946128828e825f19a414d40e781ce04ba0dac31b01890506290814080cf06d40334251862a12920ccc19911f5026e0ca819b013508f609c813b1509027e33484a9068902661ec8098810b19a4042829a8063027c018410382060f342c54103955e0f1c61140b598da31c41e08ac8813f122c05a84b709b6027a05ac48b096e02d408182748237046c242823c83ff147c23a409b813601d2061c0c3065903c607881ff0f7903c61aa80f0849f0c3c484424d890211fc409424b80e608fe1fa805483ff0d5c3df41f983f207fc1fc83fb18c107fe59183f7164105de11f81ff07ee05da11fcc5318c20f9462e41ff98a20fac62641f998a631441fe8b1a834f08fc0d38aba839307e40ff8a96837f07246298447189d046e0df811b10160d2c400423d85fa08f2124cabf026e2d6a0fecb8b156607f460b404b80960bea123caab079a304a121c8110ab2205211fc3cd077e2af211ec23d124a0d4c4a640e181c2236c45b8359105d08f617e88468477033401d40a3870602946b0405f8ca2028a02ac05f00aa1f8202fc479090a1f6a02ec05d00be0fb41fd8b5e847320444a9847d12b106a611c8b0d035230a211cc23907ee0fe458a423998760fec58942378ace08ce11984e6831b12cc0c641f583ea0522119c2330b022c52119c3e707da2c32056c9a914161144056422b80360896465821d890a1f5210ccd3f04e2102a0fdc2f705c50516025814483eb119c23184a70869079e00d828283b70324074411d8bde04720ebc01b03b502d61ce80b483ab006c12f4123824634520e9c163117d072e5c38c2b04b62c320e4c1c907e2103a0e4cc5d07be317a0e3cc1518260ef460b41938326305a0decabf03f62e620a2c4d90289069e1e38c4a832730641f88c128313142416f417787ce316a0b8ca1d07f6263a0acc159189e0efc62b411f823e29fc1f38a80823f0fec1f48adc81db03b4238403b8076047a0b3c0a7015200a20adc15b0fa5058e419835911cd0576331865f11cd056e3f183590f7105661e483c3189505563ea88c508fa232a04bc15b012d047e61783bf184d00ee1e483c3184500be017803a820b041408f883b06a221220a3cc1b079a2ab20a0c16f05a2078a097c01b131e287412d89c481070af4041410d821a0baa096c01b047d047e1a483571081046e0df87be82170134239410586aa0d6c1a7892681eb006c4fb82471439037e07a801b01be09645448b8907822e1a07acc1d155a0f0460d40e79a72039a075c01b04ae2e14585825b1841039e00d89f71ada263a02dc3b100b611ec401405b80b60eba063c19d00160b24150813c8037006c062cd3f0a6d01b60638cb900dd005e2808505002e2f0a00dc01b0642016400dc06d064a01b4073806d064a01b403c801b01d60b5410881cd001a03140ef80bb01d2014c65f40c580da01e400d80eb05aa084429180c481d734bc03640e780f20e52062c31f00f2050468b8211033a1652045c5070abe03f4317862b0a4901b6036808b040e09b2045c08b19b601b2045c06d00a60e4c65f80bb070a022c10281e1040234fc00d80fb0a5e0a64284856080db34fc03684850a55030615a82cb01e902ce29085928147192c05140af814e051a051c5530095024603a81a0810718442b5402d811202aa00cc019005901fe0cf80ce80fb01ec044816280f703240d04061815e253202dc21d00b5017e0bb8b6880bb2b9457483e715cd016e187890e809717b42f4805c807f08cc27682b2807b075c171402d803e04b2011c1d7065a118a00dc03d0036008c016850d19da33a4008824909f500b6011803d0036145c28682a119da33a400782f3018a05bc016805b01660302016c03d00361434674802305e633b400780c502de0a8428b825304a2)) (q (ReplayFast.packedGroup 6 0x3403f8a0f013a01e4013800b144602d400a8a34801b00340e683810caa01c405e8039004e023c00d8049016e01fa047c027001a06741c0838313ee263c50580790656002c4d480b50542283409e897305d204d43f7407187020e1403f809d00f2367c013800b01ea01260068381070602d403889f70092282a038c0b500e227e400a89fa80e300341c08385058e098c2018a2080930cac50682e91139000605c8001001600e604e807e800301fc05a80010172027401382a1007226b400a89aa80730dfc1c280b1007204d400a897480730dfc1c280b1026e25da00ac37f070a02c400d800d07060ba400a889e800302e400089a9007201c4047898f004e002c0248a0b05ae02d44fb8a1f0542031c506850108a21b2c07b8972811f000404e83f302e2285c2d380be80e302e44d480c1013a0294000838106fe0cbc1608a19011e287c06e8501198a1bac38880710be6124a052c9a9000202b44e280e7014a05a2056c0ad000103060008027001602b616b80b5015902fe00083f907d2286c50a8637044102e603c807f802601fa05bc079001502d610580c4814b1124000403b8446089c0ea402f807610aa004cd9d001200ba01dc0e50075028e12180211a7e360204bc07901d1022e334808a812b34fc09f409181e2056a045c60504f9021e04683e2810b141c08b852f03fe03f203cc02101160274293808705260b540d98d3f00f2010c048851301561c3c18080850ae50246045809d0a4e021c14982d500f2193c12e809107020dfc082802104bd024604580430e960274293808705260b54000800d039a0dfc5278a4907ce094c507408b8c92060c2624087812200840458527000206741c086490706194c1bf84c5030605e423783cd064e052421d811b010d024629380790376022c04e802705bd022e0dd808a811f287c21f8a18811734fc1658013001a0734108853680f30b6c06282d3001a0734009821080e300e40808d11075501be0d181a50fa501b621484a71a3501a62a2814e80bb080c0624031825600c202bc20119d5000e65e8002809f065c0a880688077038c03d403780a60bb408140338aca047c1e383cd18fa0fb4599402980521214419402980421ee200fc28706fa00da00ac015050e0c4a00ac0211a7e07c4452401380420314103820f1a7e016400980cd048a03ec205804f0036094c00a824b03f1005669f80fb08161074010801501fe01b41eb40158042092a009c01301a602dc0d884ad048a007c062820f00b2081c038820d00ee34fc07d80570052005405b8431004234fc049840b04c201ba009c013004203140198245095a023c103801f041e016469f80fb081600ec11f805c80df071c0df825280bb008403981bf0862008469f81fd0faa22cc4508307038d004e0628077002602aa028c50903e5007e0628207003e354c1c9401f803e34fc15b401f818a06dc028805d1a06007c6b3405d9a7e14dc02b8051041e081c00f80fb1a0608d409181b1095a091402c820d004209840ac405180ee03e429c806e8077006c69f853701f608340278051048a132400986470f963424256803a80a3034c68183610481013e69f8537041e0164106820700420334028805d04ca016c1fa804e80bb0174028c41d019a34fc29b8245041a08dc1198d3f0a6e015c2df80fb00420144066841d07ae01740d4806d894e113202ec02104490146049807100ee025c1078059040e0084069808f02ca331c051805100b6071c5068091061501460af820f040e028c0698059041a008469f8193006a10646138c37142e0fdc03680a5186a0b8c2538216809f008469f8537029210ec07d8469041a0c2c122801b009e08ec1df81ca809f00840a48d3f087603ec2348537041a0c2c12280511846013c61840519a7e14dc10680fb040e0c2c01080cd0992191c1c980550356079a027c0210362013c0108d3f029208e421d81550ab209ba027c3a9046e0152023c20f018900fe2d3814c802f02e40c24011808e1012003cd3f029a001c1678011059603ac010844d000a042408880f9019d00460038011007e0014021853f01aa041c01640119a7e05340038321059e0ae401f820503de0044050807b000a010c0108017014e043c03a8148802f02840648cb9008600840898d7903b610ec19e811a8023134469f80fb167a149c050807b000a010c0108011014e060c0878075099a07da008c527002e13440648cb9008600840898d79015610dc0ed816f017e051c0eb8011090a02c201fc2cb000d004612c83b5016a06046c840079a7e0534003803f03ca13c469f81a101f6024c06b80d11a0a082c075841303ca049c10283031a7e013c10f801101d60084119821c809f336c68281e504a602c4008805c807f0c84293820b009e001c002820506360b9401f8d570a7e0a8c239805102ce12cc079843900f10146642820b1a7e03ec20581ab03ae16fc181808104d606e4028403f8416001c172831b0a4e34fc07d804f09a216fc10280c9097e0294159808b035600fc19d839306be014c0f18102811734fc07d804f0816001c18d820b05ca0324052826b097e16fc1028303004210c40eb81b900a2337422640518a4e134424b809d1af212e40b78463084605840818d3f016202540d18051090a074a028c25502ba0302027cd3f01f6001c2058527040a) (ReplayFast.packedGroup 6 0x50a4e0004009800308e500160098006800300440018d3f00360314029805d00aa013c009800500121044023841709aa01241d480008013004c0018521039d001e06b8003810a0104001841d0026033c278809300ca34fc2058032800703140648007002e00340018393197e015c29181df012e021405684770531000e00980070a4e0154004835d010a0294290800b023a003c21d80030061003e003801300120844022858306ba0294005800f005a06540408085023a148428f841d167a06ac69f85bf0a4e0154010802f0032014400a82bd0566030c0ec8439097201f407084cc803303bc09240159a7e16fc02a8051007201b4092400f8026029c00e807500f5002e003801300120d740428211008a160c010800b0586012c00c810f00b1002e003801300120d7420e8085167a06ac69f85bf04220114293858300aa008400580810032017c16281f4801702942908085167a027401080a7003a051402c84b303160d9c1a3800f00e60254050800b00b600fc00d82150075003e0bb8025022900262918009001e07b40218057015a06bc29180ad0012003c0f680a90086015c00b80070192015401e808b03f60da403540098a46015c20e84b70026001c29380550826002426e81ab002a35e401681ed0256008c17b8189068e04b40108d3f00ba00a4026806f003e063c45f4015801214242918057000e032401b400980ae004c0038d3f09f1001e0098005800a001a001c0211a7e00d404a805b0aca040c2ab828700c10006015801500c6000c0128001191203140138205189e081c29f836d0146341c00480790381018e0138003018a081c567820500e2313a000c0011a7e16b42b940019a7e0002013c0c5004e004c03380050421009e69f820b041a1434013806302663222013cc4f17ba000c029801b180209dc13180210f9a002416a8c67004e271a031c2010aaa000c031820d0402082c0468069045a05ec5678c4f000601c609d804e80d309b40014063813202e202cc0210291011e00d84e0804f02d468340059a7e153402080b50a1202942908047059a001401385dd00b21132013c2cd1a7e14dc19080410a120294031802680b3006c06f40278a42011c02c802680c734fc57680510a6e142405282d3059a018c29381570966120c25580b304d1018e05a82cd000a018a01fc0211a7e01cc2ad803480132b3c09a8b60800b34fc28385730cd207a424a85710a8e342c10c803f000a1c3c03485730cd201c409981c5000e04bc04f807709ae00246a880cb019a022404d403f8ae619a431b803f098101f601080ae80db020c1b9406b810201f202ec5f700421f7a02cc091090a02da00ec1950039013e00880b0803b054c0274011803a031402a8aed00a632fc1c981dd00fe008400d807300b2022c0988d0b096e017466d80070022069a02ec01d00a632fc062807f00b2022c098802103ba015400d8073004a0e4c02e808700d5016602980c507260784056401d803a031402c8053040a0e4a02cc0130036016402980c503ba08241c981e103be321466d80d90a4e069a035c24501fd0166009801d00d5015602a805880d7006c0108cdb013a01ac3f085e300a632fc10980c50726077c0e680bb03ba0e74039806d011e143a036c7d30fc600a4048806f0b6e1b7c37186db0d9e1a4c369811905de1c6c3ed81910fa205cc251849d0fb201b43ee406b818a014c0ee801b114e006c02980c503ba008424287ce80c703ac192818d0899015619080c4801306d42f84003815609145598003187214541e380548007030412280bd16aa000c60b813900d62e2c281844b156606f40044003817a2d540358b8b018a07bc13386a50d12091455980030e56307c06d8062800702f45aa806b1716112c09b852700062c42035c0bf00d6042a060cc27079a02fe0098ab280ab015461740bd805602ae009847280c70ad460640558a420292024c23d049100c600981a6803302ac00c802c804734fc062820705ea02fc05e80310092018c0cd85230a5e142c123801b00a60b9c02a844d05c604ac01140bf8402031205ec5090a460292018c0c50056081c03182f5033602f404b81a70062070a05ec20703c9012602482f50a4607ac103812100c6366408681a680930bd4291804903d5021627284dd0149010669f8040809b14f444c4041817a142c2938d3f001a029428f85210a6e02141d6804d008205b423584e9059a03ac02a40bd809a142c02084f8816f058c0e940a1816e028202fc05f05f500f601e837281730f8401240b784520c5412740a18632249204ac19913c20e8203fc095197d019e0038210806f029c033817d0141005e69f81290c8e1314029841d0a3a004c081829100a6040c01b807f02fe005a057c24d04e102b628480a59a7e14ba050c0a105cd00ce019802502050196032816e810b34fc00980070a6d00060008084800f0004003408f800202ba044c00101d901f6000807c805b0004016407b800201ea03fc00103c50196000806480f3000404440718002195a024c207028500be000802e804b0084115400382d6000c012403985ca02d41704027804e0f1c1df8ac2804f318c1e68ac4802b004c06b400d9a7e0532005c2510392205a000c0130002067c0e840018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19302 : (runProg 6 (evenMask 217) (s19302,get4 s19302 0) p19302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  intro h36 h44 h72 h86 h88 h90 h100 h102 h108 h112 h116 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u72 Z793 72) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19302 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5001,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 Z1000 116),Z6318,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1978,Z7446,Z1978,Z1978⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z206 1),(R Z5282 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,Z6729,Z1186,Z1186⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7739,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3380⟩,⟨⟨(R Z484 u26 26),Z5491,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1393,Z6936,Z1393,Z1393⟩,(R u49 Z2549 49),Z3733⟩,⟨⟨Z714,Z6006,Z714,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7200,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2826 63),(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5055,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,Z6402,Z1044,Z1044⟩,⟨(R u112 (R u72 Z2076 72) 112),(R Z7520 u88 88),(R u112 (R u72 Z2076 72) 112),(R u112 (R u72 Z2076 72) 112)⟩,Z3199⟩,⟨⟨Z267,(R (R Z5343 u86 86) u102 102),Z267,Z267⟩,⟨(R Z1259 u26 26),Z6777,(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2366,Z3491⟩,⟨⟨(R u79 Z545 79),Z5656,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1431 90),Z6978,(R u90 Z1431 90),(R u90 Z1431 90)⟩,(R u116 (R u113 Z2623 113) 116),Z3829⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z6098,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7239,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u116 Z2886 116),Z4502⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5137,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z6478,Z1082,Z1082⟩,⟨Z2145,Z7579,Z2145,Z2145⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z341 79),(R Z5372 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1321 90),Z6827,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u112 (R (R Z2501 u108 108) u111 111) 112),Z3551⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5740,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1496,Z7015,Z1496,Z1496⟩,(R u49 Z2719 49),Z3878⟩,⟨⟨Z887,Z6170,Z887,Z887⟩,⟨(R u36 Z1822 36),Z7288,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u113 Z2947 113),(R Z4921 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5207 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,Z6602,Z1129,Z1129⟩,⟨(R Z2184 u108 108),Z7683,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z426 1),(R Z5411 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1337 90),Z6886,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u113 Z2528 113),Z3617⟩,⟨⟨(R u79 Z660 79),Z5879,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u26 26),Z7130,(R Z1525 u26 26),(R Z1525 u26 26)⟩,Z2776,(R Z4190 u86 86)⟩,⟨⟨Z950,Z6242,Z950,Z950⟩,⟨Z1927,Z7368,Z1927,Z1927⟩,(R u63 Z3024 63),(R (R Z4950 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5010 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1010,Z6346,Z1010,Z1010⟩,⟨Z2006,Z7460,Z2006,Z2006⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z221 65),(R Z5315 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R Z6750 u88 88),Z1193,Z1193⟩,⟨Z2300,Z7752,Z2300,Z2300⟩,Z3418⟩,⟨⟨(R u90 Z495 90),Z5587,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1401,(R Z6947 u88 88),Z1401,Z1401⟩,(R u116 (R u113 Z2569 113) 116),Z3741⟩,⟨⟨(R Z718 u80 80),Z6034,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1617,(R Z7206 u88 88),Z1617,Z1617⟩,(R u127 Z2841 127),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5073 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,Z6418,Z1063,Z1063⟩,⟨Z2110,(R Z7527 u88 88),Z2110,Z2110⟩,Z3211⟩,⟨⟨(R u72 Z284 72),(R Z5351 u86 86),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u90 Z1265 90),Z6791,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u112 Z2377 112),Z3498⟩,⟨⟨(R u79 Z556 79),(R Z5691 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z6984,Z1447,Z1447⟩,(R u113 Z2635 113),Z3845⟩,⟨⟨Z811,(R Z6114 u88 88),Z811,Z811⟩,⟨Z1712,Z7247,Z1712,Z1712⟩,(R u116 Z2902 116),Z4544⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5147,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,Z6502,Z1086,Z1086⟩,⟨(R u44 Z2151 44),Z7641,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u72 Z383 72),(R (R Z5387 u86 86) u102 102),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u90 Z1325 90),Z6838,(R u90 Z1325 90),(R u90 Z1325 90)⟩,(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),Z3559⟩,⟨⟨(R u15 Z621 15),(R Z5750 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1502,Z7051,Z1502,Z1502⟩,(R u113 Z2733 113),Z3883⟩,⟨⟨(R u90 Z905 90),Z6186,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z7305,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u113 Z2956 113),Z4934⟩⟩,⟨⟨⟨Z139,Z5219,Z139,Z139⟩,⟨Z1153,Z6638,Z1153,Z1153⟩,⟨Z2189,Z7693,Z2189,Z2189⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u65 Z441 65),Z5432,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z6899,Z1343,Z1343⟩,(R u113 Z2532 113),Z3632⟩,⟨⟨Z683,Z5951,Z683,Z683⟩,⟨(R u90 Z1533 90),Z7150,(R u90 Z1533 90),(R u90 Z1533 90)⟩,Z2781,(R Z4262 u86 86)⟩,⟨⟨Z966,Z6258,Z966,Z966⟩,⟨Z1931,(R Z7409 u88 88),Z1931,Z1931⟩,(R u127 Z3057 127),(R Z4957 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5026 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1017 u88 88),(R Z6359 u88 88),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2028 u111 111),(R Z7501 u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z232 65),(R Z5320 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1203 u8 8),Z6754,(R Z1203 u8 8),(R Z1203 u8 8)⟩,(R Z2344 u111 111),Z3452⟩,⟨⟨(R u90 Z505 90),Z5600,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1411,(R Z6952 u88 88),Z1411,Z1411⟩,(R u113 Z2573 113),Z3771⟩,⟨⟨(R u15 Z731 15),Z6050,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1631,Z7227,Z1631,Z1631⟩,(R u127 Z2850 127),Z4358⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5085 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),Z6442,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2133,(R Z7537 u88 88),Z2133,Z2133⟩,Z3220⟩,⟨⟨(R u15 Z317 15),(R Z5360 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1274,(R Z6797 u88 88),Z1274,Z1274⟩,(R u112 Z2386 112),Z3521⟩,⟨⟨Z567,(R Z5707 u124 124),Z567,Z567⟩,⟨Z1470,Z6991,Z1470,Z1470⟩,(R (R u116 Z2695 116) u124 124),Z3854⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6130,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7253,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u49 Z2920 49),Z4646⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5196 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1090,Z6530,Z1090,Z1090⟩,⟨Z2156,Z7648,Z2156,Z2156⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5395 u86 86) u124 124),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u90 Z1329 90),Z6846,(R u90 Z1329 90),(R u90 Z1329 90)⟩,(R u49 Z2512 49),Z3578⟩,⟨⟨(R u79 Z645 79),(R (R Z5800 u102 102) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,Z7080,Z1509,Z1509⟩,(R u113 Z2745 113),(R Z4060 u86 86)⟩,⟨⟨Z925,Z6202,Z925,Z925⟩,⟨Z1873,(R Z7318 u88 88),Z1873,Z1873⟩,(R Z2987 u26 26),(R Z4940 u86 86)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5247,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1171,Z6670,Z1171,Z1171⟩,⟨(R (R Z2240 u108 108) u111 111),Z7704,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u65 Z450 65),Z5447,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,Z6906,Z1369,Z1369⟩,(R u113 Z2537 113),Z3661⟩,⟨⟨Z693,Z5970,Z693,Z693⟩,⟨(R u90 Z1545 90),Z7186,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R (R Z2802 u86 86) u102 102),(R (R Z4278 u86 86) u102 102)⟩,⟨⟨Z971,Z6278,Z971,Z971⟩,⟨Z1936,Z7424,Z1936,Z1936⟩,(R Z3068 u124 124),Z4980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,(R Z6378 u88 88),Z1027,Z1027⟩,⟨(R u36 Z2042 36),(R Z7510 u88 88),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3192⟩,⟨⟨(R u65 Z239 65),(R (R Z5325 u86 86) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,Z6762,Z1235,Z1235⟩,Z2356,Z3464⟩,⟨⟨(R u15 Z531 15),Z5607,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1421 90),Z6971,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2594,Z3816⟩,⟨⟨(R u79 Z749 79),Z6070,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1657 u80 80) u88 88),Z7231,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2874,Z4470⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5099,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1078,Z6458,Z1078,Z1078⟩,⟨(R u44 Z2138 44),(R Z7551 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3224⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z5367 u86 86),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1317 90),Z6818,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R Z2399 u102 102),Z3540⟩,⟨⟨(R u44 Z581 44),(R Z5730 u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1490,Z6999,Z1490,Z1490⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124),Z3868⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6146,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z7264,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u49 Z2932 49),(R Z4905 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5201 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1094,Z6546,Z1094,Z1094⟩,⟨Z2172,Z7660,Z2172,Z2172⟩,Z3264⟩,⟨⟨Z406,(R (R Z5401 u86 86) u124 124),Z406,Z406⟩,⟨(R u90 Z1333 90),Z6854,(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u49 Z2524 49),Z3613⟩,⟨⟨(R u79 Z656 79),(R (R Z5814 u102 102) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R Z7094 u88 88),Z1516,Z1516⟩,Z2768,Z4130⟩,⟨⟨Z939,Z6226,Z939,Z939⟩,⟨(R Z1919 u102 102),Z7341,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u90 Z2998 90),(R Z4945 u86 86)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5263,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1179 u88 88),Z6719,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z7716,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3352⟩,⟨⟨Z472,Z5461,Z472,Z472⟩,⟨Z1388,Z6915,Z1388,Z1388⟩,Z2541,Z3697⟩,⟨⟨Z702,Z5986,Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7191,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2806,(R Z4294 u86 86)⟩,⟨⟨Z981,Z6298,Z981,Z981⟩,⟨Z1942,Z7435,Z1942,Z1942⟩,Z3124,Z4988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5003 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1004,Z6322,Z1004,Z1004⟩,⟨Z2001,Z7451,Z2001,Z2001⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z211 1),(R Z5310 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1187,Z6731,Z1187,Z1187⟩,⟨(R u44 Z2258 44),Z7740,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3412⟩,⟨⟨(R Z485 u26 26),Z5500,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1394,Z6939,Z1394,Z1394⟩,(R u49 Z2550 49),Z3735⟩,⟨⟨Z715,Z6014,Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7203 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2834 127),Z4318⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5057 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1045,Z6406,Z1045,Z1045⟩,⟨Z2083,(R Z7522 u88 88),Z2083,Z2083⟩,Z3200⟩,⟨⟨(R Z271 u8 8),(R Z5345 u86 86),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1260 u26 26),Z6782,(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2367,Z3493⟩,⟨⟨(R u79 Z550 79),Z5660,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1432 90),Z6980,(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u116 (R u113 Z2624 113) 116),Z3830⟩,⟨⟨(R u15 Z759 15),Z6102,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7240,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u116 Z2891 116),Z4510⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5141,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,Z6486,Z1083,Z1083⟩,⟨Z2146,Z7633,Z2146,Z2146⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z343 79),(R (R Z5383 u86 86) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1322 90),Z6829,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),Z3553⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5741 u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1497,Z7020,Z1497,Z1497⟩,(R u113 Z2727 113),Z3879⟩,⟨⟨(R Z888 u26 26),Z6174,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7292,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u113 Z2952 113),Z4922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5211,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,Z6606,Z1130,Z1130⟩,⟨(R Z2186 u108 108),Z7688,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5415 u86 86) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1338 90),Z6890,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u113 Z2529 113),Z3618⟩,⟨⟨Z669,Z5891,Z669,Z669⟩,⟨(R Z1526 u26 26),Z7131,(R Z1526 u26 26),(R Z1526 u26 26)⟩,Z2777,Z4210⟩,⟨⟨Z952,Z6246,Z952,Z952⟩,⟨Z1928,(R Z7400 u88 88),Z1928,Z1928⟩,(R u63 Z3025 63),(R Z4951 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5011,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 Z1011 116),(R Z6350 u88 88),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2009,Z7472,Z2009,Z2009⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z225 65),(R Z5316 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1195,Z6751,Z1195,Z1195⟩,⟨Z2318,Z7758,Z2318,Z2318⟩,Z3420⟩,⟨⟨(R u90 Z497 90),Z5591,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1402,(R Z6948 u88 88),Z1402,Z1402⟩,(R u116 (R u113 Z2570 113) 116),Z3756⟩,⟨⟨(R Z720 u80 80),Z6038,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1628,(R Z7208 u88 88),Z1628,Z1628⟩,(R u127 Z2846 127),Z4342⟩⟩,⟨⟨⟨Z35,(R Z5077 u86 86),Z35,Z35⟩,⟨Z1069,Z6422,Z1069,Z1069⟩,⟨Z2112,(R Z7529 u88 88),Z2112,Z2112⟩,Z3212⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5352 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),(R Z6794 u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u112 Z2378 112),Z3500⟩,⟨⟨(R u79 Z557 79),Z5692,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,Z6985,Z1452,Z1452⟩,(R u113 Z2636 113),Z3847⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6118,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1737,Z7248,Z1737,Z1737⟩,(R Z2909 u88 88),Z4550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5177,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1087,Z6506,Z1087,Z1087⟩,⟨(R u44 Z2152 44),Z7643,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u72 Z386 72),(R (R (R Z5388 u86 86) u102 102) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u90 Z1326 90),Z6839,(R u90 Z1326 90),(R u90 Z1326 90)⟩,(R u49 Z2509 49),Z3560⟩,⟨⟨(R u15 Z622 15),Z5751,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z7054 u88 88),Z1503,Z1503⟩,(R u113 Z2738 113),Z3885⟩,⟨⟨(R Z913 u86 86),Z6190,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1831 36),(R Z7307 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u113 Z2958 113),(R Z4935 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5220 u124 124),Z141,Z141⟩,⟨Z1154,Z6650,Z1154,Z1154⟩,⟨(R (R Z2236 u108 108) u111 111),Z7695,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z446 65),Z5436,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z6902,Z1345,Z1345⟩,(R u113 Z2533 113),Z3637⟩,⟨⟨Z688,Z5958,Z688,Z688⟩,⟨(R u90 Z1538 90),Z7162,(R u90 Z1538 90),(R u90 Z1538 90)⟩,Z2790,(R Z4266 u86 86)⟩,⟨⟨Z967,Z6262,Z967,Z967⟩,⟨Z1932,Z7412,Z1932,Z1932⟩,(R u127 Z3061 127),Z4963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5027 u102 102) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z6362 u88 88),Z1023,Z1023⟩,⟨Z2030,(R Z7502 u88 88),Z2030,Z2030⟩,Z3177⟩,⟨⟨(R u65 Z233 65),(R Z5321 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1204,Z6755,Z1204,Z1204⟩,(R Z2345 u111 111),Z3456⟩,⟨⟨Z507,Z5601,Z507,Z507⟩,⟨Z1412,(R Z6955 u88 88),Z1412,Z1412⟩,(R u113 Z2574 113),Z3773⟩,⟨⟨(R u15 Z741 15),Z6054,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1654 u88 88),Z7228,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u127 Z2852 127),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5086 u86 86) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u86 86),Z6446,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2134,(R Z7544 u88 88),Z2134,Z2134⟩,Z3221⟩,⟨⟨(R u15 Z318 15),(R (R Z5364 u86 86) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,(R Z6799 u88 88),Z1287,Z1287⟩,(R u112 Z2387 112),Z3522⟩,⟨⟨Z577,(R Z5722 u102 102),Z577,Z577⟩,⟨Z1471,Z6992,Z1471,Z1471⟩,(R u116 (R Z2696 u100 100) 116),Z3860⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6134,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1763 u102 102),Z7255,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u49 Z2921 49),Z4706⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5197 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,Z6534,Z1091,Z1091⟩,⟨Z2168,Z7650,Z2168,Z2168⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z5396 u86 86),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u90 Z1330 90),Z6847,(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u49 Z2514 49),Z3589⟩,⟨⟨(R u79 Z646 79),(R Z5804 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z7085 u88 88),Z1510,Z1510⟩,Z2750,Z4062⟩,⟨⟨Z926,Z6206,Z926,Z926⟩,⟨Z1881,(R Z7319 u88 88),Z1881,Z1881⟩,(R Z2989 u26 26),(R Z4941 u86 86)⟩⟩,⟨⟨⟨Z175,Z5255,Z175,Z175⟩,⟨Z1174,Z6710,Z1174,Z1174⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7706,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3317⟩,⟨⟨(R u65 Z452 65),Z5451,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,Z6907,Z1370,Z1370⟩,(R u113 Z2538 113),Z3680⟩,⟨⟨Z695,(R Z5974 u88 88),Z695,Z695⟩,⟨(R Z1550 u86 86),Z7187,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R (R Z2803 u86 86) u102 102),(R Z4282 u86 86)⟩,⟨⟨Z972,Z6286,Z972,Z972⟩,⟨Z1937,Z7427,Z1937,Z1937⟩,Z3084,(R Z4982 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5040 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R Z6386 u88 88),Z1031,Z1031⟩,⟨(R u112 Z2064 112),(R Z7512 u88 88),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3194⟩,⟨⟨Z244,(R Z5326 u86 86),Z244,Z244⟩,⟨Z1247,Z6763,Z1247,Z1247⟩,Z2357,Z3465⟩,⟨⟨(R u79 Z539 79),(R (R Z5623 u102 102) u124 124),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1422 90),Z6972,(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u49 Z2610 49),Z3817⟩,⟨⟨(R u79 Z751 79),Z6078,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7236,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2875,(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5127,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z6462,Z1079,Z1079⟩,⟨(R u44 Z2139 44),(R Z7562 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3225⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z5368 u86 86),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1318 90),Z6819,(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u63 (R u15 Z2417 15) 63),Z3545⟩,⟨⟨(R u44 Z585 44),Z5735,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1491,Z7007,Z1491,Z1491⟩,Z2700,Z3873⟩,⟨⟨Z864,Z6154,Z864,Z864⟩,⟨(R Z1815 u100 100),Z7268,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2940 113),Z4909⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5203 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z6554,Z1095,Z1095⟩,⟨Z2179,Z7663,Z2179,Z2179⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z414 1),(R Z5402 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1334 90),Z6855,(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u113 Z2525 113),Z3614⟩,⟨⟨(R u79 Z657 79),(R (R Z5816 u102 102) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,Z7111,Z1520,Z1520⟩,Z2769,Z4142⟩,⟨⟨Z940,Z6230,Z940,Z940⟩,⟨(R Z1920 u102 102),Z7353,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u90 Z3009 90),(R Z4946 u86 86)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5265,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1180 u88 88),Z6720,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z7728,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3357⟩,⟨⟨(R Z480 u26 26),(R Z5462 u124 124),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1389,Z6930,Z1389,Z1389⟩,(R u49 Z2546 49),Z3703⟩,⟨⟨Z704,Z5990,Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7192,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2814 63),(R Z4302 u86 86)⟩,⟨⟨Z982,Z6302,Z982,Z982⟩,⟨Z1943,Z7437,Z1943,Z1943⟩,(R u63 Z3127 63),(R Z4989 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5004,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1005 116),Z6326,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2002,Z7453,Z2002,Z2002⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z213 1),Z5311,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1189,Z6741,Z1189,Z1189⟩,⟨(R u44 (R u36 Z2262 36) 44),Z7741,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3413⟩,⟨⟨(R u90 Z488 90),(R Z5506 u124 124),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1399,Z6942,Z1399,Z1399⟩,(R u49 Z2551 49),Z3738⟩,⟨⟨Z716,Z6026,Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7204 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2837 127),Z4322⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z6410,Z1046,Z1046⟩,⟨Z2107,(R Z7523 u88 88),Z2107,Z2107⟩,Z3201⟩,⟨⟨(R Z273 u8 8),(R Z5349 u86 86),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u90 Z1262 90),Z6783,(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2368,Z3495⟩,⟨⟨(R u79 Z551 79),(R Z5661 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1434 90),Z6982,(R u90 Z1434 90),(R u90 Z1434 90)⟩,(R u113 Z2632 113),Z3832⟩,⟨⟨(R u15 Z761 15),Z6106,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7241,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u116 Z2896 116),Z4527⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5145,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1084,Z6490,Z1084,Z1084⟩,⟨(R u44 Z2147 44),Z7634,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5384 u86 86) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1323 90),Z6830,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),Z3555⟩,⟨⟨Z618,Z5742,Z618,Z618⟩,⟨Z1499,Z7032,Z1499,Z1499⟩,(R u113 Z2731 113),Z3880⟩,⟨⟨(R Z889 u26 26),(R Z6178 u88 88),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1825 36),(R Z7293 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u113 Z2953 113),Z4924⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5214,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z6622,Z1141,Z1141⟩,⟨Z2187,Z7689,Z2187,Z2187⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z437 65),(R Z5416 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1339 90),Z6891,(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u113 Z2530 113),Z3619⟩,⟨⟨Z671,Z5895,Z671,Z671⟩,⟨(R u90 Z1527 90),Z7135,(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2778,Z4250⟩,⟨⟨Z964,Z6250,Z964,Z964⟩,⟨Z1929,(R Z7401 u88 88),Z1929,Z1929⟩,(R u63 Z3037 63),Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5022 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1012 116),(R Z6354 u88 88),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R Z2025 u111 111),(R Z7494 u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5318 u86 86) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,Z6752,Z1197,Z1197⟩,⟨Z2319,Z7768,Z2319,Z2319⟩,Z3446⟩,⟨⟨(R u90 Z501 90),(R Z5596 u124 124),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1403,(R Z6949 u88 88),Z1403,Z1403⟩,(R u116 (R u113 Z2571 113) 116),Z3763⟩,⟨⟨(R Z723 u80 80),Z6042,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1629,(R Z7213 u88 88),Z1629,Z1629⟩,(R u127 Z2847 127),Z4343⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5079 u86 86) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z6426,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2113,(R Z7530 u88 88),Z2113,Z2113⟩,Z3217⟩,⟨⟨(R u15 Z314 15),(R (R Z5354 u86 86) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1268 90),(R Z6795 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,Z2381,Z3517⟩,⟨⟨Z562,(R Z5696 u124 124),Z562,Z562⟩,⟨Z1464,Z6986,Z1464,Z1464⟩,(R u116 Z2680 116),Z3848⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6122,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z7249,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2912,Z4551⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5192 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z6510,Z1088,Z1088⟩,⟨Z2153,Z7644,Z2153,Z2153⟩,(R u127 Z3254 127)⟩,⟨⟨(R u72 Z392 72),(R (R Z5389 u86 86) u102 102),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u90 Z1327 90),Z6840,(R u90 Z1327 90),(R u90 Z1327 90)⟩,(R u49 Z2510 49),Z3561⟩,⟨⟨(R u15 Z634 15),(R Z5752 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z7071,Z1504,Z1504⟩,(R u113 Z2739 113),Z3915⟩,⟨⟨Z917,Z6194,Z917,Z917⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z7308 u88 88),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,Z2965,(R Z4937 u86 86)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5236,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1167,Z6658,Z1167,Z1167⟩,⟨(R (R Z2237 u108 108) u111 111),Z7696,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u65 Z447 65),(R Z5441 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z6903 u88 88),Z1355,Z1355⟩,(R u113 Z2534 113),Z3639⟩,⟨⟨Z689,Z5962,Z689,Z689⟩,⟨(R u90 Z1539 90),(R Z7174 u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R Z2800 u102 102),(R Z4270 u86 86)⟩,⟨⟨Z969,Z6266,Z969,Z969⟩,⟨Z1934,Z7421,Z1934,Z1934⟩,(R u127 Z3062 127),(R Z4964 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5028 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R Z6370 u88 88),Z1025,Z1025⟩,⟨Z2033,(R Z7503 u88 88),Z2033,Z2033⟩,Z3182⟩,⟨⟨(R u65 Z237 65),(R Z5322 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1205 u8 8),Z6756,(R Z1205 u8 8),(R Z1205 u8 8)⟩,(R Z2347 u111 111),Z3458⟩,⟨⟨(R u15 Z518 15),Z5605,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R Z6957 u88 88),Z1413,Z1413⟩,(R u113 Z2575 113),Z3774⟩,⟨⟨(R u79 Z747 79),Z6058,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1655 u80 80),Z7229,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2855,Z4366⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5090,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,Z6450,Z1075,Z1075⟩,⟨Z2135,(R Z7548 u88 88),Z2135,Z2135⟩,Z3222⟩,⟨⟨(R u15 Z320 15),(R Z5365 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1315 90),(R Z6804 u88 88),(R u90 Z1315 90),(R u90 Z1315 90)⟩,(R u112 Z2390 112),Z3528⟩,⟨⟨Z579,(R (R Z5723 u102 102) u124 124),Z579,Z579⟩,⟨Z1478,Z6993,Z1478,Z1478⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3861⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6138,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1770 36),Z7256,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u49 Z2927 49),Z4726⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5199 u86 86) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1092,Z6538,Z1092,Z1092⟩,⟨Z2169,Z7652,Z2169,Z2169⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z5397 u86 86),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u90 Z1331 90),Z6848,(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R u49 Z2515 49),Z3595⟩,⟨⟨(R u79 Z647 79),(R (R Z5805 u102 102) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1514,(R Z7088 u88 88),Z1514,Z1514⟩,Z2753,Z4118⟩,⟨⟨Z934,Z6210,Z934,Z934⟩,⟨Z1894,Z7332,Z1894,Z1894⟩,(R Z2990 u26 26),(R (R Z4943 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5259 u102 102),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1176 u88 88),Z6714,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2245 44),Z7708,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3324⟩,⟨⟨Z455,(R Z5455 u102 102),Z455,Z455⟩,⟨Z1375,Z6908,Z1375,Z1375⟩,(R u113 Z2539 113),Z3682⟩,⟨⟨Z696,Z5978,Z696,Z696⟩,⟨Z1553,(R Z7188 u88 88),Z1553,Z1553⟩,(R (R Z2804 u86 86) u102 102),(R Z4286 u86 86)⟩,⟨⟨Z975,Z6290,Z975,Z975⟩,⟨Z1940,Z7432,Z1940,Z1940⟩,(R u44 Z3087 44),Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5045 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R Z6394 u88 88),Z1032,Z1032⟩,⟨(R u112 (R u72 Z2065 72) 112),(R Z7513 u88 88),(R u112 (R u72 Z2065 72) 112),(R u112 (R u72 Z2065 72) 112)⟩,Z3195⟩,⟨⟨Z247,(R Z5340 u86 86),Z247,Z247⟩,⟨Z1248,Z6769,Z1248,Z1248⟩,Z2358,Z3488⟩,⟨⟨(R u79 Z543 79),(R Z5630 u124 124),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1426,Z6973,Z1426,Z1426⟩,(R u116 (R u113 Z2621 113) 116),Z3823⟩,⟨⟨(R u79 Z752 79),Z6086,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7237,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2883,Z4482⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5135,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1080,Z6466,Z1080,Z1080⟩,⟨(R u44 Z2140 44),Z7567,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3226⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z5370 u86 86),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 Z1319 90),Z6820,(R u90 Z1319 90),(R u90 Z1319 90)⟩,(R u63 (R u15 Z2421 15) 63),Z3546⟩,⟨⟨(R Z612 u80 80),(R Z5736 u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1494,Z7009,Z1494,Z1494⟩,(R u49 Z2706 49),Z3874⟩,⟨⟨(R Z885 u26 26),Z6162,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1819 36),Z7270,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u113 Z2943 113),Z4910⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5205 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,Z6562,Z1096,Z1096⟩,⟨Z2180,Z7665,Z2180,Z2180⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z5406 u86 86) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1335 90),Z6861,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u113 Z2526 113),Z3615⟩,⟨⟨(R u79 Z658 79),(R Z5841 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1521 u26 26),Z7126,(R Z1521 u26 26),(R Z1521 u26 26)⟩,Z2773,Z4146⟩,⟨⟨Z948,Z6234,Z948,Z948⟩,⟨(R Z1922 u102 102),Z7355,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u90 Z3010 90),(R Z4947 u86 86)⟩⟩,⟨⟨⟨Z194,(R Z5266 u124 124),Z194,Z194⟩,⟨Z1183,Z6721,Z1183,Z1183⟩,⟨(R u44 Z2252 44),Z7733,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3366⟩,⟨⟨(R Z482 u26 26),Z5463,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1390,(R Z6932 u88 88),Z1390,Z1390⟩,(R u49 Z2547 49),Z3704⟩,⟨⟨Z705,Z5994,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7193,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2815 63),(R (R Z4306 u86 86) u124 124)⟩,⟨⟨Z984,Z6306,Z984,Z984⟩,⟨Z1944,Z7442,Z1944,Z1944⟩,(R u63 Z3128 63),Z4991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5009,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 Z1006 116),Z6342,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2004,Z7459,Z2004,Z2004⟩,(R u127 Z3154 127)⟩,⟨⟨Z218,(R Z5314 u86 86),Z218,Z218⟩,⟨Z1191,Z6749,Z1191,Z1191⟩,⟨Z2295,Z7746,Z2295,Z2295⟩,Z3417⟩,⟨⟨(R u90 Z491 90),Z5507,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1400,Z6944,Z1400,Z1400⟩,(R u116 (R u113 Z2568 113) 116),Z3739⟩,⟨⟨Z717,Z6030,Z717,Z717⟩,⟨Z1606,(R Z7205 u88 88),Z1606,Z1606⟩,(R u127 Z2840 127),Z4326⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5070,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,Z6414,Z1048,Z1048⟩,⟨Z2108,(R Z7524 u88 88),Z2108,Z2108⟩,Z3203⟩,⟨⟨(R u72 Z275 72),(R (R Z5350 u86 86) u124 124),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u90 Z1264 90),Z6784,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u112 Z2375 112),Z3496⟩,⟨⟨(R u79 Z555 79),Z5662,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1445 u124 124),Z6983,(R Z1445 u124 124),(R Z1445 u124 124)⟩,(R u113 Z2633 113),Z3842⟩,⟨⟨(R u15 Z764 15),Z6110,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7246,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u116 Z2897 116),Z4542⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5146 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1085,Z6494,Z1085,Z1085⟩,⟨(R u44 Z2150 44),Z7637,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u72 Z380 72),(R (R Z5385 u86 86) u102 102),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u90 Z1324 90),Z6837,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u112 (R (R Z2504 u80 80) u111 111) 112),Z3557⟩,⟨⟨(R u15 Z620 15),Z5744,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1500,Z7043,Z1500,Z1500⟩,(R u113 Z2732 113),Z3881⟩,⟨⟨(R u90 Z904 90),Z6182,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7296,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u113 Z2955 113),Z4926⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5215,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,Z6630,Z1142,Z1142⟩,⟨(R Z2188 u108 108),Z7690,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5417 u86 86) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1340 90),Z6893,(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u113 Z2531 113),Z3620⟩,⟨⟨Z677,Z5915,Z677,Z677⟩,⟨(R u90 Z1532 90),Z7136,(R u90 Z1532 90),(R u90 Z1532 90)⟩,Z2779,(R Z4254 u86 86)⟩,⟨⟨Z965,Z6254,Z965,Z965⟩,⟨Z1930,(R Z7402 u88 88),Z1930,Z1930⟩,(R u127 Z3056 127),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5023 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1016 116),(R Z6358 u88 88),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R Z2027 u111 111),(R Z7499 u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z227 65),(R Z5319 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,Z6753,Z1200,Z1200⟩,⟨Z2326,Z7801,Z2326,Z2326⟩,Z3451⟩,⟨⟨(R u90 Z504 90),(R Z5599 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1404,(R Z6951 u88 88),Z1404,Z1404⟩,(R u113 Z2572 113),Z3765⟩,⟨⟨(R u15 Z726 15),(R Z6046 u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1630,Z7225,Z1630,Z1630⟩,(R u127 Z2849 127),Z4350⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5081 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),Z6434,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2128,(R Z7532 u88 88),Z2128,Z2128⟩,Z3218⟩,⟨⟨(R u15 Z315 15),(R Z5356 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,(R Z6796 u88 88),Z1273,Z1273⟩,Z2384,Z3519⟩,⟨⟨Z565,Z5697,Z565,Z565⟩,⟨Z1465,Z6990,Z1465,Z1465⟩,(R (R u116 (R Z2694 u100 100) 116) u124 124),Z3849⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6126,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7250,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u49 Z2917 49),(R Z4618 u102 102)⟩⟩,⟨⟨⟨Z87,(R Z5193 u86 86),Z87,Z87⟩,⟨Z1089,Z6526,Z1089,Z1089⟩,⟨Z2155,Z7645,Z2155,Z2155⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z5394 u86 86),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u90 Z1328 90),Z6841,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u49 Z2511 49),Z3575⟩,⟨⟨Z643,(R Z5796 u102 102),Z643,Z643⟩,⟨Z1508,Z7078,Z1508,Z1508⟩,(R u113 Z2744 113),(R Z4058 u86 86)⟩,⟨⟨Z922,Z6198,Z922,Z922⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z7309 u88 88),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2977,(R Z4939 u86 86)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5245 u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1168,Z6666,Z1168,Z1168⟩,⟨(R (R Z2238 u108 108) u111 111),Z7703,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z449 65),Z5443,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,Z6905,Z1366,Z1366⟩,(R u113 Z2536 113),Z3641⟩,⟨⟨Z690,Z5966,Z690,Z690⟩,⟨Z1542,Z7177,Z1542,Z1542⟩,(R Z2801 u86 86),(R Z4271 u86 86)⟩,⟨⟨Z970,Z6270,Z970,Z970⟩,⟨Z1935,Z7423,Z1935,Z1935⟩,(R u127 Z3063 127),Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5034 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,(R Z6374 u88 88),Z1026,Z1026⟩,⟨(R u36 Z2036 36),(R Z7505 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3186⟩,⟨⟨(R u65 Z238 65),(R Z5324 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1208 u8 8),Z6757,(R Z1208 u8 8),(R Z1208 u8 8)⟩,Z2348,Z3462⟩,⟨⟨(R u15 Z519 15),(R Z5606 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,Z6969,Z1414,Z1414⟩,(R u113 Z2577 113),Z3813⟩,⟨⟨(R u79 Z748 79),Z6062,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7230,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2859,Z4466⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5091,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,Z6454,Z1077,Z1077⟩,⟨Z2136,(R Z7550 u88 88),Z2136,Z2136⟩,Z3223⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z5366 u86 86),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1316 90),Z6807,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2393,Z3538⟩,⟨⟨(R u44 Z580 44),Z5729,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1481,Z6994,Z1481,Z1481⟩,(R (R u116 (R Z2698 u100 100) 116) u124 124),Z3866⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6142,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1812 u100 100),Z7263,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u49 Z2930 49),(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5200 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1093,Z6542,Z1093,Z1093⟩,⟨Z2170,Z7653,Z2170,Z2170⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z5400 u86 86),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u90 Z1332 90),Z6849,(R u90 Z1332 90),(R u90 Z1332 90)⟩,(R u49 Z2518 49),Z3602⟩,⟨⟨(R u79 Z648 79),(R Z5806 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1515,(R Z7093 u88 88),Z1515,Z1515⟩,Z2767,(R Z4126 u86 86)⟩,⟨⟨Z935,Z6218,Z935,Z935⟩,⟨(R Z1918 u102 102),Z7336,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R Z2991 u26 26),(R Z4944 u86 86)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5260,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1177 u88 88),Z6716,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2246 44),Z7710,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3325⟩,⟨⟨Z459,Z5457,Z459,Z459⟩,⟨Z1381,Z6910,Z1381,Z1381⟩,(R u113 Z2540 113),Z3686⟩,⟨⟨Z697,Z5982,Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7190,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z2805 u86 86) u102 102),(R Z4290 u86 86)⟩,⟨⟨Z976,(R Z6294 u88 88),Z976,Z976⟩,⟨Z1941,Z7434,Z1941,Z1941⟩,(R Z3093 u52 52),Z4984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5054 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,(R Z6398 u88 88),Z1037,Z1037⟩,⟨(R u72 Z2066 72),(R Z7515 u88 88),(R u72 Z2066 72),(R u72 Z2066 72)⟩,Z3196⟩,⟨⟨Z256,(R Z5341 u86 86),Z256,Z256⟩,⟨(R Z1256 u26 26),Z6770,(R Z1256 u26 26),(R Z1256 u26 26)⟩,Z2365,Z3489⟩,⟨⟨(R u79 Z544 79),(R Z5650 u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1428,Z6974,Z1428,Z1428⟩,(R u116 (R u113 Z2622 113) 116),Z3826⟩,⟨⟨(R u79 Z754 79),Z6094,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7238,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2884 u52 52),Z4494⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5136 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1081,Z6470,Z1081,Z1081⟩,⟨Z2144,Z7578,Z2144,Z2144⟩,Z3227⟩,⟨⟨(R u79 Z340 79),(R (R Z5371 u86 86) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1320 90),Z6822,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u112 Z2494 112),Z3547⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5737,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1495,Z7014,Z1495,Z1495⟩,(R u49 Z2707 49),Z3875⟩,⟨⟨(R Z886 u26 26),Z6166,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z7276,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u113 Z2946 113),Z4920⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5206 u86 86) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1100,Z6566,Z1100,Z1100⟩,⟨Z2182,Z7671,Z2182,Z2182⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z423 1),(R Z5409 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1336 90),Z6883,(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u113 Z2527 113),Z3616⟩,⟨⟨(R u79 Z659 79),(R Z5872 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1522 u26 26),Z7129,(R Z1522 u26 26),(R Z1522 u26 26)⟩,Z2775,Z4186⟩,⟨⟨Z949,(R Z6238 u88 88),Z949,Z949⟩,⟨Z1925,Z7360,Z1925,Z1925⟩,(R Z3012 u124 124),(R Z4949 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5267,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1184,Z6723,Z1184,Z1184⟩,⟨(R u44 (R u36 Z2256 36) 44),Z7734,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3378⟩,⟨⟨(R Z483 u26 26),(R Z5478 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1392,Z6935,Z1392,Z1392⟩,(R u49 Z2548 49),Z3706⟩,⟨⟨Z706,Z5998,Z706,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7195,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z2824 63),(R (R Z4308 u86 86) u124 124)⟩,⟨⟨Z987,Z6310,Z987,Z987⟩,⟨Z1977,Z7444,Z1977,Z1977⟩,(R u63 Z3140 63),(R Z5000 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19302 ok19302)
