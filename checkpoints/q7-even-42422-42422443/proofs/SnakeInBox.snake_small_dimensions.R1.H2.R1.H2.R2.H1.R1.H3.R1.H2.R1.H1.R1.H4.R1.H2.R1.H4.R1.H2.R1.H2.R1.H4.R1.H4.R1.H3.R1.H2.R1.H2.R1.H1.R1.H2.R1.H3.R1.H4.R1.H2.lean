import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s13451 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1099000915765919782) (lf 90117) (lf 90117)) (lf 136351858475176) (lf 16577896691) (lf 136347495333912)) (node (node (lf 5570453523) (lf 1044946177043005514) (lf 5570453523) (lf 5570453523)) (lf 5436399625) (lf 1958111) (lf 954848889352650780)) (node (node (lf 1826967) (lf 114354578489356) (lf 1826967) (lf 1826967)) (lf 51132995625029) (lf 3514795) (lf 1116992771199516724)) (node (node (lf 62125695688745) (lf 990906273405468720) (lf 62125695688745) (lf 62125695688745)) (lf 51133398294557) (lf 954842291477315600) (lf 122605478772744))) (node (node (node (lf 1220741) (lf 105015708942384) (lf 1220741) (lf 1220741)) (lf 68723839311925) (lf 136905641320661) (lf 105561438289944)) (node (node (lf 85771907383428) (lf 81367887151112) (lf 85771907383428) (lf 85771907383428)) (lf 14698537163) (lf 3350935) (lf 9150368779262130241576)) (node (node (lf 12953329809) (lf 909808493555843092) (lf 12953329809) (lf 12953329809)) (lf 134705007206611) (lf 3219847) (lf 7516979252)) (node (node (lf 133053122240658) (lf 7748569360841078079544) (lf 133053122240658) (lf 133053122240658)) (lf 106390194929471084095471648) (lf 7896134284241535614992) (lf 122609505796104))) (node (node (node (lf 5033517067) (lf 1099000916571226162) (lf 5033517067) (lf 5033517067)) (lf 141300197695649) (lf 8121131065) (lf 8322285592)) (node (node (lf 10537361547) (lf 882806686598234120) (lf 10537361547) (lf 10537361547)) (lf 114912858267791) (lf 3326251) (lf 1116985074618466344)) (node (node (lf 127005875364007) (lf 9003001981259928535060) (lf 127005875364007) (lf 127005875364007)) (lf 9076798001593970114710) (lf 79171279847440) (lf 954868680561950784)) (node (node (lf 9076653869361651925142) (lf 7674737355146901635140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638257863) (lf 79173159616528) (lf 122609505796108))) (node (node (node (lf 13892706439) (lf 1004413780731969604) (lf 13892706439) (lf 13892706439)) (lf 1630279) (lf 16846119099) (lf 85769423585308)) (node (node (lf 990879889489084564) (lf 936857579513495560) (lf 990879889489084564) (lf 990879889489084564)) (lf 14027440272) (lf 3178821) (lf 9150449847353957941294)) (node (node (lf 15637749927) (lf 1044936275599491120) (lf 15637749927) (lf 15637749927)) (lf 991329) (lf 7822176171160722800656) (lf 981901275321548884)) (node (lf 66524816023605) (lf 7181262891) (lf 92365419511832) (lf 1004418175557320724)))) (node (node (node (node (lf 1138821) (lf 12818284586) (lf 1138821) (lf 1138821)) (lf 94905178124558541550665754) (lf 16577880243) (lf 963870381587218456)) (node (node (lf 14161191059) (lf 1044957723055947856) (lf 14161191059) (lf 14161191059)) (lf 663621) (lf 2105473) (lf 981870487116922908)) (node (node (lf 2214830105) (lf 990906273405468684) (lf 2214830105) (lf 2214830105)) (lf 46734814781461) (lf 3375473) (lf 954868679756480564)) (node (node (lf 35737416572945) (lf 1099005860212703280) (lf 35737416572945) (lf 35737416572945)) (lf 68725987057693) (lf 7084369458605781860368) (lf 12818186248))) (node (node (node (lf 2617319431) (lf 122608700391472) (lf 2617319431) (lf 2617319431)) (lf 532543) (lf 8121147447) (lf 116554675683352)) (node (node (lf 116558702747780) (lf 990873288056143880) (lf 116558702747780) (lf 116558702747780)) (lf 1712331) (lf 3293453) (lf 92366493351976)) (node (node (lf 417827) (lf 7305793440084505690132) (lf 417827) (lf 417827)) (lf 134705007206597) (lf 117660831105048) (lf 9150449851752004452406)) (node (node (lf 33538661834773) (lf 891820483057057852) (lf 33538661834773) (lf 33538661834773)) (lf 106994141370981130044981282) (lf 954842293356625936) (lf 127558314950664))) (node (node (node (lf 1206980094170578948) (lf 1004411580903374904) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1153027620231119008) (lf 136905641238713) (lf 756690505747988508)) (node (node (lf 14698111123) (lf 945857082320945160) (lf 14698111123) (lf 14698111123)) (lf 8781650092566125265038) (lf 3375413) (lf 864786790262145070)) (node (node (lf 1035927981531652230) (lf 7674728331454972461094) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5839167513) (lf 702640710196887568) (lf 963875880890449984)) (node (node (lf 35737953558581) (lf 8117513256112264724548) (lf 35737953558581) (lf 35737953558581)) (lf 16577781959) (lf 981870486713761816) (lf 127558314950668))) (node (node (node (lf 44531361882121) (lf 1044942878508122180) (lf 44531361882121) (lf 44531361882121)) (lf 127008023044231) (lf 1056879) (lf 837755299040804892)) (node (node (lf 221207) (lf 1098992666072973320) (lf 221207) (lf 221207)) (lf 133605092925651) (lf 3293515) (lf 9150539919346505515054)) (node (node (lf 10994520702000933650442) (lf 127550328635440) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1794139) (lf 783705503489703952) (lf 981902372954128470)) (node (lf 35737953443865) (lf 16040911055) (lf 954858784151683096) (lf 105014500868134)))) (node (node (node (node (lf 1204363) (lf 108864469516330) (lf 1204363) (lf 1204363)) (lf 137451705688218) (lf 9224480056519836713138) (lf 864793387331960856)) (node (node (lf 1220629) (lf 1044957723861254236) (lf 1220629) (lf 1220629)) (lf 565257) (lf 8657838145) (lf 1116978477548699676)) (node (node (lf 2214797329) (lf 828743699055116308) (lf 2214797329) (lf 2214797329)) (lf 6241820693) (lf 3539313) (lf 1116998268757737524)) (node (node (lf 32439284441139) (lf 882806686598266936) (lf 32439284441139) (lf 32439284441139)) (lf 14832853149) (lf 7084387473004291375120) (lf 14965768200))) (node (node (node (lf 13355901063) (lf 105015306321970) (lf 13355901063) (lf 13355901063)) (lf 1581247) (lf 16712130743) (lf 117654187327512)) (node (node (lf 14429642887) (lf 1044926379994693640) (lf 14429642887) (lf 14429642887)) (lf 1712325) (lf 3178773) (lf 864783493874843688)) (node (node (lf 30239724216359) (lf 8560172037099036901396) (lf 30239724216359) (lf 30239724216359)) (lf 1098999269653364932) (lf 136352529055840) (lf 100063075106870)) (node (node (lf 64325524332597) (lf 936857579513495612) (lf 64325524332597) (lf 64325524332597)) (lf 16242229442) (lf 9150548910053085855760) (lf 12818137100))) (node (node (node (lf 5301985295) (lf 122608700391484) (lf 5301985295) (lf 5301985295)) (lf 680003) (lf 1153058410315284664) (lf 7084333436405832597532)) (node (node (lf 1286173) (lf 108856349261832) (lf 1286173) (lf 1286173)) (lf 7583965263) (lf 3359035) (lf 7084369475098456277038)) (node (node (lf 57727649128487) (lf 936849882931986474) (lf 57727649128487) (lf 57727649128487)) (lf 712729) (lf 7895909104260166680592) (lf 1116998268757999680)) (node (node (lf 35737953558569) (lf 8560226107782356140102) (lf 35737953558569) (lf 35737953558569)) (lf 1908841) (lf 85770228695064) (lf 122605479002132))) (node (node (node (lf 10738606222) (lf 1004413780866187334) (lf 10738606222) (lf 10738606222)) (lf 1035945575395639430) (lf 2105567) (lf 8043645193033766928412)) (node (node (lf 1564833) (lf 882786895388639244) (lf 1564833) (lf 1564833)) (lf 8929206034056162730178) (lf 3277139) (lf 1116988373153349678)) (node (node (lf 26941189349415) (lf 990899676335603760) (lf 26941189349415) (lf 26941189349415)) (lf 9224371956933029675162) (lf 7895990169053459496976) (lf 119854284406874)) (node (lf 94300641405253634983526424) (lf 62129454063665) (lf 100059182432280) (lf 105014501015590)))) (node (node (node (node (lf 4630585349) (lf 127556167467050) (lf 4630585349) (lf 4630585349)) (lf 33539064504349) (lf 68727329169461) (lf 963875879145439256)) (node (node (lf 46732801187861) (lf 114354578096136) (lf 46732801187861) (lf 46732801187861)) (lf 7047094281) (lf 3285391) (lf 7084333443002902364200)) (node (node (lf 6509830161) (lf 7674647256766074994708) (lf 6509830161) (lf 6509830161)) (lf 64327672045637) (lf 3342709) (lf 116555749425204)) (node (node (lf 133602945163411) (lf 7674728341350577111096) (lf 133602945163411) (lf 133602945163411)) (lf 778319) (lf 864770299735310352) (lf 122608834625544))) (node (node (node (lf 2751668233) (lf 1004411580500721714) (lf 2751668233) (lf 2751668233)) (lf 1581121) (lf 16577781943) (lf 1117012562409111576)) (node (node (lf 3825410069) (lf 108856349163528) (lf 3825410069) (lf 3825410069)) (lf 1695823) (lf 3424553) (lf 954855486422417448)) (node (node (lf 96218610196615) (lf 9002947938064399990804) (lf 96218610196615) (lf 96218610196615)) (lf 118211661586583) (lf 79168327057424) (lf 864793391358541882)) (node (node (lf 31339772796967) (lf 1044949469739221052) (lf 31339772796967) (lf 31339772796967)) (lf 7047274567) (lf 79172354179088) (lf 14965768204))) (node (node (node (lf 13892722831) (lf 127556167467068) (lf 13892722831) (lf 13892722831)) (lf 1613893) (lf 8389615707) (lf 864776894657495068)) (node (node (lf 51131384569869) (lf 134148203708424) (lf 51131384569869) (lf 51131384569869)) (lf 6510223377) (lf 3473729) (lf 7822284274044454305838)) (node (node (lf 57727649128457) (lf 936846584397054000) (lf 57727649128457) (lf 57727649128457)) (lf 6510256153) (lf 702640715028725776) (lf 113257214640206)) (node (node (lf 66524279136297) (lf 9003002014245277368400) (lf 66524279136297) (lf 66524279136297)) (lf 16644907238) (lf 864783491727163416) (lf 882810540257738772))) (node (node (node (lf 114359947894926) (lf 1044943978019749958) (lf 114359947894926) (lf 114359947894926)) (lf 7047012421) (lf 2056415) (lf 927827292662120476)) (node (node (lf 1564827) (lf 4026925068) (lf 1564827) (lf 1564827)) (lf 1744981) (lf 3375457) (lf 864791188308672564)) (node (node (lf 130854635823246) (lf 1044943972181000240) (lf 130854635823246) (lf 130854635823246)) (lf 53332555817045) (lf 783705508321542160) (lf 136347495825504)) (node (lf 136901614297257) (lf 111225898279995991730552880) (lf 117653515960344) (lf 909832139229970470))))) (node (node (node (node (node (lf 90119) (lf 12818186282) (lf 90119) (lf 90119)) (lf 136352328261800) (lf 16846332147) (lf 8321925144)) (node (node (lf 10134659219) (lf 1044957722653294666) (lf 10134659219) (lf 10134659219)) (lf 860231) (lf 1958079) (lf 954848890426392604)) (node (node (lf 1564815) (lf 127550328635404) (lf 1564815) (lf 1564815)) (lf 64327672045651) (lf 3162467) (lf 864793387331960884)) (node (node (lf 35737416622097) (lf 1044949469739221040) (lf 35737416622097) (lf 35737416622097)) (lf 68725718605853) (lf 79171280076816) (lf 105014500835336))) (node (node (node (lf 13221666949) (lf 12818284592) (lf 13221666949) (lf 13221666949)) (lf 68723839311901) (lf 16645005554) (lf 954876376337989656)) (node (node (lf 116558702747794) (lf 882786895388639240) (lf 116558702747794) (lf 116558702747794)) (lf 13893197963) (lf 3293449) (lf 819747494782468136)) (node (node (lf 105563922071696) (lf 936830091722719252) (lf 105563922071696) (lf 105563922071696)) (lf 134704470319301) (lf 3391869) (lf 136347495694388)) (node (node (lf 133053390676114) (lf 8117504242315940200504) (lf 133053390676114) (lf 133053390676114)) (lf 942181) (lf 927820694518611984) (lf 122609640030216))) (node (node (node (lf 111061010333835) (lf 105015708975160) (lf 111061010333835) (lf 111061010333835)) (lf 106115624272032) (lf 8121032761) (lf 136347495825432)) (node (node (lf 12550643867) (lf 891813885987192840) (lf 12550643867) (lf 12550643867)) (lf 8781650092566125297862) (lf 3359023) (lf 92367299018792)) (node (node (lf 1035927981531660455) (lf 828753594659766310) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 6510272597) (lf 79172353589264) (lf 954868681635692608)) (node (node (lf 9076653869361651826838) (lf 8560181070686570725444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638257831) (lf 864776894657298456) (lf 122609640030220))) (node (node (node (lf 13892968591) (lf 1004417079266902084) (lf 13892968591) (lf 13892968591)) (lf 127008023109831) (lf 68727329235005) (lf 85770228891676)) (node (node (lf 120957017759898) (lf 1044943972181000200) (lf 120957017759898) (lf 120957017759898)) (lf 50033618231379) (lf 3342661) (lf 864786794288775214)) (node (node (lf 128105521160359) (lf 107756703416368) (lf 128105521160359) (lf 128105521160359)) (lf 794649) (lf 756683908678221840) (lf 116555749523540)) (node (lf 31339638497305) (lf 7584211023) (lf 92366493253656) (lf 1004423673115541524)))) (node (node (node (node (lf 1204357) (lf 14965768234) (lf 1204357) (lf 1204357)) (lf 104466155454618) (lf 16846315731) (lf 100062001020952)) (node (node (lf 12013756563) (lf 1004423677276291154) (lf 12013756563) (lf 12013756563)) (lf 7047094341) (lf 8658067553) (lf 981870488190664732)) (node (node (lf 2214830097) (lf 1098992666072973324) (lf 2214830097) (lf 2214830097)) (lf 64327135158293) (lf 3457393) (lf 963875879145439284)) (node (node (lf 62126769446953) (lf 936846584397135922) (lf 62126769446953) (lf 62126769446953)) (lf 68725718556701) (lf 819734303461523472) (lf 122607492284424))) (node (node (node (lf 4764803079) (lf 114362027737136) (lf 4764803079) (lf 4764803079)) (lf 516155) (lf 16712130803) (lf 116555749425176)) (node (node (lf 12282159251) (lf 1044916484389896200) (lf 12282159251) (lf 12282159251)) (lf 1663173) (lf 3326221) (lf 7084369471799921393704)) (node (node (lf 1384581) (lf 7674728321559367811092) (lf 1384581) (lf 1384581)) (lf 121510330671253) (lf 13087014936) (lf 7896161326730020814902)) (node (node (lf 64325524299827) (lf 936856480001851452) (lf 64325524299827) (lf 64325524299827)) (lf 1990887) (lf 954842294161932304) (lf 134155384815624))) (node (node (node (lf 1206980094371930116) (lf 1004417078461595704) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 565315) (lf 141303956185273) (lf 756690506821730332)) (node (node (lf 12550627467) (lf 990893079265738760) (lf 12550627467) (lf 12550627467)) (lf 8781650092016033906830) (lf 3359031) (lf 95663954493486)) (node (node (lf 1384489) (lf 8560172046994641551398) (lf 1384489) (lf 1384489)) (lf 794711) (lf 6862891436130552741904) (lf 981890278326222912)) (node (node (lf 31339772813353) (lf 9002956971651933814852) (lf 31339772813353) (lf 31339772813353)) (lf 16577781927) (lf 85768349646872) (lf 134155384815628))) (node (node (node (lf 44533509398541) (lf 1044957722250641476) (lf 44533509398541) (lf 44533509398541)) (lf 1035945575865442498) (lf 2105595) (lf 837755300114546716)) (node (node (lf 1319067) (lf 81367081844748) (lf 1319067) (lf 1319067)) (lf 118211795902611) (lf 3342667) (lf 963865984212058158)) (node (node (lf 10994736874783047434250) (lf 134148203708464) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 51133398278219) (lf 6715398548333900709904) (lf 9150566962934502342742)) (node (lf 66524816023593) (lf 16040911023) (lf 95663954444312) (lf 105014500917286)))) (node (node (node (node (lf 873778601320824964) (lf 111063492804650) (lf 873778601320824964) (lf 873778601320824964)) (lf 35738222026805) (lf 2007157) (lf 954865381221548056)) (node (node (lf 29139004497941) (lf 81365202731016) (lf 29139004497941) (lf 29139004497941)) (lf 7046995977) (lf 17249018049) (lf 85770229252124)) (node (node (lf 4362346521) (lf 81367887380500) (lf 4362346521) (lf 4362346521)) (lf 7852433477) (lf 3228021) (lf 105561438289972)) (node (node (lf 92487031301390908245950482) (lf 936849882932019256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 14832803997) (lf 837748703850086416) (lf 107764957872136))) (node (node (node (lf 13356032135) (lf 122607492366386) (lf 13356032135) (lf 13356032135)) (lf 1564859) (lf 16577880279) (lf 1117010363385823256)) (node (node (lf 14429905047) (lf 101158828245000) (lf 14429905047) (lf 14429905047)) (lf 1810641) (lf 3391773) (lf 864783494948585512)) (node (node (lf 88859811084653856798556166) (lf 9002893894868871446548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 990909030104334484) (lf 702640708586242064) (lf 1116992771199991862)) (node (node (lf 64325255864341) (lf 1044943972181000252) (lf 64325255864341) (lf 64325255864341)) (lf 7852597349) (lf 981863890047156240) (lf 14965620748))) (node (node (node (lf 9731956875) (lf 122608834625596) (lf 9731956875) (lf 9731956875)) (lf 1614019) (lf 1121531563521933496) (lf 783712104586002460)) (node (node (lf 33537050976269) (lf 114354578489352) (lf 33537050976269) (lf 33537050976269)) (lf 5436465169) (lf 3326269) (lf 819750797209681966)) (node (node (lf 57727112241161) (lf 936856480001851434) (lf 57727112241161) (lf 57727112241161)) (lf 8120885273) (lf 8043483056850111528976) (lf 105561438552128)) (node (node (lf 35737953558553) (lf 9002947967751213940810) (lf 35737953558553) (lf 35737953558553)) (lf 66528037642281) (lf 783718697226534936) (lf 1004400583371014164))) (node (node (node (lf 114359947894926) (lf 936857586962661446) (lf 114359947894926) (lf 114359947894926)) (lf 8486466157489704943750) (lf 2105535) (lf 864776896805077020)) (node (node (lf 1826977) (lf 936830091722391564) (lf 1826977) (lf 1826977)) (lf 8043744303020015894674) (lf 3178845) (lf 1116988373153480750)) (node (node (lf 91277957943850287122137102) (lf 1044942872669356080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9224371956933029609626) (lf 783705506442493968) (lf 1117012562409160794)) (node (lf 94300641436780481642561560) (lf 13577380161132323209296) (lf 102258474123288) (lf 122606687060006)))) (node (node (node (node (lf 1409392645) (lf 134155384815658) (lf 1409392645) (lf 1409392645)) (lf 68723570860085) (lf 112434676557187077582389332) (lf 105559559241752)) (node (node (lf 83418980840614172431630340) (lf 120952453169160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 860169) (lf 3293443) (lf 7822203205952626606120)) (node (node (lf 6510092321) (lf 7231952420594004721684) (lf 6510092321) (lf 6510092321)) (lf 51132995510293) (lf 3252619) (lf 116556554731572)) (node (node (lf 133603213598867) (lf 8560172056890246201400) (lf 133603213598867) (lf 133603213598867)) (lf 1827035) (lf 864770300809052176) (lf 111063492804616))) (node (node (node (lf 79790579942186610048679940) (lf 1004413779524010034) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35738222010417) (lf 16577650871) (lf 119855089664024)) (node (node (lf 3825410057) (lf 114354578391048) (lf 3825410057) (lf 3825410057)) (lf 44535523139655) (lf 3162411) (lf 954855487496159272)) (node (node (lf 100616656707719) (lf 8117513229723985657876) (lf 100616656707719) (lf 100616656707719)) (lf 1108007568553951430) (lf 819734300642705424) (lf 954865383906115642)) (node (node (lf 93696104730989123407855638) (lf 1098992666072973372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274535) (lf 1116971880478933008) (lf 107764957872140))) (node (node (node (lf 11745222795) (lf 134155384815676) (lf 11745222795) (lf 11745222795)) (lf 11953940565910645915652) (lf 8389615675) (lf 954848888547082268)) (node (node (lf 85837127663781805736280084) (lf 891820483057057800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7583965201) (lf 3506497) (lf 7896071250339426730030)) (node (node (lf 89464347826477860678582280) (lf 101159096746032) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 991317) (lf 6420223621556246741008) (lf 113258020077646)) (node (node (lf 66524279136281) (lf 9003056057440805912656) (lf 66524279136281) (lf 66524279136281)) (lf 15638249640) (lf 927833887449874456) (lf 1004410478975811604))) (node (node (node (lf 13959954577) (lf 1099000917913403462) (lf 13959954577) (lf 13959954577)) (lf 4765294601) (lf 2023663) (lf 927827293467426844)) (node (node (lf 1826971) (lf 120952453464076) (lf 1826971) (lf 1826971)) (lf 6241820755) (lf 3408225) (lf 963870381587218484)) (node (node (lf 1071961176664227982) (lf 936859778536783920) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725987057755) (lf 819734300642934800) (lf 8322416736)) (node (lf 136902151184553) (lf 13577380161131920359472) (lf 119852807651352) (lf 990896932522786854))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105015306240042) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1531963) (lf 16443662547) (lf 864791188308672536)) (node (node (lf 10403094675) (lf 1004423677142073424) (lf 10403094675) (lf 10403094675)) (lf 581641) (lf 1827007) (lf 954848891231698972)) (node (node (lf 1826959) (lf 936856480001851404) (lf 1826959) (lf 1826959)) (lf 51132995624981) (lf 3309923) (lf 954865381221548084)) (node (node (lf 62126769446959) (lf 1098992666072973360) (lf 62126769446959) (lf 62126769446959)) (lf 68725987057749) (lf 79172353818640) (lf 122606686879752))) (node (node (node (lf 1613957) (lf 14965768240) (lf 1613957) (lf 1613957)) (lf 68723570810909) (lf 16443654356) (lf 963886874261880856)) (node (node (lf 116558232961156) (lf 891794094777597960) (lf 116558232961156) (lf 116558232961156)) (lf 14027415749) (lf 3178765) (lf 864783491727261736)) (node (node (lf 319523) (lf 990873288056471572) (lf 319523) (lf 319523)) (lf 117112149942421) (lf 3416479) (lf 8322285620)) (node (node (lf 33538930286643) (lf 8560226100085774745656) (lf 33538930286643) (lf 33538930286643)) (lf 942183) (lf 927820695592353808) (lf 122610311200776))) (node (node (node (lf 1206973497100812292) (lf 122607895019576) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 140750441922744) (lf 136905775554793) (lf 6420223628153316507676)) (node (node (lf 14698127515) (lf 909828284765110280) (lf 14698127515) (lf 14698127515)) (lf 8191291231262545068174) (lf 3506479) (lf 1116985074618597416)) (node (node (lf 1035923583082487942) (lf 936839987327270950) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 712789) (lf 1116971880478343184) (lf 954868682440998976)) (node (node (lf 9076653868811560468630) (lf 8560226106682844512324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911047) (lf 954848888546885656) (lf 122610311200780))) (node (node (node (lf 1187857) (lf 1004418178778546244) (lf 1187857) (lf 1187857)) (lf 118211393151111) (lf 114852675792889672658288700) (lf 7084387479601361141788)) (node (node (lf 120956816408724) (lf 990906273405468680) (lf 120956816408724) (lf 120956816408724)) (lf 102158438002440724053245970) (lf 3162443) (lf 954858784957300782)) (node (node (lf 15637881001) (lf 114354578489392) (lf 15637881001) (lf 15637881001)) (lf 8120967193) (lf 756683909751963664) (lf 1117009263874277460)) (node (lf 66524279119913) (lf 7584210991) (lf 1116985074618007576) (lf 1044957719029415956)))) (node (node (node (node (lf 1138823) (lf 107764957872170) (lf 1138823) (lf 1138823)) (lf 137451705688242) (lf 16846315699) (lf 100063074762776)) (node (node (lf 14161436819) (lf 1044957723190165586) (lf 14161436819) (lf 14161436819)) (lf 5436383241) (lf 8657969249) (lf 981870488995971100)) (node (node (lf 4362346525) (lf 1044956066809085964) (lf 4362346525) (lf 4362346525)) (lf 6241820741) (lf 3482023) (lf 105559559241780)) (node (node (lf 62125695639569) (lf 7674728338052042227762) (lf 62125695639569) (lf 62125695639569)) (lf 12839492372788973043740) (lf 819734304535265296) (lf 122607894986760))) (node (node (node (lf 11208351879) (lf 122609505796144) (lf 11208351879) (lf 11208351879)) (lf 516151) (lf 16712130791) (lf 1117009263874179096)) (node (node (lf 14429642899) (lf 828753594659684360) (lf 14429642899) (lf 14429642899)) (lf 1810635) (lf 3375377) (lf 9150404808059149271080)) (node (node (lf 1376388) (lf 7748515297854340235284) (lf 1376388) (lf 1376388)) (lf 134705007206549) (lf 136352529055768) (lf 954863183003811894)) (node (node (lf 64324987412501) (lf 990899676335603772) (lf 64324987412501) (lf 64324987412501)) (lf 1892547) (lf 963849491537641488) (lf 122605478772748))) (node (node (node (lf 3154255887) (lf 1099000916973879352) (lf 3154255887) (lf 3154255887)) (lf 581699) (lf 1153058410315284712) (lf 783712100559470620)) (node (node (lf 14698373275) (lf 1044936275599491080) (lf 14698373275) (lf 14698373275)) (lf 1712209) (lf 3178809) (lf 95665028235310)) (node (node (lf 31339370061863) (lf 101158828245034) (lf 31339370061863) (lf 31339370061863)) (lf 6510272537) (lf 7084252365015470014480) (lf 981890279399964736)) (node (node (lf 31339772813337) (lf 9003002007648207601732) (lf 31339772813337) (lf 31339772813337)) (lf 15503777959) (lf 85769423388696) (lf 860278798225293332))) (node (node (node (lf 44533509398537) (lf 1098986074036666436) (lf 44533509398537) (lf 44533509398537)) (lf 963883583311200390) (lf 2105591) (lf 837755300919853084)) (node (node (lf 1319063) (lf 828743699054886924) (lf 1319063) (lf 1319063)) (lf 133605361361107) (lf 3490127) (lf 963865985285799982)) (node (node (lf 10994736881380117200906) (lf 891820483057057840) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 9224371956933029675210) (lf 6862972500923845558288) (lf 1117010363385905238)) (node (lf 66524816023577) (lf 16040714415) (lf 95665028186136) (lf 860285396503117862)))) (node (node (node (node (lf 872488965) (lf 114362027737130) (lf 872488965) (lf 872488965)) (lf 35738222026781) (lf 68727597867093) (lf 102262903357464)) (node (node (lf 46731190542357) (lf 101158827950088) (lf 46731190542357) (lf 46731190542357)) (lf 860241) (lf 17249009856) (lf 85770229383196)) (node (node (lf 6509830169) (lf 936830091722620948) (lf 6509830169) (lf 6509830169)) (lf 5704818709) (lf 3277173) (lf 963886874261880884)) (node (node (lf 102816619585683) (lf 990893079265771576) (lf 102816619585683) (lf 102816619585683)) (lf 121510666338460) (lf 7822284257551779889168) (lf 122608700391432))) (node (node (node (lf 22541666230281) (lf 882810542271004722) (lf 22541666230281) (lf 22541666230281)) (lf 1564855) (lf 16577880247) (lf 117656066375704)) (node (node (lf 31337759285257) (lf 4026925064) (lf 31337759285257) (lf 31337759285257)) (lf 1810629) (lf 3162407) (lf 9150449844055423057960)) (node (node (lf 88859811120682653817520134) (lf 8560181044298291658772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1098999269653250196) (lf 756683904919994384) (lf 7822284280641524072506)) (node (node (lf 64325524299797) (lf 945870276460675132) (lf 64325524299797) (lf 64325524299797)) (lf 7047258181) (lf 981863891120898064) (lf 14965669900))) (node (node (node (lf 9731956871) (lf 122609103093820) (lf 9731956871) (lf 9731956871)) (lf 1630403) (lf 1153058410315186360) (lf 783712105391308828)) (node (node (lf 51129237020685) (lf 120952453562376) (lf 51129237020685) (lf 51129237020685)) (lf 62128917192783) (lf 3350935) (lf 7084387489496965791790)) (node (node (lf 31339370061833) (lf 1098992666072973354) (lf 31339370061833) (lf 31339370061833)) (lf 794709) (lf 702640713149677584) (lf 1116998268758130752)) (node (node (lf 66524816023607) (lf 9002956978249003581520) (lf 66524816023607) (lf 66524816023607)) (lf 7584161833) (lf 92362466721816) (lf 1004403881905946644))) (node (node (node (lf 13959831694) (lf 1004417079401119814) (lf 13959831694) (lf 13959831694)) (lf 5436399685) (lf 2056439) (lf 864776897878818844)) (node (node (lf 1269911) (lf 1044916484389896204) (lf 1269911) (lf 1269911)) (lf 8929206032956583854226) (lf 3244381) (lf 95665834033198)) (node (node (lf 104465350049934) (lf 1098986069003108400) (lf 104465350049934) (lf 104465350049934)) (lf 9224371956382669815962) (lf 783705507516235792) (lf 119855089713242)) (node (lf 106115288719529) (lf 13577312605488242360368) (lf 105557411659800) (lf 1004410480183771174)))) (node (node (node (node (lf 4630618117) (lf 105015306240048) (lf 4630618117) (lf 4630618117)) (lf 68723570860061) (lf 112434676557187077582258228) (lf 105560632983576)) (node (node (lf 117108525670547) (lf 81367081844744) (lf 117108525670547) (lf 117108525670547)) (lf 12175328513094792527882) (lf 3318163) (lf 783718700582027304)) (node (node (lf 10805813393) (lf 7674674278363839266836) (lf 10805813393) (lf 10805813393)) (lf 64327672045589) (lf 3449251) (lf 119853210615860)) (node (node (lf 102266796662930) (lf 8560181064089500958776) (lf 102266796662930) (lf 102266796662930)) (lf 1827031) (lf 9150449830861283524624) (lf 122609103093768))) (node (node (node (lf 2885787659) (lf 1004418177570586674) (lf 2885787659) (lf 2885787659)) (lf 96718788228421268288176160) (lf 2039929) (lf 7516979224)) (node (node (lf 3959660571) (lf 127550328537096) (lf 3959660571) (lf 3959660571)) (lf 100949364644900102929432590) (lf 3195179) (lf 963862685677174824)) (node (node (lf 127005875314855) (lf 9002956945263654748180) (lf 127005875314855) (lf 127005875314855)) (lf 1108007568553951382) (lf 864770297587499024) (lf 102262903668794)) (node (node (lf 101717107957927) (lf 1044956066809086012) (lf 101717107957927) (lf 101717107957927)) (lf 16040927463) (lf 79173159485456) (lf 122608700391436))) (node (node (node (lf 13892706443) (lf 891820491177246788) (lf 13892706443) (lf 13892706443)) (lf 14295801989) (lf 16846315739) (lf 981870486713958428)) (node (node (lf 87971467575444) (lf 936856480001851400) (lf 87971467575444) (lf 87971467575444)) (lf 62128917192721) (lf 3522881) (lf 864786792409727022)) (node (node (lf 10920940896786848227336) (lf 909828284765110320) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 696345) (lf 756683905725431824) (lf 963886874932985940)) (node (node (lf 35737953542185) (lf 9003002015344788996178) (lf 35737953542185) (lf 35737953542185)) (lf 136355080093864) (lf 954855485616750616) (lf 1004411578487455764))) (node (node (node (lf 3422724115) (lf 1004418179181199434) (lf 3422724115) (lf 3422724115)) (lf 663623) (lf 2023647) (lf 7896161312436369653788)) (node (node (lf 1237135) (lf 936849882931986444) (lf 1237135) (lf 1237135)) (lf 5704933445) (lf 3473761) (lf 100062001020980)) (node (node (lf 35737416622121) (lf 990902974870536240) (lf 35737416622121) (lf 35737416622121)) (lf 53332555816989) (lf 837748699420852240) (lf 12817891336)) (node (lf 105565532897448) (lf 7852679251) (lf 6442876952) (lf 1044957720237375526))))) (node (node (node (node (node (lf 1106053) (lf 105015708942378) (lf 1106053) (lf 1106053)) (lf 33539064487979) (lf 16443662515) (lf 954863182198259736)) (node (node (lf 12013707411) (lf 1044949475577888848) (lf 12013707411) (lf 12013707411)) (lf 7047012361) (lf 9445859000902036996286) (lf 963856088607408156)) (node (node (lf 8191210140627507527822) (lf 990899676335603724) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 64327135158341) (lf 3285391) (lf 102262903357492)) (node (node (lf 62125695688721) (lf 1098999263142838320) (lf 62125695688721) (lf 62125695688721)) (lf 53332555767837) (lf 79173159125008) (lf 12818137096))) (node (node (node (lf 1105927) (lf 107764957872176) (lf 1105927) (lf 1105927)) (lf 11658900736126696718364) (lf 16645005524) (lf 981901273039798296)) (node (node (lf 954848892909928580) (lf 936830091722391560) (lf 954848892909928580) (lf 954848892909928580)) (lf 14832771275) (lf 3260685) (lf 92365419610152)) (node (node (lf 352291) (lf 1044916484390223892) (lf 352291) (lf 352291)) (lf 134704470319253) (lf 3383707) (lf 864791191529979958)) (node (node (lf 31339638579221) (lf 9002947957855609290808) (lf 31339638579221) (lf 31339638579221)) (lf 942187) (lf 954842292282884112) (lf 127556167467016))) (node (node (node (lf 1206980094371930122) (lf 882810542673657912) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 140750441922720) (lf 141303956283625) (lf 7084306414808068325404)) (node (node (lf 12550627475) (lf 936849882931986440) (lf 12550627475) (lf 12550627475)) (lf 8781650092566125297806) (lf 3162419) (lf 837765192095268910)) (node (node (lf 1035927981128999046) (lf 8560118003799113007142) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 8120885333) (lf 6420169578360718196752) (lf 963875879816708160)) (node (node (lf 1515577) (lf 9002947964452679057476) (lf 1515577) (lf 1515577)) (lf 16040911015) (lf 963856087935844376) (lf 127556167467020))) (node (node (node (lf 26939175837705) (lf 1004423676336767044) (lf 26939175837705) (lf 26939175837705)) (lf 127007486173319) (lf 14020102025499227422780) (lf 8043618171436002656284)) (node (node (lf 120957017759892) (lf 1044949469739221000) (lf 120957017759892) (lf 120957017759892)) (lf 102158438020455122562727954) (lf 3260747) (lf 954858786031042606)) (node (node (lf 127555698237606) (lf 120952453562416) (lf 127555698237606) (lf 127555698237606)) (lf 991257) (lf 9150341744470226436112) (lf 116556554829908)) (node (lf 66524279119897) (lf 7449731119) (lf 864786790262095896) (lf 1099000914557960212)))) (node (node (node (node (lf 1204359) (lf 122608700391466) (lf 1204359) (lf 1204359)) (lf 1126004372998078618) (lf 16309182643) (lf 1116992771199516696)) (node (node (lf 7748434236364146507923) (lf 1099000918718709842) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 860229) (lf 8657969217) (lf 85769423945756)) (node (node (lf 6509830173) (lf 81367887331348) (lf 6509830173) (lf 6509830173)) (lf 7852499029) (lf 3506545) (lf 105560632983604)) (node (node (lf 62126769446929) (lf 9002947954557074407474) (lf 62126769446929) (lf 62126769446929)) (lf 14832853205) (lf 9150404794865009737744) (lf 12818284552))) (node (node (node (lf 13355835527) (lf 127556167467056) (lf 13355835527) (lf 13355835527)) (lf 516143) (lf 16712130775) (lf 116556554731544)) (node (node (lf 12282159239) (lf 882796790993436680) (lf 12282159239) (lf 12282159239)) (lf 14832771269) (lf 3490065) (lf 7822284270745919422504)) (node (node (lf 1368103) (lf 8117450179329202356244) (lf 1368103) (lf 1368103)) (lf 134704470204565) (lf 117660831187030) (lf 963870382258569270)) (node (node (lf 33538930286613) (lf 1044942872669356092) (lf 33538930286613) (lf 33538930286613)) (lf 1990851) (lf 963849492611383312) (lf 105014500835340))) (node (node (node (lf 5301739535) (lf 107764957872188) (lf 5301739535) (lf 5301739535)) (lf 614467) (lf 9445854497302812360888) (lf 6862972507520915324956)) (node (node (lf 8043618171440365453450) (lf 107756703416328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 6510223439) (lf 3326265) (lf 6863008546213539004462)) (node (node (lf 26940786663433) (lf 120952453464106) (lf 26940786663433) (lf 26940786663433)) (lf 991319) (lf 7822122127965194256400) (lf 105560633245760)) (node (node (lf 66524279136309) (lf 8117504250012521594950) (lf 66524279136309) (lf 66524279136309)) (lf 9076870068535266164902) (lf 1116978477548142616) (lf 105013292957716))) (node (node (node (lf 82209907429036952849072136) (lf 1099000917779185732) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1035941177349128326) (lf 2105583) (lf 7822284264148849655836)) (node (node (lf 1319055) (lf 81367887151116) (lf 1319055) (lf 1319055)) (lf 120410819158163) (lf 3162451) (lf 95665028595758)) (node (node (lf 1433647) (lf 936856480001851440) (lf 1433647) (lf 1433647)) (lf 8191345281055680184474) (lf 7084333429808762830864) (lf 117656066457686)) (node (lf 66524279021593) (lf 131407076245678) (lf 1116988373152940056) (lf 1004403883113906214)))) (node (node (node (node (lf 1409359877) (lf 122610311200810) (lf 1409359877) (lf 1409359877)) (lf 68723839311931) (lf 68727597867061) (lf 954868679756480536)) (node (node (lf 46732801155093) (lf 4026630152) (lf 46732801155093) (lf 46732801155093)) (lf 663561) (lf 3162371) (lf 783718697629237288)) (node (node (lf 4362346513) (lf 990873288056373268) (lf 4362346513) (lf 4362346513)) (lf 7852433429) (lf 3309941) (lf 116554675683380)) (node (node (lf 133603213631667) (lf 7305793459875714990136) (lf 133603213631667) (lf 133603213631667)) (lf 794719) (lf 7896071233846752313360) (lf 108864469516296))) (node (node (node (lf 1677860873) (lf 1004410480989077554) (lf 1677860873) (lf 1677860873)) (lf 1564847) (lf 16577781975) (lf 119853210615832)) (node (node (lf 1677893641) (lf 107756703318024) (lf 1677893641) (lf 1677893641)) (lf 120960239354052) (lf 3211559) (lf 7896161319033439420456)) (node (node (lf 100617059377319) (lf 8117504222524730900500) (lf 100617059377319) (lf 100617059377319)) (lf 5839151175) (lf 783705503086870544) (lf 864793390553235514)) (node (node (lf 11363716799950966136882) (lf 990906273405468732) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1892455) (lf 981863891926204432) (lf 122607492284428))) (node (node (node (lf 11745239183) (lf 122609640030268) (lf 11745239183) (lf 11745239183)) (lf 1728707) (lf 1153058410180968632) (lf 837755296490618908)) (node (node (lf 51131384569877) (lf 127550328635400) (lf 51131384569877) (lf 51131384569877)) (lf 7584096337) (lf 3440961) (lf 837765195719196718)) (node (node (lf 57728186064937) (lf 828760191729549360) (lf 57728186064937) (lf 57728186064937)) (lf 8120967253) (lf 702640714223419408) (lf 105561438683200)) (node (node (lf 31339772715033) (lf 8560280156475442823248) (lf 31339772715033) (lf 31339772715033)) (lf 136904835915945) (lf 819747494782369816) (lf 122605479100436))) (node (node (node (lf 114359947894926) (lf 1004423676470984774) (lf 114359947894926) (lf 114359947894926)) (lf 581701) (lf 2056431) (lf 864776898684125212)) (node (node (lf 1269903) (lf 101158828245004) (lf 1269903) (lf 1269903)) (lf 8929206034056095482002) (lf 3318163) (lf 837769590141796404)) (node (node (lf 130854635823270) (lf 936857579513495600) (lf 130854635823270) (lf 130854635823270)) (lf 1810525) (lf 9150368766067990708240) (lf 119855089844314)) (node (lf 136902151184567) (lf 13577380161132323012656) (lf 116553870114840) (lf 1004411579695415334)))) (node (node (node (node (lf 4630683653) (lf 122607492284464) (lf 4630683653) (lf 4630683653)) (lf 35738221977629) (lf 112434676557187076642734132) (lf 1116998268757737496)) (node (node (lf 117108525670533) (lf 828743699054886920) (lf 117108525670533) (lf 117108525670533)) (lf 12175328519691862294538) (lf 3326211) (lf 783718701655769128)) (node (node (lf 12953329821) (lf 882786895388966932) (lf 12953329821) (lf 12953329821)) (lf 64327135043605) (lf 3187075) (lf 119855089664052)) (node (node (lf 133053390700723) (lf 7674755362948341383224) (lf 133053390700723) (lf 133053390700723)) (lf 1827023) (lf 864770301614358544) (lf 114362027737096))) (node (node (node (lf 5033271307) (lf 1004423675128807474) (lf 5033271307) (lf 5033271307)) (lf 96718788228421268019740704) (lf 8121131113) (lf 136347495694360)) (node (node (lf 10537361555) (lf 101159096745992) (lf 10537361555) (lf 10537361555)) (lf 131405666967751) (lf 3309867) (lf 92366493712424)) (node (node (lf 100617059360903) (lf 8560280123490093989908) (lf 100617059360903) (lf 100617059360903)) (lf 1108007568553853078) (lf 954842291477086224) (lf 102262903799866)) (node (node (lf 9076653869361651925158) (lf 1099005860212703292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16577798375) (lf 1116971880479064080) (lf 108864469516300))) (node (node (node (lf 11745222791) (lf 1004411581708681284) (lf 11745222791) (lf 11745222791)) (lf 116561454579844) (lf 16846315707) (lf 85768349843484)) (node (node (lf 990879889489084564) (lf 1044942872669356040) (lf 990879889489084564) (lf 990879889489084564)) (lf 14027448465) (lf 3547567) (lf 864786793483468846)) (node (node (lf 12416524455) (lf 936849882931986480) (lf 12416524455) (lf 12416524455)) (lf 8120868889) (lf 7084306408210998558736) (lf 981901273442500692)) (node (lf 35737953542169) (lf 16644907176) (lf 963862685005709336) (lf 1004413777510744084))) (node (node (node (lf 5570207763) (lf 1004423676739420234) (lf 5570207763) (lf 5570207763)) (lf 7047094343) (lf 2023615) (lf 8043735265026314502172)) (node (node (lf 1564823) (lf 107756703416332) (lf 1564823) (lf 1564823)) (lf 5704933397) (lf 3490145) (lf 100063074762804)) (node (node (lf 26941189333009) (lf 945870276460675120) (lf 26941189333009) (lf 26941189333009)) (lf 68725718605909) (lf 864770297587728400) (lf 14965374984)) (node (lf 136352328261814) (lf 7718199347) (lf 7516618776) (lf 1098983323579875366))))))
set_option maxRecDepth 524288 in
private def p13451 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1fb407880f90462129425b87f10fd21fac3d7820702da05a43fc82ad0ff6038c06c86570cca061450dc2210d29286600880a48a1b008c2864a178cb2195c10b86629427008c1294a09941207440eb85f4941317540e986a483fb08d411881fc8e9b0f943a64409881a1022503c05b02f1280607784ce93ff047407144ed89da08a24fcc1fb092609224efc38307021d9a4eec8fb0c7e245e1a7863091f70d441b3876c91530d841aa862c8b9f0d8c1b085ce91370d8c44d45d18696177a22cc37b0ba10e8622c83a091370d84319c34b0c6513d61c984f501c2004a391c3ed00c60b220cec72301920672092c029024914961f685248e4727dc391819e8e9b061c1fb4723881a0dc2300c187141115be043819c8a4f02cc19f43a189160e82292c06302f5148e00780a08833106404c89408a3f07d4124846d08de147a05ec3890179146e09b817702ea11ec28d451f826e05ec28dc0fd038514561e6803304e1119e031846682bb0f540ae451181ee01e2286c32f04a5124608d84908a17021c05245078186084227dc165140513e627d824701d603bc27c40c188ee05e205fc0bf0182004a070c0bf013a0382282c1611405140e2198486881310242434501803a012227dc46b08de084407b817889f305e427bc477042111a6062846889eb027c06f44ad93fe12b215ec0ab0385014602882bc841f013c15e828707f1066e22f80c70336083a1d0c3a1026913be1e082c288d30a841b943fb88f60cfa1fac3fb08d20fd211ec48f047913b625784da89bf015c0bc4491892208f44fc813489bb13441fc44cb89ba144224ec4ff0a1d119e1f68178879718041b187228743119c26584fa872f08d4500429d846e284a117c041093905ce1178172841b08dc10641d583aa0f2a11fc18d0add05ae1f0816a815303c40544229845208fa09ac39707410496092813482670494099425b849e0a72125c24b04b50b9612882e489bb137c26e44d58a0213b2257c501095d001626a800489a7135426944ab89aa12aa115c4f7045512a627b84a889a3143428544cb8a4a148a259c52709a1127e29384ca8937141c28a44978a3613d21d4c51f0751036e28f80da88cb147c27743a98a060ea21ccc5050751001624f80048457126c00240db892e001205ec10f072e0e8427d8525096602f406d852308b6119427c852709a206b4104c22b04110af61cc82bc853f093c14f42e784a20b9a394c31513bd1b8608c8a0682db0f840b6422d881e08b20bbc23702ed0b2e1cf82ca86db0e6c1b642c5873e0b12161c39f05850b261cf82c8837f08d40df41c3846a070a0e2c23503891486119820c841708cc10542f784ae0bda179c25705e509c612a827086830e741a0433f873a0cfa19ec39d0679070611a81c084e70954139426f84aa09ba135c25504d509b612a826c85eb095c17a433b873a0cea122c2310489090e118824286eb0e6c1ba437187360dc21b7c39b06dd0dce1cd837280bf095402f42f184ae0bc2284c39d0a11147611a85208973022405343dd8756108a1afc51d0971017e01983cd04e5016e02f805b00250d5e48b896701a623ea185c30b13910d1e1e183dc83b30d7c1ab83470c6107560ec86e10bb207542eb46e183da076c35541d983de07640f586048d5b1d0c3a482e30e99183e30786ad01ae036444946ad9152034c44d460f9142225c06a88d4861325044e6830913b90f2e30783ca841f08cc10744c189aa1302307c60f03d2074c356460f8d6a075c39443cb8c1e17940e8861e85e30e6c1ce82f083270f2c1e38486825304a40c944c3830e1b82251c4f70945050e1e18142897f12fc2614173809a05ca108c233042105ee11b817a942b08c408f824282d3049c01e8168942705dc488c3eb076123b605d80b711d923de48888b300d223da488c06b00da2252388c911016e22ca380c9ef14261c4437c81ed0e011c460e981db0e21284e4f786010be207542fa4a1180420282507c47508d6115224ec24f07c212740b64a0d8466100c203820c82db049c020816c8667109c20283329417009409649f3879a27ca504c3e509fa143428583f6940f0e5c24682dd074128160908246898f09541cf839d04e505ae020816a80f7147c263407580f603bc03a4a03804204b22b7c181031615ba116c08d05ed06ee11681ba9403004c0558199038127fe29384c2849308c412449fd824201ea163c39f00c60b1a4fdc05700e927e626d84ff8a0213fa4fbc40f011a068222bc05701cf048403840e581ca03ac073445388ae11b42294521887602cc0e04509887602cc19e40a981de03b40bd847b0385028e054800b014513a627480a089e30ec41f78403090d13a60428083020d0b1e1f682c682f308dc0bc44e5873e0fb416544cf873e0b1a25fc5270a1112ee28f84e4896f147c25d44a18942133a24cc49909e1127614e849d097d12d629084b682eb08dc0ba449d893a13a212fc51f0969094e129825e93eb02b40588012815702bc0558012848f08c412349f38066051a11ec229047927c604381a093df27bc4f881e7039e18124f8c9ef0e52073430f49ef83c207240ef860e93db0d641ab83430c6527ae0438407034127a607680f501c5279e07780f701c527961d581970291278e239846b0186083a2b6c18f0ad927860c2818f0aed277e17e830d1275) (q (ReplayFast.packedGroup 6 0x204002816c85c710fc20d416d8b920ad43de40e385c61a52040c005010217243de82b10f81020600287ad059a01cc2408479020a11c41ce80f301f60e6c10885c90f7a0bcc3e287b30f721f0c3da817900ee091c1f880810c760cbc3db816d0d5a081c0c186d681031ee41cf87cb08c61dec167875a800b001415582a900e6038c040886281c70aac15482ad00e6020407980fb10ce214407180d9064201ac414432180e60414079882900ee0fc42ab404981b20122178c32105e10bf60a58a0a814f004405342e38eee0df43bd424f810e02820b6c39d073605b2002c00500e60b8c15a82b3049e0a6443142e3856a1e54127c2b3010104ce1dd802902a604ca0b6c5a90b6a0b8c2d7408185260a2c3d04005800a01cc14d8780800b0014040816d05fa0c9c039847108fa1134179824f06d60a6c3d14327810200140b682fd05e601cc21f839d0736223c1b58361069e1da217ec07305361e7217bc39d073e0eec1dc87f500be217a0b6c081000a01cc238839d08fa0e7c226824b10c221bc21f824f06d62194141816d10be0eac135424f873a0e6c3b58773069a18e2125c28f00e505b61ce839b05ed0206039802785361e92002c073000a0bc40b68a13064e222c43382fd000a01cc0b68a1306a60c9c433801d076a00fc12584e1070e0bc4445824f004e020441f83a5880e1092013c07301b6009c13c8876804f009c1ce839f04d90e1e0938816864f0c9c17d82f1061a2192193c353007e0bc4193836b10ca0ed400e824b09c612ac02480d910ad0c9e1cd80f301f60c9c071867e86a72184149879c864f0e6c19383378ebe0e243b0432787360b961c3838b0ee905b617880f301f60e6c3f187df01be1f841b5816d05f619fa0b6c2e50fc5001603982f9000a1f8c3ef803f02da0c8c3ed83b5003a092c27184ab00920b9606c87d682db1f8c07980fb01be1f841b5847908e203cc07d839b0fae084412380d90cce19c4109865c800b01cc17c832f064e0d4c01e812702da222c43f886704a20f841da801d0496138427184650b4218ec41f808107fe0b9400283a9066e009c1db84c710ed05b603982f9065e0c9c1a9803d024e03ec23c816d10fa21841da801d049613842718465074a0e9c24c868710751266193887d04a20be41ce839f01020b940028337004e09b443843a588ca094401e81270b4218ec41d808107fe0b9400283a9066e009c1db84c710e105b623c80fb07c205b4432836b0286139c24c83a5106e1a1e108863a82db0f841da801d0496138425b84bb0286168431d883d10ae081c0b6463b880e068e04381a28b4311e407d821086a70a3c40740738f2e1684039863b065e0d4c3f245ad86c61a1a2d0c78f10d61e7c31d8353816e1ea2039c35311061e3c435847108fa113415287a90f9218ec082839d01e6222403980690b590d4e3d4878f10d616843bf88910c760d4c05b836b0fca0bcc446477f8f1e1dfa2d0c5a10f521f243c7886b020a03cc444807300d21efc3d882b511211ec61b587b111191efe1cd82cf0b651ec631d82f3016e1f922d0c7a90f9218ec082839d01e60e7c3d8888900e601a42d0834d0b451ec63c782b110d51e9e123820286a718ec238839d08fa0e6c22683530ff21daa1a9c39d07360d4c3fd479f94261f92179c32505e51e6e20381a28c7718ec15a879790d61e3e14887a88f0f0d2c2fe477f855e21aa31dc8910736116407980fb01c518de1ce839b0459116622c877f0c6e0e2431d477f86fa0e0c320477d849227ba3a6c07105c1137611484dd09b117262e487c885ef022417b42f3873a0e6c1794707810e2842178c40505e10bce04482f2845b095c11645c985261dfa2d8c68506f619fa230c461019a084222cc5c908b2172a2d6c5ad0b610b9e1d382e68197032c105469186ce1a421d2c08107fe0b9a094c3a502510aee3c7829310b10a7e11982350e0d096e11982350add050e01f836b053d03460a1825b01a21f1c00a87a681a3096c06887ed057600543be42bb81a21fb4141879684b7282412d814301a21fb4241810301e2200c038880d10321e1c40887b100ce0ac415582c9102a1fc4409425b9412050c06887ed0e9a21a443c87a70f8e0ac415587ff007a221c4408a1f05760f8425284bb04b51d36068810301e201c43f6874d05620aac3be879b050e0a64439477d8efa0a1c3df474d8e9a03423cdc10309060b243cb87890f3e1e6c1f8806b05761692504c14301a21fb45048a22944b061c0c785e69413050c06887ed052609ec43c414381a208d411b81610285217611887008e9b1fb442e82870f2512fe0c3874d097e05ca351ca090d45288e3d382790f2d2886003800f0149287e01e8044943b0f8412d482b82be280a3ffc06700d220aa3fdc3650ed11fe61a687728b5b0d4c1b285ac8b6316c42a2834d0b751fc615d83f10b491fb611a82370fd70f3401981488f9b01041f0829e8f5f00fc0244783804a094a068c0d10f5e00543c140d181a21f323f4c70f03061b323e6c7af0f9a08cc07880f904621fc406e80d3142e08cc11a81b503521ffc3f68707880e067a2bec2150e0d034606887ff046a08cc2b787ed020603c411b82310fd21fc43f581ab040e1c0c363818300e215f232bc03d009103463d787e9007a1fc432b804901a203643fd832d0145195e11a82330ade) (ReplayFast.packedGroup 6 0xcfa2adc55b0d3e15940c186b28c87261c186897486b70d6c14d828f116d17be32185ee8ab71a640c781850ab51a6634c81870abd1b4635a8567031e1b12360c21b04421cd234dc02f058509d613a868387820f62338c3ab0b1d00be138802f099d020604080728c8f0f041ed46458c8a192c0c286468ccf035406c89128b77085c34a45a58ce61d4c1c1874a89c31dc43bd83830d1d131e2dd85a487cf10cc294405187ce014221dc43b09c10f1e1e684c6876f0f1c1db415b82b60d7c26b463f82fa062c37345eb80ae01c22ddc5bb02fa062c37745a58b4a1ac2265c5e30bb206142e943f38996168a1a4c3490d790fbe24683f30269054e459896102a6250a1e2c3c5057e0fba265c4cb07ed01060208a1c89931a6c35781850d7509d613a896f0bd622da13ac4c90bd609d445c44c9899222ea2f5c281051a25b22f3c5e7052e0a2445b45e791760a444b745c38302179a2ddc74f03021b722d2c6bf030a1a72207c40f06c20d8c2f2440f8bc20d9c360408d881e0232264c27b12ed0d6e45e829112e5043608685c30b490c1e49d8307125d0cbe19784c90c520d6c31f45a3891e08a21fbc48f07ed127624e83f48b3f1cc40e9863c847b132c11e410d8b86044c08685ca88230224208408b8422022c29042098a8a167a0ddc5890b46089433840e9837603a410445898cce063c2c445b991fa019c46345918b3e08942bf456b8a6e0d8c2b945458d06153410e8590876b15141da856b06c215122b5c3670bd515161da85450ad60d8c2dc456b8a8a0d8c2dd45478a8e15aa356c219043619da343c2250e791a0e10b82230a9519fe0c386e48ccf16240c186f4887f269421f89a68cc31b8c364821b0da916be2d7859e8a8f199c0c7866085eb06142a3408d811a0bd2333c6670e4d19c633a866d830e19422c4c757030e1b8a2b5c5890ad61632333c1870da1161e2c38221044615222c3c559043e161a330c1830da515ae0c2856a8bdf17bc2b446438fd2063c0c386c88bdf16140c2857e8b731bc40c387788b5f15e40c285c08ae316e42d785708ae717bc2b945b98b72061c0c187488bdf17bc0c7866c8b731b6c0c786ec8ae715cc2dc45af8b2e06142d745ef8e9e060c37744c38bde130c3aa81830de5130e4f084c28bdf19842df45458c8617bc0c385448a6f199c512853d030a14da336c1870db9199e30e8543030617b22f5c5eb0c7a061c2a045738ae606142cc466193c21672264c3670991196604483308cab0bac19e43b5876a01d22e1c11b021e04542e146338c660a3c14d88ce8c6726bc14888d6876b012c23d83b50c1b0cfc2e443b589320f1415f826f04d60ed409085a18c6616841b3860c8c670d8c1b0863287770eec2e4463b867a1722025c0ed009518ce319864289cf139c2e446398eae19d410e87368c67187c0c285ee8c1b18f430d81850bd5172644d89dc8b6b02bc1cb44e784aa139a2d8c213043e088433645a58c360424339420f8e821d4c386820f0ce5168e2d18185043e088432a45a3843e286a2d0c7790ea20614378458f805e09ba288c0eb0a2113261b1835d0ec9079e0f386a4836f13240db457b877a0f6a294c2e906790bb617682a106d9149e1de83d88a3f0fa41d8425783be0f2a058c33d067602c4137425584ae095419d44fd84ae103c1d840a983ea147c09b80a889cf27d419f4415882a105c2fb44e389ce138c33044e78126025438c44e3812e1a0a066c0cd018e0bd2270c0b30385122e14289d0817b122c05e43b7898e00cc1db41db89c2076c29c81cf0a75076e0ed81e70af513862c783cb039a151226dc4db07961bfc0ed85fe89b7136c0f381cf0c19136e39981cd0c85136626c88cd02a222b226cc159029e251a268c62b06c61d8a263c03302890cbe1b188a883b3076444d832f0ec9012e07e8070808f048412440018096000402344bf80ae05d21f9c4fd09a20fca24cc0eb01ee01c2241c11d01b9022e04581a0876f0fb41db4469823a01c2027c2db009d10664888178872f0ebc1cb43a186f60e821c5c3e5097d083e1c58418817b086c05e41d983b2083a1d3c37d13bd02be05783a687230e44234416b824e05aa214c09100090ffe04087fc87e30a8c02e82c4877710ec29343b9823e091a0ddc42903750b46018826c859f0b3c16882d305b61d62168c2cf0b460b442dc42cf85b20b5c16785a4876f0f1413743b5890611ec1ce80b1067e0ea60178106874f04ec0e14387870e1d9c1ae8640870f0d541b1862e80ab047402a810685170ea414583a7050e0e1a145c3a90516237413f88de87530ed41d383a9070d0ed614588da87530e9c14c89c0870f0e1c4e243a7851a0a4c13d89d0870f0a6414089c285170a2c473827911c10a2e145827511c50d4e1cf8059020d0d3e29483b0865f10f447d8916864f0c9c19787090126185a197c099012a17d2193c5c30cb2025c337420f93da18fc4f683490ed9013e1f1804f09b6136425784d509a2083c037407785be0164090807685ef101c21142e78b621a020b6c36b05ce050a040c28305e5017e1dd83b90102017c17b83b702da1fdc190c15f1415017e1dc83bb0526017a179c29b00bd02061e8800507720eec04080b908fa0f442388455088618fc1ce863280bf0e741cf879900be1e120b6c39d073e09aa040c39d073e212402f87ee800b))) (q (ReplayFast.packedGroup 6 0x6cc0d887d70a0a1fca32ec081100214143f381af10b5020604081c708fa040409781c308e203cc22a877c86ef1bc41bb446588e20e7423e84550b9105b625d846502d9007e332838906f6197200cc6f7003e00643c046f78fb6005c3ca4273873a0e7c13946d187861b42139c3c104e51bc60db839f0de201e617082cf00f20a1443a46f1820a03cc03846ef85c20b3c42546e1850a09dc3ca46af87860f6a356c29b00e51a7e3c8827b10a518d63b783630c691546149886e86ef0014214810501e60e7c1bb874d00f30414079839f00f20b3c3d0437786ee04141ce80f301f60e7c06f807105c20b3c3e0882d01aa019c2a8834b0aa91a16147879485e715642a9837b0aa907661ce81d908920bcc3ea80bb0f010bce05b80b90f19050e27d8428805300a401582f280930f840a180488ccb197c1c1871c8cb71ca449744ed83be13b21d4c0310751064e09781930786020225ec0610025113e23d846f089d095612a84bc8caf0954377445d84aa1172316c2550d3d02fe12a80be8857095421542bd84aa0af228fc2550a3d17ae12a8a068833095420c44f584aa13d22bec25512210a7612a829c89e3095427840ab84aa02aa22dc25513e9004e12a8012876309541d8404f831e013a1a7c3e5069d0e3e11c857c8237046c22d42ed871e0bb202dc25500b516d621a85b4872f10d41cb45cd84261ab226ec059099d124600e8656889b07ec36c411787121242027c117091e013a1f1c20b01d61abc29042d582360b541f184dc885b11ec237844c870310b41e7435787020d5c144827711c10e061ab88db04fa23721abc285052e0a444e042e587020b920c8c19106ad087610e87128ab724044db80d5124508fe11f855a8b5316a4110821f0d0916a638d82230cb515862d4862d0b9a158226ec48f09b9062633281888b47168c4678287135d168e13d827911ad013e02785a289db00dc2764531932e266c14388c08a5f230c13c88cc8a5b09ec149899c8a570b2c17043f98862070a1d7c11d0bd50eb60f181ef07950bfe17f89c885f70bec496434f891e06141fc4255869e1b8412a434f869609561a78255075a0d8c1b38530875b095429583610a590d3e29783af075a0d8c1a746e186a214aa2d8c431037d030e061820a8287129425d81428afb16c42be46d989260912368c161028d1b3e23a846b08a11aee23d81768d5f11ac1234255885e0952355c11b042e0e82272c06309c91a9637881788b63088c246457d891a16c42be45638ac61afa335c66b0d491a860ef81cd0d5519ae35481850d2d158e2b181870d3918e607e83e68a6b174c0c385348bff17fc31c46658cca06340c5853c8c9f101421246398e1e193c2c245ff8bfe15fc0c686a48bff062c0c7855c8b9b062c2ca45bb89c6173404c85fe831306242f145578c72155c33582230e7d155e10a85ba8307155c0c186528ccf03bc23781788313150c0c4861c8ccb14d42ec818f0bc5195621786548c9b11ec23784548c43124c32646118c42086c308464f83121aa22cec6d10c9e06340c5859c8c9f16fc0c487548c7f27cc0bd45a98b521aec0c487428c5b06340c786ae8c2f089439c45678d42061c2b3461392660c3c49741cf839e14da2bac63f0db206043a1423f847e15d40bf817d0b3515d62ba81890dbd02f605e86168c0f015c0bd460187560f62281c1d3030a0fca199c333084513e61948782891b285c2d886ad0cc9012601f804885df0e7428140c981920bbc1b740e9929a255c103895a817b18ac31480e90b8a181c29f810b05ba123431681350c0217a42fb84f90c2603a42e286070a7e0b7405e862e8c5b03a42e283890c5d181e197849d89262812074c0e90c5a109e24983b8882b0eac21243d385ba127437040e9823e18bc327853f140a090c1e981f50bee181c07486130186278c06e8087025602921e9c62b0c9e14fc33385e90bba060431585dd07a610f43178427082a0f7c4c44667823e17aa327c62b087a18bc32784f90c26199c2ee818d0bee109c20a821b12d5199e05486070bee03a610d80e88c9f0ee4235862b087a18bc2f481870bee109c20a896b0436141c30944ad809a0f940b984ad00dd19360fb843108a904c60be8130897b0f5c1d844b58862070224fc1a50ded05a603380448267213c41380f101f208dc406849f0f7604cc41a829f04b621b43ec80dd036a034c32641338f76034411980f101f208d411b820702d21b3c25e81b9096a211c0998a030fb20374069864e826703440b28793026621a2259c0110012028224fc0d102e2203222dc113022e1502098c1d10262250a0c8c66711d6035c47c40278322009c03981b704fa21da0c8c1911109036e093803d01b50646158819110cd073e0e68546836f0e741cf86ec83231e941ce839f052609ec03986ed10ed03a60e7819108b6105c0db849f096603a2378c3c700c61b4a377c421076119e616d86788ddb0f04135468f8d1e0b6c2aa46e38242090a2cfc59f0e9d117622e83b08dbb149c1ec83c10591029e00480a68db7008c192825282d3081c0b88168826b123409a46d380660f3413746b3886e0cfa219c27711710d06219848708160d02201c4030802121a176c45d05d91a7e04e809f00b510ae216842b076113b608b84ed00dd168e0c785a28d33124c0234339867200c41384565885e) (q (ReplayFast.packedGroup 6 0xc4e23b8380861f0c4c187897089c71a0433e834d0b89136627184d889d313a40c0818d0af113a62e0817f0de9138e2718181031a15da271c6f302fe16fa26cc5670d89124628f82c882f715f40bd44878c8a05f432944838c8a06043284481865a0af223cc11308f102b6056865488f30f9428143ff8a3a050427e430d861a0ffa13dc27b0c250ffe18983fe811f101c047421f843e11e411082230cbd11f60f1870c86370c6c0ef81dd0bc10c6e2fe81e90d4d070605581c0860b0c1418d89ca88f31c341128672843f1a4c3a9821f0e4911ce3a282250cdd11c619681c288cb0a144cb4439887217f40e4860a8873074c0ef86fc82a713640a943ad8d4e1b0c1128648863f186c1a88746843b0874381430b8b9a185a184c45b06790bbe184831f061602fa02fc2ef00bd023e202808e84fb0eb414b827c875b234c14289b080ab03d402180aa80a7015402941ef8c4e18a41bd862e83d70a6c45c40fb81f61acc1d841e5875a07ac0ee81e50c3d07ae1e581ef03d617d21bcc3790d1909f613e88d0886b258c14888b483c317542ec81e10bc910a6088855486870cb40e0428786860a1a204c5d10bc1100e19681c487ff09ec4a0405380a613d2071c0e307120dec34543e188f611bc22843bf87821aca1dbc8c10512231a1d4c34b0c310e7e28e8514873b03c408180708737138c2dd862a873303cc2114005800a09c21bbc11d01bd05e6196805e828f08dc0bb8179005a051a0c9c52504dd051e0c9814686370c6c05f431f817e0c7c184436d88be0ec2177c2ef086e0ec21a4c1150a790d0e47680b911250d0647a8893052623c218ac2e106ad0a1e476889484f70c5418b8311139909e613c8931115609ec49a4279850e0a4c13c88a4850f228c1438928865b10e421a83b086330fac32b842c857722fc148899085030aec099427f8502235c13f88d285030c644d9828113710c6618c827f84fe0a6446842738b4609cc4d44319850e26c2183c49909050c061808900860716340e9859a860301ac03388d285e306c41e5427393660a4c468425191fe225c14989028133021c009409584a2025429c80990a65025604a80970a91094629f85810126153a0dbc787036d093634c83de849711741b6422d81fa1062115c571069615ca0ecc3bf07b106de38585f903a61bea0cfc47f08e611420b4c42f0161051632b80288287050c1a8834b0b961904111861a8287050c0a282230c69051630c83630e8d050e2d685c681b7036c0d0413186a20d8c375872f0d7a04c43a340c7818e004a093c01502d1041e02e805305c104161db86a5078d02fe05f8105127a0c64496410586020c0c49940bf860e250201ec03d017e01ca002c005075103ee002834081e700142014055800a015206dc005081101e600284f080e70014274405f800a121a01ec005020d00ae015803d0d720d3435b403d86b20d22015c5dd0bbe0d0c2f0402988561142013c34b06c617e200cc3ab07b50016014800508e20e7423e84510b91001601384f900e6001400c81d8800b00141ce85f70bfa0d0c2fc40198042094c00c402786ee009c1948018805300a40b2824b005600a44148795020a12040af817b02ca0ffc00280f300e21ef4033856902e2203a015c377056a009a014ca0b00331b842918073036e1e64148885e800b01e41bb8027000a006417886371081006603c8377004e00643c5802900e60a4c15a88368053119403c8165141604b441b800704e609ec41c4019800a11940a1847901f600f4108802902ca282c0968019000e002c139879b10f61f9c44787cb10361eac437824d005601fc06980db094a1242014c47901f608440028377004e0ad403980290aa21eaa014c465080e00a201ec00510b6101c232847901f60844014c79b033e002c09681f9084500160a28005036a1ee41cd839d08ca050c196822d028a00140da885700fe0ff412880730766017c00d880b024e00f41cf8399045600a43c8439f86ee009c1f082ad10a90cb603c8833036a1f4a0a2c46502ca04b40038273141605140da869f10a105162328165025a001c139814314161992040c34b0c4901e603c8377004e04141cf8081035606a40a2853b0faa0cb405184690ddd05163f38145085114ee29d8004810301e404081ad108a216c3c886ad0a7711240b2847101e61e9a232c46500e601e43c681b7050a2122232c3d108c913e627c852385361a1227cc37709f2009a242c0070a45051627d884c810301e442287d709f6001203cc377004e197403c8081103e04043e881af10490406010832d0a15020603c81a5104901e607981c7020a040423e85950de201c403c81c101021e043d685970176019c0e4853a8103069c4194079810212142408479020a11c403c819302c204b40038179028901e632e840701e6020408280710202071c23e839f03860684007827300f11bc62ca81af0476165e3c080f3038e11c41248105073a1eb403880670b32165c1a6853c8b2b11c407981c7049219740408377004e04141ce8021065a142c37881a504761e2c03887b700ce16542cc83430b2d1bc6010850506ee009c196850b020a12040bd81c708fa04040e187f3106606e423880f3038e092408280710a8d19760798101038e11f432e812f038611c4124845113dd19963ed878104f61f7232ec0810cba) (ReplayFast.packedGroup 6 0xaac0128055038a013c0c640ab853222d2027c385043a0c740ca80fb009e02ac05040fb88ba147c26740c582ca01b400482b501ca0ac40cc81bb01f626fc46c8299137502ae1698678814326142318980810b0dd42ad406d940613ec00480230db601b4127843903f20282036c17f00120ac41558023056a02ac04280c50186279c0cb81f9085a133c167898512ca25640d5806c832f07fc050c5090b9102160508085041608740c6c969052a25920bfc0ab0ad5058e36982c70525047e22e82c881a70b5c07140a7814e161416c8720814f0b6c16b858280db102c1b185fb0c0617cc35585f4807b029c25c8308801300240a180d306b6002601e8075001201b401e849d023e05942bd8607024305f406dc363098d034e0b28646801300f4004849d007a126409080db14060c1c24181630682034a0b1c251036a0354069c2b301a5036e01e84990012057c15989ff01b609cc10e821106260db206dc03d093200240fc82b313fe0b7c090839d078a18cc10e8211041611ac38380db001e09b40568473011904861d781a902c60874139400980120acc01e804b140a11b4306803d0932039c090823100960d4c2c783dd13fe09020bcc1a90fd5002610181ff0c6600f424c804b02be04ac14082b3065a27fc04480090119058e27b84de8287050c1488432828722dc142896c823f058c35740fb898617bc20b8072807b00f407d81650615013e0278558820f04cc148878881f700f415982e10552041c1ef86470af6112c1c782cb01de03f408189e7048e03ec11f81430869041e0b2803c80e716242d7403d851201cc01e8107084e15ac1ad410788ce0b8201ec35b00e60acc0728a0302be0b8415480730566279c4f48467076a0b2c01e849503fe05e419681c5081a08ac13183b0807b08c41dc811f08da00f2039c28900e605fc096800b06b60a2c11f81f70926091c075818d020e18ca0c6c3e30422117c0d0410789e2063408383ac82ff0a2c0fd83e680e70d6c039863304060b8414584d902fe080419683e3037a065c1d8851f079e098c2e4417f89e20d84083c4e9043608940bf854a80e70d6c201812b04420b8414583b500e60aa416580ef020e091c23684e680e70b8416082b300e60906044832e80e70e64199824100e5100e1f3828b88ce0b840d4828a875b0d8c12b436186c20eb21f3c35b037618ca1c9c3bf0aca0f62036c16507bd01a60368068863b065c18e437581ae036447941ad8cb20cd201ec32f0b920e4c07289e713d2027c01e860d07ce09a41d8417580b605d205fc0bf124626ec0d6898a831b0dd410c868682ff0634329817f0c95022619a8331011228420ddc5ef03760e121c7c2e105521392149c5150a121faa0dac91f124e0a4c45041a988ce1b4c14e867102e902ae010882b015502fe05f8919036a263a05fc1a9035624e2046c2ff043a023405f431d81960c72177c2ef12c90a0617b838e84430884140438f880607fa0ccc20303fe04ac0af86bb03310c6618c8176815705dc14e817508f611dc02d80870821002600480a50156021c0e24199853a05d407e819900b50a26144838f051e0a6c46e438f8512271414888e6809f1a5433b804f0cf5088611882330439084e308821304421852185c64706ad087610e848d071e0c2a10ec38f043a123222ec05d097900b601682c888b700c41f3430186020cf2144c29705120a5446f400980122862227c04308b510e62b789f1081a141a205c70d0dfa1b2c2fe84790e410c7605581c481a7183c205831d052624fc069890c8683035c06c8340881723544d6829313790dbe360874504261cea02fc46d00bd03362f98603042e17d2046c461011a1484105840b01990316062836e86ff1a4c1bf8688883f0aa4295405f88ea11ec02f419d88c20672199c2b306650dd6349821b0cd10c0623a847b08fe017a10fc45d06e901b6180806b00da225a034c8f912ca01a445a40cf843e0b641c2400584e2001400680ce875314c4296852e870b161c2c8854c80ab03f402a410b821615021a5c119021e14ca18fc31f06c60ea20e4c439004e0d8c1a581c90c1107461c284651181072e0e581d0805f00bc376441d918e02dc48e41d183a21a8a1c0c3810e21070e36981c288130a6c46d42d191ee16e44af41c3887609ac16883c903850e8e204836306a21af21c0c0bb017222720ebc41f074610720e8c381089d072e0e581d70bea07442f841d783d2075c37c447d863611f430d44cb888e11ce079842487070e0c2d94385852209dc46143798a3e0b0a186c2e5070a0de217fc5a908e61c2217dc72905fe0c4417d42ff8e520bfc32d427b861a09ea24bc4970a250c7618e890701ae23c218ec0d901a624ba182c46d04890bbe48a81b5130905f626584f50bda05f430e40bf85de02fc18e830489eb062c2e1444f8bae07242ec4181830219aa1c0c1e30d4105060a0838083cb07a42fb41cb83c607740e58604830307940c581810d91095e29a85e283db195c1ca4199833207120f3c657089d0796387817d0d9907860f281e103ce07b412b41e783ce1ad2278c4f10d5215740c3869689e313c40bf818d0d9913c62c281810ad10fee0ee81e3017903ee1fd80fa82f308d40bc4487936e242406989368907121c241818b0c8913262ba84c8890f121c33a42d587aa0b52187c30f0c85)))) (q (q (ReplayFast.packedGroup 6 0x3441d884050cae11bc02384770932012c1bb8371060203dc0354013877a149c00986570f05004e23d846f0a4e0474228400b879209a40058012820305b425287ae81ff0bcc12385b706fa16f2020c21d008103e60bf82f481ef0afc135409981320702060c0c1076103ce1e081690dd903c60b0834681d708ec11340dd839612d40f0408186c60202047c36f0e121c1410b871a80e301c414781ea80e301c4142828311bd01c620489c2808713242b0816f011d00e603882390086037404785e90dce132401c408f8086037403889fb05be023c07586070af6016a075c12f01d603c4315862303160b52078c12f06c603ae11c87630c5208ac0c5815a81bb010c35c83630bb9023e0ee81e48073123c08881e909ae0d7c01c815c8087034c1d780d301ba04e409b86d10146034c06e832f02be114c02b8419025604e44fd804b0932023c021801281bb12fc069c5e906c61b92038c07101a61ba405e83650dc901c624e807081a7115c038c2010e81017e038805e80a701c4029400580e20012061c0710995030603880f280f301c403c4087810e0d741a8875c810f18c41a2862880e70a6c245406b872a0bec17f804080cb06d41d382e5066d016e02d807302ae054c035806480e7021c032805b11620534039408780ca016c0aa807382a601ae12c800880cb016c0a5806502b2053c505894a80cb016c0a5806502a2282c45740658296282c46f405b8296282c1ad404592de019402d80451355016e4d589531332280c010823b00b6263410381a500d601cc0cc80c10e0501ce06187030d8e1134371819480d700840fa851b0e0617bc288820a80b7280c010840713d6021c02d806b001a04ec240406b8202021c4f584070346280c17b81a104221c1a022ca03004201944cc80450476101c4f5808703ea254c02d86df02e206744a4406589f60a22022c98d133208ec0d280210e1e07d422684da808301041428277119d01064d4829111a100fe00c817b047d007600e803f0566248a01fc03f01ba247a01fc2b5003b00740228913003a23bc45082cd00ea0b3c15c82ab124200fc09384a50976010448740458562248a00ec9251226019400e8923059e011415088ef01ca01ac069868f048e16f2022c2b7003b019416682a905c223bc0728921007e247c00e82b9124a244c004890f00e60104122824309d6122423580eb098212ac1b9816b008a038c0b8838a80e700fc15c8913121e119c020857300e613ac1c484ab0a01019648f89251226019448780f1055223bc0728921003a287c25284b7097605ac3e6836901c611640c280090dc60d8c2d240f1923e248c06ec28d1141010e15480428183082c07b80c081a3112429340cb8b9e1a442e540718196040c0788237046201c42b540cb819620840b28789053620ba065c0d10196071c0cf40cb819603fc11a847f0462009414f8789103a02ec28682530f9e0c8c0d3833d036d034611a885c8197032c14781328197032c083881910120e74101825b01b9032e06880cb01bb08cc07880f90462037410e40d190b205941ce822e8197096c06580d110b220c40b2839d03fa210a068c0d1019605c4119823704620e741068073042e1982065c25b01a208cc11a882f104620740b2820701962082101c165100a201c0fec0d1046a08dc11881b90a8d05960b281fc83b71174162411182260822005c00b03b5043e21b8202821704440854109821e0422017c3c1005d08ae0a5847c834327941d8813d0341084e10983e9099e0b0c13184dd058e08ac07789f90b91084e1f484cf01de13741098a0b047e002412142138a4a0f3439140cd8426033206fc0f701de037a071c0e309c1091e1c4838283eb07d450a84b30e0e07d418281c0818f19fc3b140c3818e030c24242418c02108a11ec67502fe1532117c235046e08c4421814910450836119823704621b5c2b686d48393072418f40c1818208320adc0390226123c1ea815b0411017e02f833a8453058435740b3816605e2110c32b0f05086e5058008842b0594096421193d20fe2104c18b03d208a20dfc1bf080e0ec20e7c185047a0d3a0a4c1cf0bdd00b63f5802d0291080e131833e83d70a4413b88e2823b071403a40538096126408e805308d1046608c828303d508061b180bc83f3109422941f78066004a08dc3b305c5046645e828512f1044608d81188217046c0fb81110b310426084810a83ef046c08c861a83b700441758308823304641a441c585620022074c95d129a03a411740cb8372127a063c20b0196031a0dec3030a8505061f5814083770ffc21d41b585ce0c341bf41ab8b6a067609e83b0833309143338242832f0914121846f140103d607a80fd089d027e04f809d002502160428486832b061c0ed4191817202ec4534115822a0d2a02dc05b083106364ec81b1136d05d621f84410886276a062c55705b608242a28593042a156205fc295052e235a055c4cf058a0fa4138406d929e08bc4be404f80120aac0c6804f00da0ac4072802514160c840b281f9017e06440ba80cf015625a205fc10d017e0b3c163856a817f03142f780730ae606ec05f83a100d2156c0ce8552831b0ad4004417f831e19b20bac96505de028433140c5853a06a40ba819b043a09fa027c203018a07fc0af800900da071c0b282b50322039419682b50562) (q (ReplayFast.packedGroup 6 0x2692030c1b10476075c28c84a109a607cc07580bb0181017e21e80f102e9013617e8036808b04a40c4403786ae0a2446e8075002e00244cc8683120a26ac01b8067047615fc0d881af138e0114495403780121b6201ac0fb01c500ae00b81290a6d006e09c801a804f0d54043401b803602dc035401b8036231c03a802b0556023c01382ce80570edc00dc01b011e01dc1ef401b855e0a9446588c50a1a01ac44a83110a1a01ac3c18323119201fc00d401d89a200743a085a7018600ac0698717009a0b6c24784ed0c5100ae2d3801d0186119c099401d884e00dc2718427047202f4058801d006e021c051802b01260d3438a402b89a208e405e802b03f60d3401a86b6805708e405e806b00be0d3401583fb0e29017e0358239017a017c06980a900dd017e0358239017a0184262805f00df0d3439581cd0e290186026818705ba12bc05d806e80bf061c1f2849302e604bc1fc80ed049100de21380a3003a08e405e80b109a2017c34087170126018403583fb039a1ae4396843b015204bc06980c7006e0b6c2564061812607ec01a86b880bf08e4100401d884e16ac0518095003a153c1128580806b017c01a889c80bf015c021404f817e029a012c06101be017404f400980121e0c0128009009e0aac08e8657056a143410d808f00be0714190831901ca015404280f9002d015616780fb019e084c0718966804b013c004805f03fe009419082ab00aa0a02027c05f023a013a060c89901b2239201cc33504f600e2058c109022a10a2053c8d3053626e2050c00900ef01dc05080a70285028603b82a9005210ac050804b014e0cfc05886af00e102c625f83f9026205f2053c64701ce016a050c23f014e0b8203bc2a90052002403b80a105be08fc053c4e501ce1492050c2e10096028402880708143191c1c983a280ef035c1ad40298052017e0048029001607ec50540278c8e0342005c0290012002c15a83b901ca11b436d89e90c75002e03b8029004e028416780a10052002415a81c50f06002c2e480cb00be0c94042400b805200240128783056a071405385c9001612cc04280ca814f0ec4137845b04d5028601480090556071410982c707620ed4267869b0c721e0a03bc02900120ad415581c5004e04cc00b82b9014e1e0c06480e312ce01b410c80ca805300a4121824508de03bc05880a100ee0f6c060812501ce016c20740e7878e27cc28a81bb0a1102c636c80290162090c076810f0b91033628f841f092102c605080cd0dc604cc16786d90dc60f7c05883dd02e9033603d82e0814300a405080cd05c20f6c073858f00e10336050802907b60a22050c029056201d41d882cf02660f6c06080a102ea02c60cc84d88143101420080b10b9100a601480cd048a11bc0cc824301da03bc37180a102ce0a2420f83cd02f2016414940a18d060282066c2b1055600a41218245032e03b423680cd07b20efc2e440cd82ce1b4c30640298182023c01440c1892604ea014c4930051023e120844707ae0304047801300e9023e120844707ae111412a8139028a11340b08783037e283409f814d019a0d74047414d886a052415d413f8a4a06a418a400d851e228a003c007001a04fc15e40f9847a03e40c1411382260b6416d863c8227150c16b854081b705f424180930301014637180510bc60d8c35f40518352036c13086b106c6014206dc1a9022609840d480db00a1044e13086e3059a01441b181130d3a0f9418d83f280a30b342e9817d0bb20f941fb850f09aa0b7c02840b58826110405a414b9156019c47a413b88561152023c04703c104e62248240826f009c12640ff820a016a071c0ff05b6038a07dc2cd059e032615080c905da03ec12e82b682670b84167801682030e7c2d840d78c8e050a061c763031e1d02050c41f06ad00be1f0802e81371b3c0618a0e81230eac0fc407d80960fe203dc0270dc501462e980510bb5009e0e289fc803f0b8415182ca802f01ec45d807d002e261404d8915004e257c2f3828512ee0f043c183d90652007a03eca0b0bcd009e45d8017130a1124142807c802f179c01288bb002e085404840178136245420985e7117602dc5058025062e257c22081b3002e17dc1e5845307c20f5c0b085fd004e10ec21789f701620c2415181008137259404d898500f613ec4af81b11176179c14282b50db625dc4c080a1055625fc1e0897b06d6092c38f40b588a60bc204dc50d0bcd024614d898280fb1a0c4bb4017802e25140b0807b93060a6c45d401792b2069c0e3807d029604bc0dc81671176005c05a807b0962133404d81f105f210f43c18274803f007c0d78964803f2604048844d01ca259406b821d0cc6118400f412983221072092c41f0591045e08b859f05b206f208bc2db05ae162c2cc81d30a81044624c89fe820f16741b381888207040410980d50cae0f82080c02f01a902ce059851481ef0254193818f073500be16184cf005e02b422e40d58a4e13bc1ec40d18af60b0a03dc25f00f604a409240798446045a00dc01b01aa0402035c07900d60ac448e407992360a4444f406b852e227a02cc4fd0685015e24982450296086a023c3f90395004e2938013023a0f82009c46f0a4e0ef423d865707621014023805700260a9c2348499043e07b202bc4690145011e02c805700f1004e29383bd0026) (ReplayFast.packedGroup 5 0x19601180cc80c3008c089405f804604ca00fc023003d015601180f680a7008c08340518046107a01fc023007d013e011810a809b008c12b404b8046158a024c023031100ee01185fe806f008c29b4035804615ca019c023059d00c6011853e805f008c2af401380260b84292856a804f004c17040038046000a012c087004e0202007c07311c20a0c47340058a2a0f34059817900b20cf2001c0090556000c3c182b504ba0b3401782cf032e00d416382b90192048c012800f0062099c1328033000a11c4102806d019e05244ca4025859a0aac167878304ba009426780ab08f6147c07a8528804b002415580030f060ad412e82cd005e0b3c0cb803500ba11740128055076100961d58397033600940628701132900be16682cf032e00d41bc81db07e2003c0cd8397018a045c4ca4025801e02b413840038f060ad415582cd00120b3c12e8025006e0b1423783e901ca0c9404e8145000603540174037804a133a011c0750027008c01d8037011e004c15882b3011100ee011800907be1abc09b803b00fa072a01dc0230c8e0ac400481d08047004c00482b1009600ec011807b03c2072c06e804706b600dc383810504f2036c26f814103cd008e01d800905620ea407f8022807700240b382b105be1b4c0384039801206aa01bc0530025008e00482b100a20ea2009c009065e1a6415880230026137c01b845302ce126432783a504160acc0888293008100de0048023065e004c1548499011e0f4404d869905620b34159837302220194051810d011a00e413d84d1039e0f941f7820e80270024009864c80470cbc00ac2b10141000601b804d0012000401187830db6005401d802f82ce280a00ac6db0f060054110804f0012143401184630556268c4728441031a0a144e780b5079600bc0794015844214344dd89d90db6242c15589d513a623a400a804912a9013e110850d14261b6c17c82ab009e26ec4ec890b13aa274c06c836b071a13cc25d87cd12a9013e15586db14260024286805f02ea013c17c80b51326268c4d289a111fa267c1d983fd01b20dac20d84970719017e01182ab14260be436d80090076017c46389a3134223f44cf80150092254202fc44100c2005a01dc2ab11a60a1400b89b1020603cc3414001864200043c140038066058c13782a303ed00062868023025a058400088e90536276a000c023065604b40b0800113ae0a6c47240018a1a017c192832b05f2000423182ab02c609f2000c0170002234c4c989b5120201a405d83fd002a01bc28b84a3095200ec001812680df046c28289b88003005c03088fd13420b4406c83fd0002129c24d811b0a0a))) (q (q (ReplayFast.packedGroup 4 0x3f43064011801a0004004816702f20462006c00100120f7c006802903aa258414d88b2801b002c02940018776004400481c30002059c28d813d05260ce402c40018012003414482590006000400b800b0089003600482b106b6039c292800c802300241ec83df03b21a0c293800b0786146c0578471002203f400d82cd0dba00ca00dc00900360ac401540118012008404c80110046017400f811e804700cc013800104b20d5a00dc05106ad00661f680630045003600680191416016c1e380708033001c1ef400d881e001e003812100ae01341b1804a800f0024505803f0032001c249862100d9001e00d8043084215f400c8049007601540f181cb03be10c4003802f00d20a1c03380b9001a052a02ac0490032280c03580b711820a3c466404380aa006c03780490076010c04b807300d600842858a21014a020c20a84b513e6064a039c06f008600ec02481e303be0d64358406f80aa0064249824901de1934310863e80db19340a340558032282c03840478066003a01fc019141d006e22980198db208a400c803f08f60ef400d81bf0cae072c051805500d500fe11481768033006400dc22907c205da00cc229003200fc21280fd0c5a011c00d804880d300842f580110131008e01181248057008c01540458046011200ec0230039) (ReplayFast.packedGroup 3 0xe1c01e837b07220d8c313400d861e00243678381066a18ac05e801d006218bc03c83d30b8a0e440f7400b800a08a400180290025000e0008009000a001c04783e10006002c36c8177006e0d8c01a400b84520012001c0170006179a002c001000a001e003800b002a005a005c00900c2280c1c04005801600240958167000210ac002804707e200e423380090db21934507802d05920b0c08f83ab012203bc15582ad01c2022c020400b801200040b382b108560014038400180160024006801b02ce004400085a102f200640198027001d006e008860103b21a0c00585a1045a1832008c05f002218040ec868300ca)) (q (ReplayFast.packedGroup 1 0xb3401382b305520ac401483b1057210ac005830f0256003400781ad0662117427e82e900a204040e480e8801f013c00e84d107ea143c27f8135004a) (ReplayFast.packedGroup 0 0x1001200141e8800707ae023c1f086cf0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13451 : (runProg 6 (evenMask 217) (s13451,get4 s13451 0) p13451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s13451 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6292,(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1444 u76 76) u90 90),(R u113 Z2940 113),(R (R Z4977 u76 76) u90 90)⟩,⟨⟨(R u1 Z426 1),Z6618,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u36 Z1825 36),(R u127 Z3260 127),(R Z5174 u112 112)⟩,⟨⟨(R u79 Z753 79),(R (R Z6985 u70 70) u94 94),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2141,Z3763,(R Z5519 u90 90)⟩,⟨⟨Z1189,(R Z7548 u88 88),Z1189,Z1189⟩,Z2355,(R Z4819 u90 90),(R Z5960 u68 68)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z6354 u88 88),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,Z1513,Z2994,(R (R Z5011 u76 76) u126 126)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z6737 u68 68) u94 94),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u102 Z1899 102),Z3328,Z5220⟩,⟨⟨(R u79 Z792 79),(R Z7120 u94 94),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2168,Z3868,(R (R (R Z5581 u90 90) u112 112) u120 120)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),Z7667,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2478,Z4877,(R Z6004 u68 68)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6448,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1651,(R u44 Z3087 44),(R (R (R Z5053 u76 76) u112 112) u126 126)⟩,⟨⟨(R u79 Z646 79),(R Z6819 u68 68),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2010,Z3525,(R Z5308 u112 112)⟩,⟨⟨Z961,Z7169,Z961,Z961⟩,Z2241,(R (R Z4747 u76 76) u112 112),(R Z5734 u112 112)⟩,⟨⟨Z1390,Z7734,Z1390,Z1390⟩,(R u113 Z2623 113),(R (R Z4902 u120 120) u126 126),(R Z6076 u70 70)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z6540,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1765,(R u127 Z3166 127),(R (R Z5112 u90 90) u120 120)⟩,⟨⟨(R Z720 u94 94),(R Z6849 u68 68),(R Z720 u94 94),(R Z720 u94 94)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3632,Z5462⟩,⟨⟨(R u82 Z1000 82),(R Z7509 u88 88),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u44 (R u36 Z2259 36) 44),Z4777,(R Z5846 u126 126)⟩,⟨Z1407,(R u49 Z2719 49),(R (R Z4933 u76 76) u112 112),Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6306 u85 85) u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1470,(R u113 Z2953 113),(R Z4985 u76 76)⟩,⟨⟨(R u65 Z441 65),Z6644,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u44 (R u36 Z1829 36) 44),Z3264,(R Z5183 u112 112)⟩,⟨⟨(R u15 Z759 15),(R Z7018 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2145,Z3826,(R Z5535 u90 90)⟩,⟨⟨Z1199,(R Z7565 u88 88),Z1199,Z1199⟩,Z2364,Z4827,(R (R Z5974 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6364 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u63 (R u15 Z1563 15) 63),(R u63 Z3025 63),(R (R Z5038 u76 76) u112 112)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z6744 u68 68),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R u118 (R u102 Z1953 102) 118),Z3378,(R (R Z5232 u90 90) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7128,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2179,(R Z4100 u76 76),Z5606⟩,⟨⟨Z1294,(R Z7688 u94 94),Z1294,Z1294⟩,(R u49 Z2524 49),(R Z4886 u120 120),(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z6460,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R Z1657 u88 88),Z3112,(R Z5069 u112 112)⟩,⟨⟨(R u79 Z657 79),(R Z6823 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2028,Z3563,(R Z5420 u90 90)⟩,⟨⟨(R Z969 u81 81),Z7355,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u44 Z2246 44),(R Z4754 u90 90),(R Z5740 u120 120)⟩,⟨⟨Z1395,Z7755,Z1395,Z1395⟩,(R u113 Z2634 113),(R Z4916 u76 76),(R Z6092 u70 70)⟩⟩,⟨⟨⟨Z366,Z6558,Z366,Z366⟩,Z1811,(R u63 Z3234 63),(R Z5134 u112 112)⟩,⟨⟨(R u15 Z731 15),(R Z6868 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2112,Z3668,Z5492⟩,⟨⟨(R Z1044 u22 22),(R (R Z7519 u88 88) u94 94),(R Z1044 u22 22),(R Z1044 u22 22)⟩,Z2295,(R Z4799 u90 90),(R Z5853 u112 112)⟩,⟨Z1411,(R u127 Z2849 127),(R Z4959 u76 76),(R Z6234 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6314 u85 85),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1497 u85 85) u94 94),Z2961,(R Z4991 u76 76)⟩,⟨⟨Z459,Z6692,Z459,Z459⟩,(R u44 (R u36 Z1833 36) 44),(R u63 Z3274 63),(R Z5188 u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z7083 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u44 Z2149 44),Z3832,(R Z5540 u90 90)⟩,⟨⟨Z1236,(R Z7633 u94 94),Z1236,Z1236⟩,(R u102 Z2383 102),Z4838,(R (R Z5988 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6406 u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u127 (R u79 Z1589 79) 127),(R u127 Z3051 127),(R (R Z5043 u76 76) u112 112)⟩,⟨⟨(R u79 Z556 79),(R Z6776 u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u118 (R u102 Z1962 102) 118),Z3412,(R Z5264 u112 112)⟩,⟨⟨Z922,Z7134,Z922,Z922⟩,(R Z2183 u108 108),(R Z4716 u112 112),(R (R Z5647 u112 112) u120 120)⟩,⟨⟨Z1301,(R Z7698 u94 94),Z1301,Z1301⟩,(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),Z4892,(R (R Z6042 u70 70) u85 85)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6496 u94 94),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u49 (R u1 Z1679 1) 49),(R Z3120 u108 108),Z5091⟩,⟨⟨Z671,(R (R Z6830 u68 68) u94 94),Z671,Z671⟩,(R u36 Z2036 36),Z3589,Z5432⟩,⟨⟨Z977,(R Z7427 u85 85),Z977,Z977⟩,(R u44 (R u36 Z2251 36) 44),Z4762,(R Z5748 u112 112)⟩,⟨⟨Z1399,Z7779,Z1399,Z1399⟩,Z2647,(R (R Z4920 u76 76) u126 126),(R Z6116 u88 88)⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),Z6572,(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,(R Z1815 u100 100),(R u127 Z3251 127),Z5143⟩,⟨⟨(R u79 Z745 79),(R Z6891 u70 70),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2130,Z3703,(R Z5504 u112 112)⟩,⟨⟨Z1130,(R Z7527 u88 88),Z1130,Z1130⟩,Z2344,Z4807,(R (R Z5863 u112 112) u120 120)⟩,⟨Z1418,Z2878,(R (R Z4966 u76 76) u90 90),(R Z6250 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6338 u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1506,Z2984,(R Z5006 u76 76)⟩,⟨⟨Z478,(R (R Z6724 u68 68) u70 70),Z478,Z478⟩,(R u36 Z1837 36),Z3324,Z5211⟩,⟨⟨(R u15 Z767 15),Z7100,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2153,Z3849,(R (R Z5569 u90 90) u120 120)⟩,⟨⟨Z1277,Z7645,Z1277,Z1277⟩,(R u63 (R u15 Z2421 15) 63),(R Z4855 u112 112),(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6416,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1606,(R u127 Z3062 127),(R Z5049 u76 76)⟩,⟨⟨(R u44 Z581 44),(R (R Z6797 u68 68) u88 88),(R u44 Z581 44),(R u44 Z581 44)⟩,Z1977,Z3510,(R Z5294 u112 112)⟩,⟨⟨Z949,Z7157,Z949,Z949⟩,Z2230,(R (R Z4737 u76 76) u90 90),(R Z5662 u126 126)⟩,⟨⟨Z1343,(R Z7715 u94 94),Z1343,Z1343⟩,(R u49 Z2597 49),(R (R Z4898 u112 112) u120 120),(R (R Z6060 u70 70) u94 94)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z6522 u94 94),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1712,(R u63 Z3127 63),(R Z5104 u90 90)⟩,⟨⟨Z691,(R (R Z6838 u68 68) u94 94),Z691,Z691⟩,(R u36 Z2048 36),Z3617,Z5457⟩,⟨⟨Z989,(R Z7494 u88 88),Z989,Z989⟩,(R u44 Z2255 44),(R Z4767 u126 126),(R (R Z5832 u112 112) u120 120)⟩,⟨⟨Z1403,Z7829,Z1403,Z1403⟩,(R (R (R Z2694 u100 100) u114 114) u120 120),(R Z4926 u76 76),Z6130⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u88 88),Z6590,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,(R u36 Z1821 36),(R u127 Z3255 127),(R Z5169 u120 120)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z6948 u70 70) u88 88) u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2136,Z3758,(R Z5510 u90 90)⟩,⟨⟨(R (R Z1179 u85 85) u88 88),(R Z7536 u88 88),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,Z2349,(R Z4812 u126 126),(R (R Z5869 u112 112) u120 120)⟩,⟨Z1429,Z2884,(R (R Z4973 u76 76) u90 90),Z6262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6294 u85 85) u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1446 u76 76) u90 90),(R u113 Z2943 113),(R (R (R Z4978 u76 76) u90 90) u126 126)⟩,⟨⟨(R u65 Z434 65),Z6620,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u44 (R u36 Z1826 36) 44),(R u127 Z3261 127),(R Z5175 u120 120)⟩,⟨⟨(R u79 Z754 79),(R (R Z6989 u70 70) u94 94),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2142,Z3765,(R Z5521 u90 90)⟩,⟨⟨Z1190,(R Z7549 u88 88),Z1190,Z1190⟩,Z2358,(R (R Z4822 u90 90) u112 112),(R Z5966 u68 68)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6358 u88 88) u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1516,(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z5029 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6738 u68 68),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u102 Z1901 102),Z3357,(R Z5222 u90 90)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z7121 u94 94),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,Z2170,Z3874,(R (R Z5582 u90 90) u112 112)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z7669,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u49 Z2511 49),(R Z4879 u112 112),(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z6450 u94 94),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,(R (R Z1653 u88 88) u94 94),(R u44 Z3091 44),(R (R Z5054 u76 76) u120 120)⟩,⟨⟨(R u79 Z647 79),(R Z6820 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2024,Z3536,(R (R Z5309 u112 112) u126 126)⟩,⟨⟨(R Z965 u81 81),(R Z7308 u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,(R u44 Z2243 44),(R (R Z4748 u76 76) u120 120),(R Z5735 u120 120)⟩,⟨⟨Z1392,Z7738,Z1392,Z1392⟩,(R u113 Z2624 113),(R Z4910 u76 76),(R Z6080 u70 70)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z6544,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1808,Z3196,(R (R Z5114 u90 90) u126 126)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6853 u68 68),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,Z2084,Z3641,(R Z5463 u126 126)⟩,⟨⟨Z1005,(R (R Z7512 u88 88) u94 94),Z1005,Z1005⟩,(R u44 (R u36 Z2260 36) 44),(R Z4780 u112 112),(R (R Z5847 u112 112) u120 120)⟩,⟨Z1408,(R u63 Z2814 63),(R (R Z4934 u76 76) u120 120),Z6156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6308 u85 85) u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1494 u85 85) u94 94),(R u113 Z2955 113),(R (R Z4987 u76 76) u112 112)⟩,⟨⟨(R u65 Z449 65),Z6660,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u36 Z1830 36),(R u63 Z3267 63),(R Z5184 u120 120)⟩,⟨⟨(R u15 Z760 15),(R Z7021 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2146,Z3829,(R Z5536 u90 90)⟩,⟨⟨Z1200,(R Z7581 u94 94),Z1200,Z1200⟩,Z2367,(R Z4834 u112 112),(R Z5980 u68 68)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6374 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z3045 127),(R (R Z5039 u76 76) u120 120)⟩,⟨⟨(R u79 Z550 79),(R Z6745 u68 68),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u118 (R u102 Z1956 102) 118),Z3380,Z5236⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z7130,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,Z2180,(R (R Z4108 u76 76) u112 112),Z5632⟩,⟨⟨Z1295,(R Z7690 u94 94),Z1295,Z1295⟩,(R u113 Z2531 113),(R Z4888 u126 126),(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z6468,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,(R u49 (R u1 Z1669 1) 49),Z3115,(R Z5070 u120 120)⟩,⟨⟨(R u79 Z658 79),(R Z6825 u68 68),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2029,Z3572,(R (R Z5427 u90 90) u112 112)⟩,⟨⟨Z970,Z7359,Z970,Z970⟩,(R u44 (R u36 Z2247 36) 44),Z4756,(R Z5743 u112 112)⟩,⟨⟨Z1396,Z7758,Z1396,Z1396⟩,(R u113 Z2635 113),(R (R Z4917 u76 76) u112 112),(R Z6100 u70 70)⟩⟩,⟨⟨⟨Z369,Z6560,Z369,Z369⟩,(R Z1812 u100 100),(R u127 Z3248 127),(R Z5135 u120 120)⟩,⟨⟨(R u79 Z742 79),(R (R Z6887 u70 70) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2113,Z3670,(R Z5495 u112 112)⟩,⟨⟨(R Z1046 u22 22),(R (R Z7521 u88 88) u94 94),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2300,Z4800,Z5855⟩,⟨Z1412,(R u127 Z2850 127),(R (R Z4962 u76 76) u112 112),(R Z6238 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z6318 u85 85),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,Z1501,Z2965,(R Z4995 u76 76)⟩,⟨⟨Z471,(R (R Z6713 u68 68) u70 70),Z471,Z471⟩,(R u36 Z1834 36),(R u127 Z3297 127),(R (R Z5189 u112 112) u126 126)⟩,⟨⟨(R u15 Z764 15),(R (R Z7084 u88 88) u94 94),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u44 Z2150 44),Z3845,(R (R Z5541 u90 90) u126 126)⟩,⟨⟨Z1259,(R Z7636 u94 94),Z1259,Z1259⟩,(R u102 Z2392 102),(R Z4848 u126 126),(R Z5990 u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6408 u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3056 127),(R Z5045 u76 76)⟩,⟨⟨(R u79 Z557 79),(R (R Z6794 u68 68) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u118 (R u102 Z1964 102) 118),Z3452,(R Z5265 u120 120)⟩,⟨⟨Z940,Z7136,Z940,Z940⟩,(R Z2184 u108 108),(R Z4733 u76 76),(R Z5650 u120 120)⟩,⟨⟨Z1304,(R Z7702 u94 94),Z1304,Z1304⟩,(R u49 Z2543 49),(R Z4894 u112 112),(R (R Z6044 u70 70) u85 85)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z6500 u94 94),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u113 (R u65 Z1695 65) 113),(R Z3121 u108 108),(R Z5099 u120 120)⟩,⟨⟨Z688,(R (R Z6832 u68 68) u94 94),Z688,Z688⟩,(R u36 Z2037 36),Z3604,(R Z5440 u120 120)⟩,⟨⟨Z980,(R Z7446 u85 85),Z980,Z980⟩,(R u44 Z2252 44),Z4763,(R (R Z5749 u112 112) u126 126)⟩,⟨⟨Z1400,Z7802,Z1400,Z1400⟩,Z2665,(R Z4922 u76 76),Z6120⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z6574,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,Z1817,(R u127 Z3252 127),(R Z5144 u112 112)⟩,⟨⟨(R u79 Z746 79),(R Z6894 u70 70),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2131,Z3742,(R Z5506 u120 120)⟩,⟨⟨Z1154,(R Z7528 u88 88),Z1154,Z1154⟩,Z2345,(R Z4809 u112 112),(R Z5864 u112 112)⟩,⟨Z1420,(R Z2880 u54 54),(R (R Z4967 u76 76) u90 90),(R Z6252 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6348 u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1507,Z2986,(R (R Z5008 u76 76) u112 112)⟩,⟨⟨Z483,(R (R Z6727 u68 68) u70 70),Z483,Z483⟩,(R u44 (R u36 Z1838 36) 44),Z3325,Z5215⟩,⟨⟨(R u15 Z768 15),Z7108,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2154,Z3854,(R (R Z5571 u90 90) u126 126)⟩,⟨⟨Z1280,Z7649,Z1280,Z1280⟩,(R u127 (R u79 Z2443 79) 127),(R Z4856 u120 120),(R Z5998 u68 68)⟩⟩,⟨⟨⟨Z162,Z6420,Z162,Z162⟩,Z1617,(R u127 Z3063 127),(R (R Z5050 u76 76) u126 126)⟩,⟨⟨(R u44 Z585 44),(R (R Z6799 u68 68) u88 88),(R u44 Z585 44),(R u44 Z585 44)⟩,Z1978,Z3517,(R Z5295 u120 120)⟩,⟨⟨Z951,Z7159,Z951,Z951⟩,(R Z2236 u108 108),(R Z4738 u76 76),(R Z5692 u126 126)⟩,⟨⟨Z1364,(R Z7717 u94 94),Z1364,Z1364⟩,(R u49 Z2598 49),(R Z4899 u112 112),(R Z6062 u70 70)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z6532 u94 94),(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1737 u38 38),(R u63 Z3128 63),(R Z5108 u90 90)⟩,⟨⟨Z694,(R Z6839 u68 68),Z694,Z694⟩,(R u36 Z2049 36),Z3618,Z5458⟩,⟨⟨Z995,(R (R Z7501 u88 88) u94 94),Z995,Z995⟩,(R u44 (R u36 Z2256 36) 44),Z4769,(R (R Z5836 u120 120) u126 126)⟩,⟨⟨Z1404,Z7831,Z1404,Z1404⟩,(R (R (R Z2696 u100 100) u114 114) u120 120),(R Z4929 u76 76),Z6132⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),Z6600,(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,(R u36 Z1822 36),(R u127 Z3257 127),(R Z5171 u126 126)⟩,⟨⟨(R u79 Z750 79),(R (R Z6955 u70 70) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u44 Z2137 44),Z3759,(R Z5515 u90 90)⟩,⟨⟨(R Z1180 u88 88),(R Z7539 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2351,(R Z4813 u90 90),(R (R (R Z5870 u112 112) u120 120) u126 126)⟩,⟨Z1438,(R Z2885 u54 54),(R (R Z4974 u76 76) u90 90),Z6278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6298 u85 85),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1447,(R u113 Z2946 113),(R Z4980 u76 76)⟩,⟨⟨(R u65 Z437 65),Z6640,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u44 (R u36 Z1827 36) 44),(R u127 Z3262 127),(R Z5177 u126 126)⟩,⟨⟨(R u79 Z755 79),(R Z6994 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2143,Z3773,(R Z5525 u90 90)⟩,⟨⟨Z1191,(R Z7551 u88 88),Z1191,Z1191⟩,Z2360,(R (R Z4823 u90 90) u120 120),(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z6360 u88 88) u94 94),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1519,(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z5036 u76 76)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6739 u68 68),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u102 Z1951 102),Z3372,(R Z5224 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7124 u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2171,Z3875,(R (R (R Z5583 u90 90) u112 112) u126 126)⟩,⟨⟨Z1289,Z7670,Z1289,Z1289⟩,(R u49 Z2515 49),(R Z4880 u120 120),(R Z6016 u68 68)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z6452 u94 94),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R (R Z1654 u88 88) u94 94),Z3099,Z5058⟩,⟨⟨(R u79 Z648 79),(R Z6821 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2025,Z3542,(R Z5310 u120 120)⟩,⟨⟨(R Z966 u81 81),(R Z7313 u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u44 (R u36 Z2244 36) 44),(R Z4749 u76 76),(R Z5737 u126 126)⟩,⟨⟨Z1393,Z7751,Z1393,Z1393⟩,(R u113 Z2632 113),(R Z4914 u76 76),(R Z6088 u70 70)⟩⟩,⟨⟨⟨Z353,Z6548,Z353,Z353⟩,Z1809,Z3200,Z5127⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z6865 u68 68),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,Z2107,Z3661,(R Z5490 u112 112)⟩,⟨⟨(R u82 Z1011 82),(R (R Z7515 u88 88) u94 94),(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u44 Z2261 44),(R Z4781 u120 120),(R Z5848 u112 112)⟩,⟨Z1409,(R u63 Z2815 63),(R Z4935 u76 76),Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6310 u85 85),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1495 u85 85) u94 94),(R u113 Z2956 113),(R (R Z4988 u76 76) u120 120)⟩,⟨⟨(R u65 Z452 65),Z6664,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u36 Z1831 36),(R u63 Z3272 63),(R Z5186 u126 126)⟩,⟨⟨(R u15 Z761 15),(R Z7031 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u44 Z2147 44),Z3830,(R (R Z5538 u90 90) u112 112)⟩,⟨⟨Z1201,Z7590,Z1201,Z1201⟩,(R Z2373 u38 38),(R Z4835 u120 120),(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6376 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3049 127),(R Z5040 u76 76)⟩,⟨⟨(R u79 Z551 79),(R Z6767 u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u118 (R u102 Z1958 102) 118),Z3392,Z5245⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),Z7131,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,Z2181,(R Z4116 u76 76),(R Z5634 u112 112)⟩,⟨⟨Z1298,(R Z7693 u94 94),Z1298,Z1298⟩,(R u113 Z2532 113),(R Z4890 u112 112),(R Z6032 u70 70)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z6492,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u49 (R u1 Z1675 1) 49),(R Z3118 u108 108),(R Z5088 u90 90)⟩,⟨⟨(R u79 Z660 79),(R Z6826 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2030,Z3581,(R (R Z5428 u90 90) u120 120)⟩,⟨⟨Z975,(R (R Z7399 u85 85) u88 88),Z975,Z975⟩,(R u44 Z2249 44),Z4757,(R Z5744 u120 120)⟩,⟨⟨Z1397,Z7765,Z1397,Z1397⟩,(R u113 Z2636 113),(R (R Z4918 u76 76) u120 120),Z6106⟩⟩,⟨⟨⟨Z372,Z6566,Z372,Z372⟩,(R Z1813 u100 100),(R u127 Z3249 127),(R Z5137 u126 126)⟩,⟨⟨(R u79 Z743 79),(R Z6889 u70 70),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2115,Z3686,(R Z5496 u120 120)⟩,⟨⟨(R Z1048 u22 22),(R Z7522 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2342,Z4801,(R Z5858 u112 112)⟩,⟨Z1413,(R u127 Z2852 127),(R (R Z4963 u76 76) u120 120),Z6242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6322 u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1503,Z2977,(R (R Z5001 u76 76) u126 126)⟩,⟨⟨Z472,(R (R Z6719 u68 68) u70 70),Z472,Z472⟩,(R u44 (R u36 Z1835 36) 44),(R (R (R Z3316 u112 112) u120 120) u126 126),(R (R Z5191 u120 120) u126 126)⟩,⟨⟨(R u15 Z765 15),(R Z7088 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u44 Z2151 44),Z3847,(R Z5566 u90 90)⟩,⟨⟨Z1273,(R Z7639 u94 94),Z1273,Z1273⟩,(R (R Z2397 u112 112) u126 126),Z4852,(R Z5992 u68 68)⟩⟩,⟨⟨⟨Z158,Z6410,Z158,Z158⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z3057 127),(R (R Z5046 u76 76) u126 126)⟩,⟨⟨Z579,(R (R (R Z6795 u68 68) u88 88) u94 94),Z579,Z579⟩,(R u118 (R u102 Z1967 102) 118),Z3498,Z5266⟩,⟨⟨Z941,Z7142,Z941,Z941⟩,(R Z2188 u108 108),(R Z4734 u76 76),Z5656⟩,⟨⟨Z1307,(R Z7712 u94 94),Z1307,Z1307⟩,(R u49 Z2544 49),(R Z4895 u120 120),(R (R Z6048 u70 70) u88 88)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z6504 u94 94),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u113 (R u65 Z1701 65) 113),(R Z3122 u108 108),(R Z5101 u126 126)⟩,⟨⟨Z689,(R (R Z6835 u68 68) u94 94),Z689,Z689⟩,Z2038,Z3613,Z5443⟩,⟨⟨Z987,(R Z7473 u85 85),Z987,Z987⟩,(R u44 (R u36 Z2253 36) 44),(R Z4764 u112 112),(R Z5750 u120 120)⟩,⟨⟨Z1401,Z7822,Z1401,Z1401⟩,(R u36 Z2666 36),(R (R Z4923 u76 76) u90 90),Z6124⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),Z6576,(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,(R u36 Z1819 36),(R u127 Z3253 127),(R Z5145 u120 120)⟩,⟨⟨(R u79 Z747 79),(R Z6898 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2134,Z3745,(R (R Z5507 u120 120) u126 126)⟩,⟨⟨(R (R Z1176 u85 85) u88 88),(R Z7530 u88 88),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,Z2347,(R Z4810 u120 120),(R (R Z5865 u112 112) u126 126)⟩,⟨Z1425,(R Z2882 u54 54),(R (R Z4968 u76 76) u90 90),Z6256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6350 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1510,Z2988,(R (R Z5009 u76 76) u120 120)⟩,⟨⟨Z492,(R (R Z6734 u68 68) u88 88),Z492,Z492⟩,(R Z1894 u38 38),Z3326,(R Z5218 u112 112)⟩,⟨⟨(R u79 Z786 79),Z7111,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2155,Z3861,(R (R Z5577 u90 90) u112 112)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z7657,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u127 (R u79 Z2446 79) 127),Z4857,(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6428,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1630,Z3071,(R (R (R Z5051 u76 76) u112 112) u120 120)⟩,⟨⟨(R u15 Z621 15),(R (R Z6803 u68 68) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2002,Z3519,(R Z5299 u112 112)⟩,⟨⟨Z952,Z7162,Z952,Z952⟩,(R Z2238 u108 108),(R Z4740 u76 76),(R (R Z5704 u112 112) u126 126)⟩,⟨⟨Z1369,(R Z7727 u94 94),Z1369,Z1369⟩,(R u113 Z2621 113),(R (R Z4900 u112 112) u126 126),(R Z6064 u70 70)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z6534,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u102 Z1756 102),(R u127 Z3162 127),(R Z5110 u90 90)⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z6841 u68 68),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,Z2050,Z3619,(R Z5460 u112 112)⟩,⟨⟨(R Z996 u18 18),(R Z7504 u88 88),(R Z996 u18 18),(R Z996 u18 18)⟩,(R u44 (R u36 Z2257 36) 44),(R Z4770 u90 90),(R Z5839 u112 112)⟩,⟨⟨Z1405,Z7839,Z1405,Z1405⟩,(R (R Z2697 u100 100) u114 114),(R Z4930 u76 76),Z6136⟩⟩,⟨⟨⟨(R u1 Z414 1),Z6608,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u44 (R u36 Z1823 36) 44),(R u127 Z3258 127),Z5172⟩,⟨⟨(R u79 Z751 79),(R Z6975 u70 70),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u44 Z2138 44),Z3761,(R (R Z5517 u90 90) u112 112)⟩,⟨⟨Z1187,(R Z7542 u88 88),Z1187,Z1187⟩,Z2352,(R Z4814 u90 90),(R (R Z5954 u68 68) u70 70)⟩,⟨(R (R Z1441 u76 76) u90 90),(R u49 Z2920 49),(R (R (R Z4975 u76 76) u90 90) u112 112),Z6284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6302 u85 85),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1452,(R u113 Z2947 113),(R Z4984 u76 76)⟩,⟨⟨(R u65 Z440 65),Z6642,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u36 Z1828 36),(R u127 Z3263 127),(R Z5179 u112 112)⟩,⟨⟨(R u79 Z757 79),(R Z6997 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2144,Z3823,(R (R Z5531 u90 90) u126 126)⟩,⟨⟨Z1192,(R Z7563 u88 88),Z1192,Z1192⟩,Z2361,(R (R Z4825 u90 90) u126 126),(R (R Z5970 u68 68) u85 85)⟩⟩,⟨⟨⟨Z88,(R Z6362 u88 88),Z88,Z88⟩,(R Z1526 u22 22),(R (R (R Z3017 u90 90) u114 114) u126 126),(R Z5037 u76 76)⟩,⟨⟨(R Z510 u90 90),(R Z6741 u68 68),(R Z510 u90 90),(R Z510 u90 90)⟩,(R u102 Z1952 102),Z3376,(R (R Z5231 u90 90) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7125 u94 94),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2172,Z3881,(R Z5605 u120 120)⟩,⟨⟨Z1291,Z7672,Z1291,Z1291⟩,(R u49 Z2518 49),(R Z4885 u112 112),(R Z6018 u68 68)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z6454,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,(R (R Z1656 u88 88) u94 94),Z3108,Z5062⟩,⟨⟨(R u79 Z656 79),(R Z6822 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2027,Z3553,(R Z5419 u90 90)⟩,⟨⟨(R Z967 u81 81),Z7340,(R Z967 u81 81),(R Z967 u81 81)⟩,(R u44 Z2245 44),Z4753,(R Z5739 u112 112)⟩,⟨⟨Z1394,Z7753,Z1394,Z1394⟩,(R u113 Z2633 113),(R Z4915 u76 76),(R Z6090 u70 70)⟩⟩,⟨⟨⟨Z365,Z6556,Z365,Z365⟩,Z1810,(R Z3201 u54 54),Z5133⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z6866 u68 68),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,Z2108,Z3666,(R Z5491 u120 120)⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R (R Z7518 u88 88) u94 94),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,(R u44 (R u36 Z2262 36) 44),Z4782,(R (R Z5849 u112 112) u126 126)⟩,⟨Z1410,(R u63 Z2826 63),(R Z4955 u76 76),Z6168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6312 u85 85),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1496 u94 94),(R u113 Z2958 113),(R Z4989 u76 76)⟩,⟨⟨Z455,Z6672,Z455,Z455⟩,(R u44 (R u36 Z1832 36) 44),(R u63 Z3273 63),(R (R Z5187 u112 112) u120 120)⟩,⟨⟨(R u15 Z762 15),(R (R Z7071 u85 85) u94 94),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u44 Z2148 44),Z3831,(R (R Z5539 u90 90) u120 120)⟩,⟨⟨Z1202,Z7617,Z1202,Z1202⟩,(R u102 Z2379 102),Z4836,(R (R Z5986 u68 68) u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6390 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3050 127),(R (R Z5041 u76 76) u126 126)⟩,⟨⟨(R u79 Z555 79),(R Z6769 u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u102 Z1961 102),Z3397,Z5261⟩,⟨⟨Z917,Z7133,Z917,Z917⟩,Z2182,(R Z4680 u112 112),(R Z5639 u112 112)⟩,⟨⟨Z1300,(R Z7694 u94 94),Z1300,Z1300⟩,(R u113 Z2537 113),(R Z4891 u120 120),(R Z6038 u70 70)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z6494 u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u49 (R u1 Z1678 1) 49),Z3119,Z5090⟩,⟨⟨Z669,(R (R Z6829 u68 68) u94 94),Z669,Z669⟩,(R u36 Z2035 36),Z3587,Z5431⟩,⟨⟨Z976,(R (R Z7407 u85 85) u88 88),Z976,Z976⟩,(R u44 (R u36 Z2250 36) 44),Z4761,(R (R Z5747 u112 112) u120 120)⟩,⟨⟨Z1398,Z7778,Z1398,Z1398⟩,Z2645,(R Z4919 u76 76),(R Z6114 u88 88)⟩⟩,⟨⟨⟨Z378,Z6568,Z378,Z378⟩,(R Z1814 u100 100),(R u127 Z3250 127),Z5141⟩,⟨⟨(R u79 Z744 79),(R (R Z6890 u70 70) u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2116,Z3697,(R (R Z5503 u112 112) u120 120)⟩,⟨⟨Z1129,(R Z7524 u88 88),Z1129,Z1129⟩,Z2343,Z4802,(R (R Z5859 u112 112) u126 126)⟩,⟨Z1414,(R (R Z2855 u117 117) u120 120),(R Z4964 u76 76),Z6248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6336 u85 85),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1504,Z2978,(R Z5005 u76 76)⟩,⟨⟨Z475,(R (R (R Z6720 u68 68) u70 70) u94 94),Z475,Z475⟩,(R u44 (R u36 Z1836 36) 44),Z3317,(R Z5208 u90 90)⟩,⟨⟨(R u15 Z766 15),(R Z7091 u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u44 Z2152 44),Z3848,(R (R Z5568 u90 90) u112 112)⟩,⟨⟨Z1274,Z7643,Z1274,Z1274⟩,(R u63 (R u15 Z2411 15) 63),Z4853,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6412,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z3061 127),(R (R Z5047 u76 76) u112 112)⟩,⟨⟨(R u44 Z580 44),(R (R Z6796 u68 68) u88 88),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u102 (R Z1972 u70 70) 102),Z3500,Z5292⟩,⟨⟨Z948,Z7154,Z948,Z948⟩,(R u44 Z2191 44),(R Z4736 u76 76),(R Z5660 u120 120)⟩,⟨⟨(R Z1310 u18 18),(R Z7714 u94 94),(R Z1310 u18 18),(R Z1310 u18 18)⟩,Z2594,(R Z4897 u126 126),(R Z6052 u70 70)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z6512 u94 94),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u113 (R u65 Z1705 65) 113),(R Z3123 u108 108),(R Z5103 u90 90)⟩,⟨⟨Z690,(R (R Z6836 u68 68) u94 94),Z690,Z690⟩,(R u36 Z2047 36),Z3616,(R Z5451 u120 120)⟩,⟨⟨Z988,(R Z7489 u88 88),Z988,Z988⟩,(R u44 Z2254 44),(R Z4765 u120 120),(R (R Z5751 u120 120) u126 126)⟩,⟨⟨Z1402,Z7827,Z1402,Z1402⟩,Z2682,(R Z4924 u76 76),(R Z6128 u94 94)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u88 88),Z6588,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,(R u44 (R u36 Z1820 36) 44),(R u127 Z3254 127),(R Z5147 u126 126)⟩,⟨⟨(R u79 Z748 79),(R (R Z6947 u70 70) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2135,Z3756,(R Z5509 u90 90)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R Z7532 u88 88),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,Z2348,Z4811,(R (R Z5867 u120 120) u126 126)⟩,⟨Z1427,(R Z2883 u54 54),(R (R Z4972 u76 76) u90 90),Z6260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6352 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1512,Z2991,(R Z5010 u76 76)⟩,⟨⟨Z503,(R Z6736 u68 68),Z503,Z503⟩,(R Z1896 u38 38),Z3327,(R Z5219 u120 120)⟩,⟨⟨(R u79 Z787 79),(R Z7118 u94 94),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2156,Z3866,(R (R Z5580 u90 90) u126 126)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z7660,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u127 (R u79 Z2447 79) 127),(R Z4858 u126 126),(R Z6002 u68 68)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6436,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1631,(R u44 Z3085 44),(R (R Z5052 u76 76) u112 112)⟩,⟨⟨(R u79 Z645 79),(R (R Z6818 u68 68) u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2009,Z3524,(R (R Z5307 u112 112) u120 120)⟩,⟨⟨Z960,Z7167,Z960,Z960⟩,(R Z2240 u108 108),(R Z4744 u76 76),(R (R Z5706 u120 120) u126 126)⟩,⟨⟨Z1389,(R Z7731 u94 94),Z1389,Z1389⟩,(R u113 Z2622 113),(R Z4901 u120 120),(R Z6066 u70 70)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z6536,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1762 u100 100) u114 114),(R u127 Z3163 127),(R (R Z5111 u90 90) u112 112)⟩,⟨⟨(R Z719 u70 70),(R Z6845 u68 68),(R Z719 u70 70),(R Z719 u70 70)⟩,(R u102 Z2060 102),Z3620,(R Z5461 u120 120)⟩,⟨⟨(R u82 Z998 82),(R Z7505 u88 88),(R u82 Z998 82),(R u82 Z998 82)⟩,(R u44 Z2258 44),Z4773,(R Z5843 u112 112)⟩,⟨Z1406,(R (R (R Z2699 u100 100) u114 114) u120 120),(R Z4931 u76 76),Z6140⟩⟩,⟨⟨⟨(R u1 Z415 1),Z6616,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u36 Z1824 36),(R u127 Z3259 127),Z5173⟩,⟨⟨(R u79 Z752 79),(R (R Z6982 u70 70) u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u44 Z2140 44),Z3762,(R (R Z5518 u90 90) u120 120)⟩,⟨⟨Z1188,(R Z7546 u88 88),Z1188,Z1188⟩,Z2354,(R Z4815 u90 90),(R (R Z5956 u68 68) u70 70)⟩,⟨(R (R Z1443 u76 76) u90 90),(R u49 Z2932 49),(R (R (R Z4976 u76 76) u90 90) u120 120),Z6290⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13451 ok13451)
