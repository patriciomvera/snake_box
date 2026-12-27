import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s33308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 107757508788284) (lf 57349)) (node (lf 10477894764999764770828) (lf 1135043456478969976) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441222253865320480) (lf 630578720997998600) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196226605860028456) (lf 8707601867903835865096) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342749829) (lf 9298023787849274884120) (lf 11342749829) (lf 11342749829)) (node (lf 1941707) (lf 1004393986301149204) (lf 1941707) (lf 1941707)) (node (lf 16040943823) (lf 8707664920497642422284) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3309933) (lf 3154255887) (lf 3154255887)) (node (lf 59927477723173) (lf 8043645199630836695080) (lf 59927477723173) (lf 59927477723173)) (node (lf 2007253) (lf 1062942977796333610) (lf 2007253) (lf 2007253)) (node (lf 16712130803) (lf 7231871364596804927524) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321931657349) (lf 1080953531236483100) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282290327) (lf 7822347328837284118582) (lf 12282290327) (lf 12282290327)) (node (lf 1892581) (lf 1062957271447494724) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 11408998442) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1138823) (lf 3408159) (lf 7453376426261984362564) (lf 1138823)) (node (lf 188431) (lf 94567664025616) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 1004410478170505224) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 9127460872) (lf 7315742763) (lf 7315742763))) (node (node (lf 11342585993) (lf 3293511) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707362447522) (lf 9297915703657241051164) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 1004418175557320724) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 7231862348601457147924) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9346855575561) (lf 3342709) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328850567594852390) (lf 9298239969427482083368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650887) (lf 655423) (lf 16577650887) (lf 16577650887)) (node (lf 1693423836756607080) (lf 127554355527716) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12282159239) (lf 963864889196724268) (lf 12282159239) (lf 12282159239)) (node (lf 1384601) (lf 131953878499386) (lf 1384601) (lf 1384601)) (node (lf 1876069) (lf 1004418179181199434) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 134152364916786) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483134469) (lf 3506473) (lf 9002956972751445442630) (lf 2483134469)) (node (lf 1826959) (lf 116557896908816) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 1099000913752653832) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722662957) (lf 9002893888271801679880) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476787339) (lf 3359063) (lf 11476787339) (lf 11476787339)) (node (lf 11342766217) (lf 9150449837458353291292) (lf 11342766217) (lf 11342766217)) (node (lf 63228026216531) (lf 1004413778584485924) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 9932603412) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662154376) (lf 3539325) (lf 87970662154376) (lf 87970662154376)) (node (lf 11289920815357025861650) (lf 8855301941074556616748) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12765696389844702937114) (lf 122607492530226) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8255266875) (lf 1044925280483409956) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893321) (lf 13087719478) (lf 10268893321) (lf 10268893321)) (node (lf 855786745484361882) (lf 116562057658446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15906676933) (lf 1099000918718709842) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 13288210502) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 6862963498122637312024) (lf 303139) (lf 303139)) (node (lf 58829174300683) (lf 1004411577950584844) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980484325) (lf 8560036924712169029644) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 3260771) (lf 9731940491) (lf 9731940491)) (node (lf 129205167038635) (lf 7822194198753371848744) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206034056095482002) (lf 91265841102886) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 7453367392674450538516) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161436819) (lf 837759151089598488) (lf 14161436819) (lf 14161436819)) (node (lf 16443138213) (lf 9298239971626505338924) (lf 16443138213) (lf 16443138213)) (node (lf 1826911) (lf 129757338239036) (lf 1826911) (lf 1826911)) (node (lf 70926889558077) (lf 129753513033766) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537361555) (lf 13826023502) (lf 10537361555) (lf 10537361555)) (node (lf 11658900736126696767532) (lf 136353804124246) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638257831) (lf 6272559592575707807752) (lf 15638257831) (lf 15638257831)) (node (lf 3440907) (lf 134156257230956) (lf 3440907) (lf 3440907))))) (node (node (node (node (lf 548869) (lf 3326229) (lf 909835981346619452) (lf 548869)) (node (lf 10537361557) (lf 6198808649475800924176) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 860277697908342792) (lf 565315) (lf 565315)) (node (lf 15638257833) (lf 747672308961034248) (lf 15638257833) (lf 15638257833))) (node (node (lf 22541666164743) (lf 3522881) (lf 22541666164743) (lf 22541666164743)) (node (lf 8412490009117514285188) (lf 8043735262827291246616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613965) (lf 14966489108) (lf 1613965) (lf 1613965)) (node (lf 16040714415) (lf 76971183144972) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3375473) (lf 5301985295) (lf 5301985295)) (node (lf 95119232770189) (lf 113260972589096) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416725) (lf 14966734898) (lf 16443416725) (lf 16443416725)) (node (lf 16577880247) (lf 8707610890496253411364) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295474325) (lf 1135014318951071772) (lf 14295474325) (lf 14295474325)) (node (lf 1499305) (lf 119858981978166) (lf 1499305) (lf 1499305)) (node (lf 1876131) (lf 909835982755938374) (lf 1876131) (lf 1876131)) (node (lf 974943) (lf 127554758180906) (lf 974943) (lf 974943)))) (node (node (node (lf 1204363) (lf 3522847) (lf 9002920942854914785348) (lf 1204363)) (node (lf 1319067) (lf 6863008529720864587792) (lf 1319067) (lf 1319067)) (node (lf 1613957) (lf 909832137216704520) (lf 1613957) (lf 1613957)) (node (lf 16040960235) (lf 134149546344456) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3244363) (lf 1006739467) (lf 1006739467)) (node (lf 1384489) (lf 8855211860285916020764) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 1099000914557960212) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541480) (lf 7231871355800711905300) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44531361882121) (lf 3424633) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971431) (lf 7822239236948668891180) (lf 131403384971431) (lf 131403384971431)) (node (lf 2040023) (lf 14094426194) (lf 2040023) (lf 2040023)) (node (lf 17249018101) (lf 891802890870947876) (lf 17249018101) (lf 17249018101))) (node (node (lf 1253401) (lf 1080958479508570156) (lf 1253401) (lf 1253401)) (node (lf 1116998272919339160) (lf 113262583201856) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 7047258149) (lf 1099000918181838922) (lf 7047258149) (lf 7047258149)) (node (lf 1958079) (lf 655420) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 8707908148962381332554) (lf 4630814725)) (node (lf 2214830097) (lf 131951059927056) (lf 2214830097) (lf 2214830097)) (node (lf 15637995717) (lf 1004392886252634124) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314407980) (lf 9003074032256896827400) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 15637749925) (lf 9150539909450900865052) (lf 15637749925) (lf 15637749925)) (node (lf 102158438020455122562727954) (lf 1044925280483532836) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 9932767252) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 116559775957036) (lf 12550824083) (lf 12550824083)) (node (lf 16846119115) (lf 1099000916571226162) (lf 16846119115) (lf 16846119115)) (node (lf 16980598971) (lf 9003074047650059616292) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780629) (lf 1135014320695902262) (lf 10805780629) (lf 10805780629)) (node (lf 9224227823600260169882) (lf 131955220676686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369543845) (lf 5460866824533992112136) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 13556645962) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 4764852231) (lf 4764852231)) (node (lf 1351843) (lf 9297933715856727310360) (lf 1351843) (lf 1351843)) (node (lf 12175328513094792527882) (lf 76972189941772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 3506535) (lf 86321394720901) (lf 86321394720901)) (node (lf 8633913991695816810658) (lf 9297933724652820332584) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158293) (lf 1044957720237375526) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980582645) (lf 9002902902068126203924) (lf 16980582645) (lf 16980582645))) (node (node (lf 46730922074131) (lf 756694358065217564) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443023509) (lf 102266258800686) (lf 16443023509) (lf 16443023509)) (node (lf 1827035) (lf 1004411581708681284) (lf 1827035) (lf 1827035)) (node (lf 14020102025499227619388) (lf 909818389160493094) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12550627475) (lf 14228676692) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 138553095848026) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 7453151213295266594824) (lf 16577781927) (lf 16577781927)) (node (lf 3260685) (lf 882803388868755506) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3490073) (lf 111056043720764) (lf 155659)) (node (lf 10805813389) (lf 7895909104260166680592) (lf 10805813389) (lf 10805813389)) (node (lf 1614019) (lf 860280996443275272) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 93467615510536) (lf 15638241449) (lf 15638241449))) (node (node (lf 9740061028098481635332) (lf 3227973) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811120682653817520134) (lf 117657945423896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 1004410478975811604) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 7748515293456293724172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 95119165653132) (lf 8855392010868080934952) (lf 95119165653132) (lf 95119165653132)) (node (lf 65426781003847) (lf 13154902084) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150697582724241866934) (lf 8560054952304818077732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 864783498371137576) (lf 3691192343) (lf 3691192343)) (node (lf 12953510041) (lf 105565599039546) (lf 12953510041) (lf 12953510041)) (node (lf 1892515) (lf 1044943972181205062) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 7453367404769078444074) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597587) (lf 3260709) (lf 1098986069003206724) (lf 1597587)) (node (lf 1826977) (lf 102264245534736) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 74773166686216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 882780298319200264) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3178833) (lf 2885804043) (lf 2885804043)) (node (lf 57727112224777) (lf 7822257242551085383708) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 12819136548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 93468420816916) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035389081661512728584) (lf 3539321) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1071961176664260774) (lf 7822257251347178405932) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1745049) (lf 15571083368) (lf 1745049) (lf 1745049)) (node (lf 2040053) (lf 1062939679261163556) (lf 2040053) (lf 2040053))) (node (node (lf 10330320810210796666888) (lf 1135001672419401772) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 67624059232307) (lf 119859653066816) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564549) (lf 129749620613200) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 16375513148) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3440943) (lf 9003074085033454960744) (lf 13221568645)) (node (lf 4362346513) (lf 6862891440528599253016) (lf 4362346513) (lf 4362346513)) (node (lf 15637995657) (lf 12818939916) (lf 15637995657) (lf 15637995657)) (node (lf 16175177963) (lf 6125057699778824273932) (lf 16175177963) (lf 16175177963))) (node (node (lf 24740957921293) (lf 3440987) (lf 24740957921293) (lf 24740957921293)) (node (lf 1400875) (lf 136349911810076) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 1004396186532397094) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306159701) (lf 134150351650836) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 734170311808974864) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 8855401020266358947884) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980336853) (lf 122609103093820) (lf 16980336853) (lf 16980336853)) (node (lf 16846250171) (lf 8707628905994274553894) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805780617) (lf 1080966176089964602) (lf 10805780617) (lf 10805780617)) (node (lf 33539064438813) (lf 117661971955796) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986815079) (lf 6567671468958578475016) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 14093533264) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (node (lf 1351717) (lf 7084387477402337886232) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 1044912086343999500) (lf 15772278987) (lf 15772278987)) (node (lf 7584210991) (lf 115458116829196) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611021453) (lf 3228009) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 100066832859176) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 11409285162) (lf 14295916741) (lf 14295916741)) (node (lf 16443547861) (lf 1062930883168305172) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981046451145187346) (lf 878301993364799516) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 65424633258023) (lf 117659421818926) (lf 65424633258023) (lf 65424633258023)) (node (lf 876645) (lf 107757508788287) (lf 876645) (lf 876645)) (node (lf 16980599021) (lf 7453367402570055188518) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698373275) (lf 14631329882) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 122606687084582) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 9002677715489687502856) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408145) (lf 8707755013380910923826) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 129749620490300) (lf 1138821)) (node (lf 778273) (lf 7084306408210998558736) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1004400582565707784) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 9127297032) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342520455) (lf 3162439) (lf 11342520455) (lf 11342520455)) (node (lf 127005338443943) (lf 6346436651858344083484) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197556295) (lf 1004413777510744084) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242064) (lf 1062926485121794060) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892706439) (lf 3195253) (lf 13892706439) (lf 13892706439)) (node (lf 1062944631225090188) (lf 119858042454056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248573974) (lf 14966898758) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515496) (lf 108862657576996) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893331) (lf 1134999476013858856) (lf 10268893331) (lf 10268893331)) (node (lf 16711606425) (lf 113262180548666) (lf 16711606425) (lf 16711606425)) (node (lf 1990851) (lf 1098987168514752575) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 107764085456946) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 8707908145663846449220) (lf 1409359877)) (node (lf 1826971) (lf 7896134284241535614992) (lf 1826971) (lf 1826971)) (node (lf 15503843527) (lf 1044909887320743944) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 1062924286098374664) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3162451) (lf 9597722763) (lf 9597722763)) (node (lf 1333122667058069512) (lf 9297996768450533867548) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1513271052884099088) (lf 1004410480049553444) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577896691) (lf 765693305882492948) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 3391869) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 9297996777246626889772) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 16376127604) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 9002893903664964468772) (lf 2056315) (lf 2056315))) (node (node (lf 1261025489527668744) (lf 864791194952532022) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 94905178124558541550600218) (lf 9298239982621621616704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443580645) (lf 1062964968028889170) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 115461874925636) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 10805780625) (lf 7084306412609045069848) (lf 10805780625) (lf 10805780625)) (node (lf 1908873) (lf 882782499154460684) (lf 1908873) (lf 1908873)) (node (lf 16175177957) (lf 738667310071709708) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652997286160605194) (lf 3318163) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102816082665643) (lf 6715389554328785485864) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056162730178) (lf 122606687060006) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316500) (lf 801722102901522452) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013723795) (lf 734172511369134104) (lf 12013723795) (lf 12013723795)) (node (lf 1466533) (lf 131952938975276) (lf 1466533) (lf 1466533)) (node (lf 2072789) (lf 122609640030268) (lf 2072789) (lf 2072789)) (node (lf 68727732084845) (lf 111061815083046) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378251) (lf 13087801408) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311917) (lf 138552693194836) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214782563847118569510) (lf 7453115184498247565320) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227913) (lf 127557442535506) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3277117) (lf 13355835527) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 9297996766251510611992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478159274122) (lf 1099000914021089292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 7231925394598193938444) (lf 16175194347) (lf 16175194347))) (node (node (lf 11611119757) (lf 3178861) (lf 11611119757) (lf 11611119757)) (node (lf 33538124898317) (lf 9297996775047603634216) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916693) (lf 909820589593149482) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 9003056024455457079316) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 927848736091652124) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437512784544503578646) (lf 138550143057966) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 942187) (lf 945863680263340100) (lf 942187) (lf 942187)) (node (lf 16980549869) (lf 8707773021182350671910) (lf 16980549869) (lf 16980549869))) (node (node (lf 33537051025429) (lf 16644333688) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441187619047702560) (lf 115461539487826) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13282196226605860044900) (lf 738665109706276872) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522833) (lf 8707809056576439468082) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 1044942872669356092) (lf 90117)) (node (lf 10478020867438799962132) (lf 5756068777307456864272) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 17248559265) (lf 1004379691844468744) (lf 17248559265) (lf 17248559265)) (node (lf 136905372803303) (lf 9002749773083725561864) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 15369314469) (lf 7822347312344609701912) (lf 15369314469) (lf 15369314469)) (node (lf 1663117) (lf 1004396185324437524) (lf 1663117) (lf 1663117)) (node (lf 16040943791) (lf 882782497342455820) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3342701) (lf 5301739535) (lf 5301739535)) (node (lf 59926403915789) (lf 105564391079976) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745045) (lf 1062972119015325738) (lf 1745045) (lf 1745045)) (node (lf 16712130791) (lf 7305658340891777351716) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537345173) (lf 1080971123422527516) (lf 10537345173) (lf 10537345173)) (node (lf 16577388711) (lf 116560447045686) (lf 16577388711) (lf 16577388711)) (node (lf 1925349) (lf 1062972120760156228) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 107763548586026) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1204359) (lf 3440927) (lf 9002902928456405270596) (lf 1204359)) (node (lf 778263) (lf 6862972500923845558288) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 891817738707189768) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255266891) (lf 115457848393736) (lf 8255266891) (lf 8255266891))) (node (node (lf 11342651529) (lf 3342663) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 7822194192156302082076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 1044916484390510612) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 7748371182666264117268) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898509) (lf 3252619) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328850567594852366) (lf 7822203208151649861676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430036119) (lf 1564752) (lf 14430036119) (lf 14430036119)) (node (lf 16712130805) (lf 129753378816036) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642887) (lf 981879287706239020) (lf 14429642887) (lf 14429642887)) (node (lf 2039977) (lf 138550948364346) (lf 2039977) (lf 2039977)) (node (lf 7315726437) (lf 1044946171204460618) (lf 7315726437) (lf 7315726437)) (node (lf 2023647) (lf 13153894460) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630618117) (lf 3522857) (lf 8707908146763358076998) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 9150539902853831098384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 666609717040283660) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 1044909887320621064) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3408215) (lf 13624270987) (lf 13624270987)) (node (lf 15637749927) (lf 9298023790048298139676) (lf 15637749927) (lf 15637749927)) (node (lf 63228026183699) (lf 122606553006116) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 107762072190996) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 9150449846254446313516) (lf 12550856883) (lf 12550856883)) (node (lf 14698569931) (lf 1004418177570586674) (lf 14698569931) (lf 14698569931)) (node (lf 8255135803) (lf 9002956954059747770404) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253527) (lf 1080971125167358006) (lf 1253527) (lf 1253527)) (node (lf 1126004372998078634) (lf 9150539936938691559502) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676901) (lf 1062977068226936936) (lf 15906676901) (lf 15906676901)) (node (lf 17248952513) (lf 127556637229126) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 7084324427007554584600) (lf 319523) (lf 319523)) (node (lf 58829979607051) (lf 909832137485139980) (lf 58829979607051) (lf 58829979607051)) (node (lf 15906676909) (lf 93467883945996) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049483) (lf 3309923) (lf 95118293049483) (lf 95118293049483)) (node (lf 102816082649227) (lf 94569274638376) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 122606687223846) (lf 1744981) (lf 1744981)) (node (lf 16980549875) (lf 882786896194338836) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1351829) (lf 9298276000423524368428) (lf 1351829) (lf 1351829)) (node (lf 778331) (lf 134155384815676) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 134151559610406) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 1080977167783411747) (lf 10537361547) (lf 10537361547)) (node (lf 11658900734477227884572) (lf 138552827412566) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047)) (node (lf 3457291) (lf 882803388063383602) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 90119) (lf 3375385) (lf 108857020432444) (lf 90119)) (node (lf 10537361549) (lf 6862891436130552741904) (lf 10537361549) (lf 10537361549)) (node (lf 581699) (lf 738665112055087112) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 7231871349203642138632) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 22541666230281) (lf 3547567) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 801722103908155412) (lf 15906414733) (lf 15906414733)) (node (lf 8855513644349823500462) (lf 1044912086343712780) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 3408241) (lf 9731956875) (lf 9731956875)) (node (lf 130303739125925) (lf 9150512894450206359592) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295802005) (lf 516156) (lf 14295802005) (lf 14295802005)) (node (lf 16577781975) (lf 9002758795676143108132) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408773) (lf 774711505823563816) (lf 14295408773) (lf 14295408773)) (node (lf 1499289) (lf 131953610063926) (lf 1499289) (lf 1499289)) (node (lf 1925351) (lf 108858027147334) (lf 1925351) (lf 1925351)) (node (lf 909407) (lf 129753781469226) (lf 909407) (lf 909407)))) (node (node (node (lf 1335435) (lf 3178789) (lf 945863679390908484) (lf 1335435)) (node (lf 1319063) (lf 7822239221555506102288) (lf 1319063) (lf 1319063)) (node (lf 15369674949) (lf 909801897895477256) (lf 15369674949) (lf 15369674949)) (node (lf 16846266603) (lf 801715504489578504) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812045835) (lf 3293515) (lf 1812045835) (lf 1812045835)) (node (lf 22542605918217) (lf 9150359765465805717532) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 1004393987374891044) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663525096) (lf 7453232284685629177876) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44532435656713) (lf 3449251) (lf 44532435656713) (lf 44532435656713)) (node (lf 131403384971407) (lf 7896026213243641315372) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761433) (lf 14966997074) (lf 1761433) (lf 1761433)) (node (lf 17249018101) (lf 909817289648865316) (lf 17249018101) (lf 17249018101))) (node (node (lf 13745439023113) (lf 1116987276527599660) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 116561118134336) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 122609640030288) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 14093533244) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 1098993765584617552) (lf 9463472261)) (node (lf 4362346525) (lf 136349106503696) (lf 4362346525) (lf 4362346525)) (node (lf 13356277897) (lf 1004393985764278284) (lf 13356277897) (lf 13356277897)) (node (lf 13429788191944845590572) (lf 6051198665889813790732) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3539287) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 9298113862040845713436) (lf 128104447385737) (lf 128104447385737)) (node (lf 102158438020456222074355730) (lf 1062939679261450276) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 115458653700116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 16308986035) (lf 8855392013067104190508) (lf 16308986035) (lf 16308986035)) (node (lf 14698504347) (lf 107758515421244) (lf 14698504347) (lf 14698504347)) (node (lf 16846315739) (lf 93469628776486) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876937) (lf 864793393975787578) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026797) (lf 136353267253326) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003074085041038983332) (lf 6051162634893771505672) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3219847) (lf 127556905664586) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 4764917767) (lf 4764917767)) (node (lf 1368227) (lf 95667712540696) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 122604942393356) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211051) (lf 108861046964236) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940485) (lf 3539303) (lf 9731940485) (lf 9731940485)) (node (lf 8633859947400709554314) (lf 7822203205952626606120) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135043605) (lf 1062972118746890278) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 909808493958610964) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944596496389) (lf 878294296783290396) (lf 15944596496389) (lf 15944596496389)) (node (lf 134152365310100) (lf 105564793733166) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827031) (lf 909834889686761540) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227553852) (lf 91264834306086) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14698111123) (lf 14362632278) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 136355548954736) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 7748299118475156291592) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 7748515314347014651954) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3522841) (lf 1044946171204288572) (lf 548875)) (node (lf 10537312397) (lf 85771570872336) (lf 10537312397) (lf 10537312397)) (node (lf 1630403) (lf 1004396184519131144) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 7231889363602151653384) (lf 16712081641) (lf 16712081641))) (node (node (lf 9740061028098951421958) (lf 3260741) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88859811120685952352403462) (lf 119856968712216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523139655) (lf 891794096455729172) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 8560172032700990390284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 3506545) (lf 11745222795) (lf 11745222795)) (node (lf 129753983303844) (lf 9150539916047970631720) (lf 129753983303844) (lf 129753983303844)) (node (lf 47834326425623) (lf 13154115652) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 97867541135396) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 981877088682983464) (lf 5838675991) (lf 5838675991)) (node (lf 16711688375) (lf 8855301948771138011194) (lf 16711688375) (lf 16711688375)) (node (lf 1990891) (lf 1062958376529264710) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 882798990822244394) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8560235113882099269700) (lf 7158066364012550996100)) (node (lf 1269911) (lf 9297996761853464100880) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 122604673957896) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 891787497708158984) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 3211601) (lf 5033385995) (lf 5033385995)) (node (lf 1333088032240467976) (lf 102265050841116) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 62127843434513) (lf 11006631972) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 7231889370199221420052) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 102266124582956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2039961) (lf 15839256684) (lf 2039961) (lf 2039961)) (node (lf 17249018089) (lf 7748515306650433257508) (lf 17249018089) (lf 17249018089))) (node (node (lf 1261025489527685140) (lf 11678277678) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 32439015923739) (lf 131954281152576) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564517) (lf 129757338239056) (lf 7852564517) (lf 7852564517)) (node (lf 8658067521) (lf 108864805060676) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 10000375941) (lf 10000375941)) (node (lf 10805813401) (lf 7084252369413516525592) (lf 10805813401) (lf 10805813401)) (node (lf 1908933) (lf 9396019212) (lf 1908933) (lf 1908933)) (node (lf 16980484331) (lf 90169349013516) (lf 16980484331) (lf 16980484331))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 138548935098396) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953375891) (lf 12819152934) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867109) (lf 7231925398996240449556) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 837759150552727568) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 9298122878036193493036) (lf 133602945163411) (lf 133602945163411)) (node (lf 2072795) (lf 6375997500) (lf 2072795) (lf 2072795)) (node (lf 16846119099) (lf 11140562982) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319065) (lf 1116994973108994106) (lf 1319065) (lf 1319065)) (node (lf 68723570860077) (lf 119860995244116) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274567) (lf 630578718649188360) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 15570108496) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 24741763391493) (lf 7822257240352062128152) (lf 24741763391493) (lf 24741763391493)) (node (lf 13893197963) (lf 1062954524816015372) (lf 13893197963) (lf 13893197963)) (node (lf 7449960527) (lf 127552744914956) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293049477) (lf 3309929) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538124898341) (lf 7084387486198430908456) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416787) (lf 14966669354) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040563618513108) (lf 1098959680724140052) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981044251920580612) (lf 837759151358033948) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424633258007) (lf 119858445107246) (lf 65424633258007) (lf 65424633258007)) (node (lf 827459) (lf 107764957970500) (lf 827459) (lf 827459)) (node (lf 141304224719085) (lf 7748515307749944885286) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 16107044899) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564855) (lf 1826879) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 6125057697579801018376) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440913) (lf 909824986633027634) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 1098993765584617532) (lf 1204357)) (node (lf 221207) (lf 7822176171160722800656) (lf 221207) (lf 221207)) (node (lf 1459221260487139394) (lf 122604673794056) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925227) (lf 107761266884616) (lf 1925227) (lf 1925227))) (node (node (lf 9731907717) (lf 3211591) (lf 9731907717) (lf 9731907717)) (node (lf 100617059360903) (lf 6862945485923151052828) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 81370236452884) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323209296) (lf 9002956940865608237068) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892968591) (lf 3228021) (lf 13892968591) (lf 13892968591)) (node (lf 129753983254668) (lf 131952670539816) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430134471) (lf 13557555274) (lf 14430134471) (lf 14430134471)) (node (lf 1693423836756623476) (lf 111061680865316) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10268893319) (lf 819749701120606252) (lf 10268893319) (lf 10268893319)) (node (lf 1581225) (lf 116560715481146) (lf 1581225) (lf 1581225)) (node (lf 1990819) (lf 1099000917913403462) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 11946033202) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 9003056050843736145988) (lf 2483101701)) (node (lf 1237135) (lf 8043708236831480463376) (lf 1237135) (lf 1237135)) (node (lf 13893165191) (lf 1062954524547579912) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 7748515291257270468616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3227987) (lf 10403029131) (lf 10403029131)) (node (lf 11342766245) (lf 7822284264148849655836) (lf 11342766245) (lf 11342766245)) (node (lf 184725470322704) (lf 891802892548751396) (lf 184725470322704) (lf 184725470322704)) (node (lf 16846332147) (lf 7748398204264028389396) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724123619464) (lf 3416479) (lf 79724123619464) (lf 79724123619464)) (node (lf 11289668611578869858322) (lf 7822284272944942678060) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12765696389844703002698) (lf 16375513183) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8389615707) (lf 8707755005684329529380) (lf 8389615707) (lf 8389615707))) (node (node (lf 84122774184073) (lf 927848737836482614) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124557991190806554) (lf 9298276011418640646208) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638241477) (lf 1062972121699680338) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 127556503011396) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 13221666949) (lf 13221666949)) (node (lf 12953329817) (lf 7600815246673852039192) (lf 12953329817) (lf 12953329817)) (node (lf 127556637982856) (lf 1004410478438940684) (lf 127556637982856) (lf 127556637982856)) (node (lf 16980517101) (lf 8560027917512914272268) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218878664843) (lf 6862963506918730334248) (lf 96218878664843) (lf 96218878664843)) (node (lf 8043744303020015894674) (lf 1004410480183771174) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 8560090972305744085012) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161207443) (lf 774708756306296856) (lf 14161207443) (lf 14161207443)) (node (lf 1466517) (lf 136350985551916) (lf 1466517) (lf 1466517)) (node (lf 1745053) (lf 127550328922172) (lf 1745053) (lf 1745053)) (node (lf 68727732084797) (lf 11140726822) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3959660571) (lf 1135012670153392192) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 9150666041026793046100) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 630578719991365640) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 134154512400466) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3326269) (lf 11208417415) (lf 11208417415)) (node (lf 10773348921001831055364) (lf 7896071238244798824472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663173) (lf 738671709124853780) (lf 1663173) (lf 1663173)) (node (lf 16175194343) (lf 7305712370893166362636) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 3195245) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59927477723179) (lf 7600923341861002149928) (lf 59927477723179) (lf 59927477723179)) (node (lf 134704470319301) (lf 1004413778987139114) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147447) (lf 6272640672762163413028) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 981874339434151964) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503480342) (lf 102266795671606) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 876611) (lf 1004418178778546244) (lf 876611) (lf 876611)) (node (lf 1153060609606975724) (lf 1044926379995037734) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537319477269) (lf 16644595832) (lf 33537319477269) (lf 33537319477269)) (node (lf 1441222253865320508) (lf 127556167467103) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13282160193960349040680) (lf 7231862342004387381256) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424531) (lf 8707908135768241799218) (lf 3424531) (lf 3424531)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 1062957271447273532) (lf 155653)) (node (lf 10478020867438799962124) (lf 6198790635077291409424) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 140750441922720) (lf 666607518017028104) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175145191) (lf 6272640657369000624136) (lf 16175145191) (lf 16175145191))) (node (node (lf 13745036271623) (lf 3473729) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611185285) (lf 113259898847256) (lf 11611185285) (lf 11611185285)) (node (lf 15906463885) (lf 12819005460) (lf 15906463885) (lf 15906463885)) (node (lf 16040911055) (lf 891789696731414540) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 3211631) (lf 5301723147) (lf 5301723147)) (node (lf 59927477723149) (lf 9298023796645367906344) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416773) (lf 1099000916034355242) (lf 16443416773) (lf 16443416773)) (node (lf 16712130775) (lf 7453232293481722200100) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876933) (lf 1116982328255512604) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 8855392018564662329398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 1098986074036666436) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 11409162282) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335431) (lf 3473695) (lf 909834882237677636) (lf 1335431)) (node (lf 778255) (lf 7822203192758487072784) (lf 778255) (lf 778255)) (node (lf 1745093) (lf 891787499385962504) (lf 1745093) (lf 1745093)) (node (lf 7181262891) (lf 127552476479496) (lf 7181262891) (lf 7181262891))) (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 7895981168451274506268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717199) (lf 1062930883168428052) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507124990184) (lf 9002749779680795328532) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44531361898505) (lf 3375481) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328850567594819598) (lf 95669054717996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 778320) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130793) (lf 134151425392676) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429905047) (lf 11544059948) (lf 14429905047) (lf 14429905047)) (node (lf 2039961) (lf 9298239979323086733370) (lf 2039961) (lf 2039961)) (node (lf 7852597349) (lf 1062960575552520266) (lf 7852597349) (lf 7852597349)) (node (lf 2023615) (lf 13288128572) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 1044946171204337738) (lf 2483200005)) (node (lf 1318945) (lf 117657408552976) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1004384090159480844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 9002956938666584981512) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3424599) (lf 11476885643) (lf 11476885643)) (node (lf 128104447402121) (lf 113260167282716) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020456222141603906) (lf 945846088077295652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 108861583835156) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 9298023798844391161900) (lf 12282388627) (lf 12282388627)) (node (lf 16846119123) (lf 1062947375842844722) (lf 16846119123) (lf 16846119123)) (node (lf 16980599027) (lf 8707908128071660404772) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954912905) (lf 1116999922186387510) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 117661569302606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 1062977062656868447) (lf 16443547845) (lf 16443547845)) (node (lf 1157563659344281792) (lf 129755660517446) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 2617319431) (lf 2617319431)) (node (lf 352291) (lf 94568200896536) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 909804096918732812) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484269) (lf 97865930522636) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537246859) (lf 3342691) (lf 10537246859) (lf 10537246859)) (node (lf 129205167055019) (lf 8855211866882985787432) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 1004418176765280294) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662549) (lf 8560172037099036901396) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 2007205) (lf 100067235512366) (lf 2007205) (lf 2007205)) (node (lf 778327) (lf 891820491177246788) (lf 778327) (lf 778327)) (node (lf 14020102025499227619436) (lf 8707664934791293583398) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12550643867) (lf 14228414548) (lf 12550643867) (lf 12550643867)) (node (lf 11658900736126696652828) (lf 131956025983066) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16040911015) (lf 6567707497755597504520) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 97861904072754) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 1044943972181000252) (lf 155655)) (node (lf 88521223348365) (lf 7084252365015470014480) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 1004392885984198664) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 747672310303211528) (lf 16175145189) (lf 16175145189))) (node (node (lf 9739988966106397196292) (lf 3178821) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239724216359) (lf 8855392002071987912728) (lf 30239724216359) (lf 30239724216359)) (node (lf 1941645) (lf 1004400583371014164) (lf 1941645) (lf 1941645)) (node (lf 1974385) (lf 1062926485121630220) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3441009) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125901) (lf 7896161319033439420456) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443416725) (lf 1564732) (lf 16443416725) (lf 16443416725)) (node (lf 16577781943) (lf 93469494558756) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822122132367603810436) (lf 819747502097350696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2039991) (lf 138550679928886) (lf 2039991) (lf 2039991)) (node (lf 1990887) (lf 945864779774967878) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 134151828045866) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1044942872669454404) (lf 1597579)) (node (lf 1319055) (lf 100065222246416) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1004413776705437704) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 7453286321284087955464) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3457359) (lf 2885787659) (lf 2885787659)) (node (lf 57727112241189) (lf 95667980976156) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 1004396186398179364) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 7748380189865518874644) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 3473785) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 131403384938639) (lf 100067101294636) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868569) (lf 15570821224) (lf 16711868569) (lf 16711868569)) (node (lf 16712114409) (lf 90165322678308) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143619751945) (lf 1135001672419213347) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064487979) (lf 9298113881832055013440) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 127550328922192) (lf 7315693637) (lf 7315693637)) (node (lf 2105473) (lf 15570108476) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 1062977062656868432) (lf 10000343173)) (node (lf 2214797329) (lf 138548129792016) (lf 2214797329) (lf 2214797329)) (node (lf 1908935) (lf 860280996711710732) (lf 1908935) (lf 1908935)) (node (lf 13429788193594314358828) (lf 81373255860236) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 15637749897) (lf 117658213859356) (lf 15637749897) (lf 15637749897)) (node (lf 133605361361107) (lf 1062972118612672548) (lf 133605361361107) (lf 133605361361107)) (node (lf 2007157) (lf 127553281785876) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 16308920467) (lf 9298113870836938735660) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956382669815962) (lf 122608700391484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 765703200144965670) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876937) (lf 12483584058) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026781) (lf 138552290541646) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 6124949611188743929864) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 129755928952906) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 7084369463003828371480) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 945832893937762316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 111060070252556) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293082253) (lf 3178857) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913990596238000266) (lf 95668786282536) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531287650685304852) (lf 1099000915765919782) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549861) (lf 7748542319452104507412) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 774708756574732316) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 113261375242286) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 909834883244310596) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 1044926379994873894) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 14362894422) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 138554572243056) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 8559955857719852957704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 8560172053591711318066) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 1062960569982206012) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 8855139796094808195088) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 12818907144) (lf 1663171) (lf 1663171)) (node (lf 16175145129) (lf 8560054936911655288840) (lf 16175145129) (lf 16175145129))) (node (node (lf 9740061028098951421956) (lf 3293509) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 100617059377319) (lf 131951596797976) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028331806795) (lf 1004411578487455764) (lf 61028331806795) (lf 61028331806795)) (node (lf 70926084186193) (lf 8707745985290935238668) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 1062944631225090188) (lf 9298113868637915480104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248672326) (lf 14966882372) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393833) (lf 11006345252) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175943) (lf 11275624488) (lf 3691175943) (lf 3691175943)) (node (lf 12282306713) (lf 9150449853951027707962) (lf 12282306713) (lf 12282306713)) (node (lf 1925315) (lf 1062958370959122502) (lf 1925315) (lf 1925315)) (node (lf 2105567) (lf 9002956957358282653738) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3326245) (lf 8707809066472044118084) (lf 1089541)) (node (lf 1269903) (lf 105562780467216) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 945830694914506760) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 74772159889416) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3244369) (lf 5033517067) (lf 5033517067)) (node (lf 1333122667058085924) (lf 8855274910680699322396) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 184725470322766) (lf 14966620196) (lf 184725470322766) (lf 184725470322766)) (node (lf 7852679219) (lf 7305676346494193844244) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 3219847) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176664227982) (lf 8855274919476792344620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136353804877976) (lf 15838576735) (lf 136353804877976) (lf 136353804877976)) (node (lf 2105593) (lf 8560172045895129923620) (lf 2105593) (lf 2105593))) (node (node (lf 1261021641035644936) (lf 13087653934) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 67623924949035) (lf 136352327729216) (lf 67623924949035) (lf 67623924949035)) (node (lf 6778560549) (lf 134155384815696) (lf 6778560549) (lf 6778560549)) (node (lf 8658034801) (lf 111063828348996) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074117765) (lf 3522863) (lf 11074117765) (lf 11074117765)) (node (lf 10805813393) (lf 85772107743256) (lf 10805813393) (lf 10805813393)) (node (lf 1613961) (lf 14966423564) (lf 1613961) (lf 1613961)) (node (lf 15906726061) (lf 738667308729532428) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887580933094851559428) (lf 3490139) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 58827026554891) (lf 9298239962830412316700) (lf 58827026554891) (lf 58827026554891)) (node (lf 133605092909203) (lf 14966636582) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 7305712375291212873748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 10939924496) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 8855419034664868462636) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794205) (lf 14965932092) (lf 1794205) (lf 1794205)) (node (lf 9298289549712696230074) (lf 107763280150566) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1253513) (lf 1135009371618508858) (lf 1253513) (lf 1253513)) (node (lf 68723570860061) (lf 131955623329876) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 7231754255613330292744) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 15838576720) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 13355786375) (lf 13355786375)) (node (lf 10773096719422698307588) (lf 102264782405656) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15772377291) (lf 1062926485121916940) (lf 15772377291) (lf 15772377291)) (node (lf 7449731119) (lf 129751768203276) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246853) (lf 3342697) (lf 10537246853) (lf 10537246853)) (node (lf 24741897609229) (lf 8043618178033072422952) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 1004400584847409194) (lf 14295916693) (lf 14295916693)) (node (lf 8121147507) (lf 8560235087493820203028) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182981046450943836164) (lf 864780749122306076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 131953073193006) (lf 65424633159703) (lf 65424633159703)) (node (lf 876647) (lf 107758515519556) (lf 876647) (lf 876647)) (node (lf 17249050869) (lf 8707745999584586399782) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 14965792828) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 6272631650169745866760) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457297) (lf 8560199075189475590194) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1062977062656868412) (lf 1335429)) (node (lf 221199) (lf 92368640737296) (lf 221199) (lf 221199)) (node (lf 1459212463387459588) (lf 882810539452432392) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520453) (lf 3227975) (lf 11342520453) (lf 11342520453)) (node (lf 127005875364007) (lf 7084306414808068325404) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197523471) (lf 122605479264276) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192107241) (lf 6125057704176870785044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 136350717116456) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 13556768842) (lf 16577650899) (lf 16577650899)) (node (lf 1693419988264583272) (lf 11006509092) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12282159251) (lf 837764099630121004) (lf 12282159251) (lf 12282159251)) (node (lf 1581209) (lf 9298113878533520130106) (lf 1581209) (lf 1581209)) (node (lf 1597603) (lf 122609103142986) (lf 1597603) (lf 1597603)) (node (lf 2056415) (lf 127555295051826) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 9003074065242245660740) (lf 4630585349)) (node (lf 1826967) (lf 113259361976336) (lf 1826967) (lf 1826967)) (node (lf 15503909063) (lf 1062924286098661384) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3277139) (lf 11476770955) (lf 11476770955)) (node (lf 92919941079177) (lf 105563585773596) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 1004411579561197604) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8560054943508725055508) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170764) (lf 3441021) (lf 87970662170764) (lf 87970662170764)) (node (lf 11289920815357227327522) (lf 7896071249239915102252) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12765570287405265141786) (lf 16376389748) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8389615675) (lf 8560199067492894195748) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893333) (lf 981884785264377910) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 7896161339924160348238) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241445) (lf 1098993765584617535) (lf 15638241445) (lf 15638241445)) (node (lf 17249050865) (lf 129755526299716) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 13221798021) (lf 13221798021)) (node (lf 12953329809) (lf 7822176175558769311768) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 891817738975625228) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 91268860657676) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652997286160605188) (lf 3162467) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 129204361732267) (lf 7084324435803647606824) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929188018558074372242) (lf 1004411579695415334) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 1062930883168141332) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013756563) (lf 878296495538143256) (lf 12013756563) (lf 12013756563)) (node (lf 2007219) (lf 138550008840236) (lf 2007219) (lf 2007219)) (node (lf 2072733) (lf 129749620351036) (lf 2072733) (lf 2072733)) (node (lf 68727732019261) (lf 115459861659686) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107144219) (lf 954876376337989667) (lf 6107144219) (lf 6107144219)) (node (lf 68723570745373) (lf 119861129461846) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 8559919828922833928200) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 129757942218856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 8043645190834743672856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906463941) (lf 1004392886789505044) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 7453286323483111211020) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 7822284270745919422504) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 1004418177033715754) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 91270471270436) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 10940022812) (lf 10537312403) (lf 10537312403)) (node (lf 12282388647) (lf 8855274924974350483510) (lf 12282388647) (lf 12282388647)) (node (lf 876579) (lf 1044942872669356095) (lf 876579) (lf 876579)) (node (lf 1056887) (lf 9002956955159259398182) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 16912769148) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 129755190755423) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 7453223270889304653832) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490067) (lf 891820483057057852) (lf 3490067) (lf 3490067)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 1098986069003108412) (lf 286725)) (node (lf 86322065875085) (lf 83572547584016) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1004384089891045384) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 91268592222216) (lf 16712016103) (lf 16712016103))) (node (node (lf 22541129293831) (lf 3506497) (lf 22541129293831) (lf 22541129293831)) (node (lf 15369347237) (lf 7896161310237346398232) (lf 15369347237) (lf 15369347237)) (node (lf 1941701) (lf 9932890132) (lf 1941701) (lf 1941701)) (node (lf 16040911023) (lf 909804095509331980) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723143) (lf 3285391) (lf 5301723143) (lf 5301723143)) (node (lf 11068532865973856059404) (lf 7896134297435675148328) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295802005) (lf 12819251250) (lf 14295802005) (lf 14295802005)) (node (lf 16577880279) (lf 747687703466000420) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 10537312389) (lf 10537312389)) (node (lf 1581239) (lf 117659958689846) (lf 1581239) (lf 1581239)) (node (lf 1876163) (lf 1099000917779185732) (lf 1876163) (lf 1876163)) (node (lf 974959) (lf 115460130095146) (lf 974959) (lf 974959)))) (node (node (node (lf 1597575) (lf 3490079) (lf 8560199085085080240196) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 95667175669776) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1876165) (lf 1004411577682149384) (lf 1876165) (lf 1876165)) (node (lf 109412288176133265261412394) (lf 129751499767816) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1138699) (lf 3195211) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 94568469331996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 1062972117538930708) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541484) (lf 91269397528596) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 18143082815497) (lf 3408249) (lf 18143082815497) (lf 18143082815497)) (node (lf 96218744414351) (lf 6863008545114027376684) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761493) (lf 1826896) (lf 1761493) (lf 1761493)) (node (lf 2040055) (lf 882795691481989156) (lf 2040055) (lf 2040055))) (node (node (lf 7896026202252887867526) (lf 13087637548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711688345) (lf 9298276008120105762874) (lf 16711688345) (lf 16711688345)) (node (lf 7047258181) (lf 1062960569982378058) (lf 7047258181) (lf 7047258181)) (node (lf 1958111) (lf 13556596796) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 1098989367538090058) (lf 4630683653)) (node (lf 2214830105) (lf 119856431841296) (lf 2214830105) (lf 2214830105)) (node (lf 1630405) (lf 738667311078342668) (lf 1630405) (lf 1630405)) (node (lf 13429734148749317144620) (lf 8707908112678497615880) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3473751) (lf 13624369291) (lf 13624369291)) (node (lf 11342749833) (lf 116558702215196) (lf 11342749833) (lf 11342749833)) (node (lf 102158438002440724053245970) (lf 1004418176631062564) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 111060607123476) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (node (lf 16308953267) (lf 113261241024556) (lf 16308953267) (lf 16308953267)) (node (lf 14698569883) (lf 1062972119552196658) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 9003056033251550101540) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805780629) (lf 1135007172595253302) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998013082) (lf 119860592590926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547813) (lf 1099008066416705644) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 134153707094086) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 8855211858086892765208) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 105012756348940) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9298240007368016167084) (lf 9395732492) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988683) (lf 3424615) (lf 11610988683) (lf 11610988683)) (node (lf 6862972516324592599178) (lf 9150359772062875484200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 1044926379995160614) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 8707745989688981749780) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496403) (lf 1134996726496591896) (lf 15944596496403) (lf 15944596496403)) (node (lf 2007189) (lf 7822257252446690033710) (lf 2007189) (lf 2007189)) (node (lf 778319) (lf 891820484734795844) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 882796790993616934) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698127515) (lf 14227767363) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 136354072559706) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 7231790284410349322248) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 1062947375842558002) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3424537) (lf 1062958370958917692) (lf 286727)) (node (lf 10805813397) (lf 7600761199080276983824) (lf 10805813397) (lf 10805813397)) (node (lf 680003) (lf 1004393985495842824) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 8560036922513145774088) (lf 16712016101) (lf 16712016101))) (node (node (lf 9740061023700435124228) (lf 3195205) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 9150539907251877609496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129755929673868) (lf 122605479100436) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856946281) (lf 882782498147827724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3457393) (lf 11745239183) (lf 11745239183)) (node (lf 130303739076749) (lf 116559507521576) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 1826876) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 765702100633337892) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 878301994170105896) (lf 1237015) (lf 1237015)) (node (lf 12953510057) (lf 7822284280641524072506) (lf 12953510057) (lf 12953510057)) (node (lf 1892547) (lf 1004418178912763974) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 882798990016872490) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335443) (lf 3227941) (lf 1062957271447371844) (lf 1335443)) (node (lf 1564833) (lf 7084387473004291375120) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 105012487913480) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726059) (lf 8707664918298619166728) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3539279) (lf 5033271307) (lf 5033271307)) (node (lf 57727112241161) (lf 7084387479601361141788) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998018190) (lf 11006369828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986913395) (lf 9002758786880050085908) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389081661512728588) (lf 3506553) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 855780147877691534) (lf 7084387488397454164012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2040021) (lf 15570108511) (lf 2040021) (lf 2040021)) (node (lf 16712114409) (lf 1044925280483246116) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330320810210796666888) (lf 1135001675037114412) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064487963) (lf 117660629778496) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315693605) (lf 129755190755408) (lf 7315693605) (lf 7315693605)) (node (lf 8658067577) (lf 15838576700) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 9003056058540317540434) (lf 11074084997)) (node (lf 4362346521) (lf 6346382606463792283672) (lf 4362346521) (lf 4362346521)) (node (lf 1630345) (lf 1004396184787566604) (lf 1630345) (lf 1630345)) (node (lf 139104396091627) (lf 7231790286609372577804) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957888523) (lf 3391835) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044928033423917192) (lf 131951865233436) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 133604958691475) (lf 1099000915631702052) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867123) (lf 129752305074196) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82814444134824463330082835) (lf 1597475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816619585683) (lf 117659287601196) (lf 102816619585683) (lf 102816619585683)) (node (lf 1794261) (lf 122608834625596) (lf 1794261) (lf 1794261)) (node (lf 16846250203) (lf 8560054953404329705510) (lf 16846250203) (lf 16846250203))) (node (node (lf 1253525) (lf 13087752250) (lf 1253525) (lf 1253525)) (node (lf 68723839311931) (lf 9298239990318203011150) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 76974940848136) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 134153975529546) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 9597689991) (lf 9597689991)) (node (lf 1466531) (lf 7822239225953552613400) (lf 1466531) (lf 1466531)) (node (lf 14698537163) (lf 1004418175020449804) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 9395896332) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279629) (lf 3211625) (lf 10537279629) (lf 10537279629)) (node (lf 8633913991695749628042) (lf 7084369471799921393704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1745107) (lf 12819185706) (lf 1745107) (lf 1745107)) (node (lf 16980549845) (lf 8560199058696801173524) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182728842672787832836) (lf 819744752848519196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 30239992635415) (lf 116559910174766) (lf 30239992635415) (lf 30239992635415)) (node (lf 843877) (lf 1004413780731969604) (lf 843877) (lf 843877)) (node (lf 16980599029) (lf 1062940778772791334) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698111115) (lf 14631067738) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 138555109113976) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 8707529810309797806088) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 8707746006181656166450) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 127550328799292) (lf 1106053)) (node (lf 270359) (lf 9297861653864642740240) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 14966390792) (lf 1728707) (lf 1728707)) (node (lf 16712016041) (lf 97865662087176) (lf 16712016041) (lf 16712016041))) (node (node (lf 9731907719) (lf 3342661) (lf 9731907719) (lf 9731907719)) (node (lf 96218610196615) (lf 136349643374616) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028331806791) (lf 909808494965243924) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577380161132323242088) (lf 9002893890470824935436) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3178869) (lf 11745222791) (lf 11745222791)) (node (lf 129753983303820) (lf 117659019165736) (lf 129753983303820) (lf 129753983303820)) (node (lf 12618104422856248672278) (lf 13289119814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122665) (lf 107763145932836) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 13087604776) (lf 5838921751) (lf 5838921751)) (node (lf 16711606441) (lf 9298023806540972556346) (lf 16711606441) (lf 16711606441)) (node (lf 1925283) (lf 1062972120894373958) (lf 1925283) (lf 1925283)) (node (lf 2105535) (lf 11945869362) (lf 2105535) (lf 2105535)))) (node (node (node (lf 872488965) (lf 3162407) (lf 9002956971651933814852) (lf 872488965)) (node (lf 1564827) (lf 9298023783451228373008) (lf 1564827) (lf 1564827)) (node (lf 14430101703) (lf 1004418174752014344) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 1044909887320457224) (lf 16846250155) (lf 16846250155))) (node (node (lf 80396297311661228071944203) (lf 3293521) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1333122667058085896) (lf 9150422815860589019164) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 184723389923344) (lf 1004400584444756004) (lf 184723389923344) (lf 184723389923344)) (node (lf 7718199347) (lf 7453250299084138692628) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 3375485) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 9150422824656682041388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 15839518828) (lf 1794139) (lf 1794139)) (node (lf 2040041) (lf 8707745998485074772004) (lf 2040041) (lf 2040041))) (node (node (lf 1261025489527685128) (lf 837769597188259894) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 94905178124558541550665754) (lf 138551351017536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906709733) (lf 1044950569250971730) (lf 15906709733) (lf 15906709733)) (node (lf 8658034753) (lf 13153992772) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221601413) (lf 3162419) (lf 13221601413) (lf 13221601413)) (node (lf 12953329821) (lf 9297861658262689251352) (lf 12953329821) (lf 12953329821)) (node (lf 15637979273) (lf 882810539720867852) (lf 15637979273) (lf 15637979273)) (node (lf 139104396091621) (lf 7231862344203410636812) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652990688889487364) (lf 3539291) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532266470469812234) (lf 9298275991627431346204) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361344659) (lf 1004400584578973734) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681444) (lf 7453286327881157722132) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 13087408144) (lf 14161191059) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 9298140892434703007788) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980336797) (lf 115455096930364) (lf 16980336797) (lf 16980336797)) (node (lf 2072701) (lf 108862791794726) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 12886237248) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 136353669906516) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 7305541231908302716936) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 16375513168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3244349) (lf 11208351879) (lf 11208351879)) (node (lf 10773348923201055662114) (lf 8855274908481676066840) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14698504331) (lf 1062972117002059788) (lf 14698504331) (lf 14698504331)) (node (lf 110620845065368920025317422) (lf 134149814779916) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11610988677) (lf 3441003) (lf 11610988677) (lf 11610988677)) (node (lf 59926403964965) (lf 102265856147496) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416787) (lf 1004410480452206634) (lf 16443416787) (lf 16443416787)) (node (lf 8121147495) (lf 9002956945263654748180) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046451145187332) (lf 927831143905607708) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11437512784544503578662) (lf 136351119769646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 942183) (lf 122608700489796) (lf 942183) (lf 942183)) (node (lf 17249050861) (lf 9002893904764476096550) (lf 17249050861) (lf 17249050861))) (node (node (lf 15944730714125) (lf 16107724912) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 122608834625599) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 90169080578056) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490065) (lf 8707773027779420438578) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1099008059235991612) (lf 1597573)) (node (lf 778267) (lf 9150341744470226436112) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 882780300131205128) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 111059801817096) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268844169) (lf 3260743) (lf 10268844169) (lf 10268844169)) (node (lf 6715398561535624495238) (lf 92369446043676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 945837291984273428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 90169885884436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187857) (lf 3309941) (lf 1187857) (lf 1187857)) (node (lf 61026049777679) (lf 138549740404776) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134423) (lf 14966931530) (lf 14430134423) (lf 14430134423)) (node (lf 1693423836756623464) (lf 115459727441956) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14429642899) (lf 864785697394393132) (lf 14429642899) (lf 14429642899)) (node (lf 2040001) (lf 117660227125306) (lf 2040001) (lf 2040001)) (node (lf 8929278100447367282850) (lf 945866978798223434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056383) (lf 129754318340146) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 1098987168514834502) (lf 1409392645)) (node (lf 1564815) (lf 8855364976076177129488) (lf 1564815) (lf 1564815)) (node (lf 14430036103) (lf 1062972116733624328) (lf 14430036103) (lf 14430036103)) (node (lf 62129722712109) (lf 8707745983091911983112) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624254603) (lf 3391829) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402149) (lf 8855301932278463594524) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033618231379) (lf 909817291058266148) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 97866467393556) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170760) (lf 3506557) (lf 87970662170760) (lf 87970662170760)) (node (lf 11289920813158002606098) (lf 105564659515436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696389844703002650) (lf 1004411580500721714) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8255332411) (lf 8707773020082839044132) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268893333) (lf 12215148598) (lf 10268893333) (lf 10268893333)) (node (lf 138001260109995) (lf 8043735292514105196622) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 1098993770618060882) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 134153572876356) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7231862348606289805445) (lf 3326259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 864779649611399312) (lf 92369177608216) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 58829979639883) (lf 891789698409218060) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 7231871351402665394188) (lf 16175177901) (lf 16175177901))) (node (node (lf 86321394720907) (lf 3195235) (lf 86321394720907) (lf 86321394720907)) (node (lf 102815948431499) (lf 7600833269868454576168) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206032956583854226) (lf 1004413778718703654) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 1098959680723976212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 878301993096364056) (lf 14161240211) (lf 14161240211)) (node (lf 12013838485) (lf 9150666019036560490540) (lf 12013838485) (lf 12013838485)) (node (lf 138553096568988) (lf 129749620613180) (lf 138553096568988) (lf 138553096568988)) (node (lf 70926889558125) (lf 127554489745446) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 13825761358) (lf 6107389979) (lf 6107389979)) (node (lf 11658630518499585654812) (lf 131955757547606) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15638257863) (lf 6051198663690790535176) (lf 15638257863) (lf 15638257863)) (node (lf 3391755) (lf 134155988795496) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 11611218085) (lf 105563317338136) (lf 11611218085) (lf 11611218085)) (node (lf 13624713357) (lf 747678908379611156) (lf 13624713357) (lf 13624713357)) (node (lf 16175194287) (lf 801717704855011340) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973579) (lf 3260781) (lf 1140973579) (lf 1140973579)) (node (lf 33538124849165) (lf 7896071247040891846696) (lf 33538124849165) (lf 33538124849165)) (node (lf 1745093) (lf 1062954526829281322) (lf 1745093) (lf 1745093)) (node (lf 7986667575) (lf 747687702123823140) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 13087506460) (lf 14295408787) (lf 14295408787)) (node (lf 12282388631) (lf 105565330604086) (lf 12282388631) (lf 12282388631)) (node (lf 106994141370981130044981282) (lf 1044942872669577284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056863) (lf 97867943788586) (lf 1056863) (lf 1056863))) (node (node (lf 85835946946058649289785356) (lf 16913031292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 860264503768612872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044840) (lf 738665111048454152) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178773) (lf 909834881834975292) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p33308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x170c8ad5145882e4512895c26d225516762ce9158a33f095c884464984d619228cecf2509d63c5a8cdc67f0d51466609f80770545465e02580a4901f24ac4074333853e0a942f28332a32b0cbc08b810f0149464e2a3824290432084113519182ea463e8898420907b24ac41e518d90ce232646d88c890c724ac431518b8cfe1a8a8c4c10f230f096409f518583ca08528c1c6d9230310848bfc895123d3abe0a48b429d5b3ab4757517d84ae101212dc25b080945ee403891ea2f301dc7b982a2865b1eac1968242a2ef01fc2f584449ee7045c08980328843102421044dd882e1372756d1771d5a13ac7b9517789d21394754517587ea043c840517384d2013c8a391718b020a228b7c2690bc243cc00b82a4a2db092c1e6916b83b6080a819c4eb09d240ca8b4c1db0aca459c25f88cd119e251449d88151186080c10b8516903b222c40e516783be1d0c25f853ea2cb1d241e1516385ca0f0a8b0c67b0cf2167a494c92b1251457e2f086188b9301cc02680a480bb172402e4b438812011c0b991130841137636484dc95572d0c5608ab707962aaa071c1e301c608527bec7bd0cba1dea757ceaf1efa139c7bb5007995237042738d869dbf3b7c80d84e7200d45767df8ed109ce3f6a26ec16109b92a3e5898a8f0116290a29ec1dd097e14f289fc4150c72167a5a1d13f16860f3459b515b80aa0c3c1444a97952e2c740458a4aa2b3163c01382a4878b0fc41e25157809e01cc052515582ae137a8a9c01f004e02928a8d143228d453e026818d229b008c052514b8ad614d28a4c1ed078d451e03982a4a28b15a42b584d8a28717a42f287aaa2830b641e1433f84ce0cfa89fc3d107ae2e5289ec3051ca544ee20b815709b944e63a483c4a26f188413282fb214d433e3de90cea26b105c26e513391e61f6e46c87daa0533f1c7e784931fad408e8119029092640c2898c26b0bc20a82897c10106490f1e1f883c6a25b0fc43a483c6a25718e406482eca2530954076813c866b0fd419a51279cc6399c17d8e74a24b169c2fe51238662448634386830b3d1076204841ca23f099405682d6a23b169c210511b8f621da2424c40d0c4a212488b51198086108a88bc265016a0b5a211c5ad0845225646c8894a22b052c02284e9212242340b9480791b2201a889c897101321f4404405d80ba0a22888c58b0b1a1d52831c5eb20c5443e3cd879d086e12a2886c67107da0404191490b927224ec485510b821e04f2884c7bf08090ff63d983fca20f09742025105881216b420f5103815a42ba838c5ab20e1440683a882a90af104c2b6856b08890506499885682770504116813aa1ff044409c50fda1fa16cc2d7903ca1fb3cdc2d58f38a1f73c5c1558f54a1f30584270437987d60de287bc03d083e023487ac7d7111d43ce2de8288a1e300f420f50ef882601e408d8444a1db0df483150eb8b7a43a618490e780aa0a22426c94510994396117823f0271438e74f82ab1d4d205e49d88168e8b1d1c3a2859ea1c3097486fc10f027d437678e8f5b05563882144c26905110a8e13582a2a0c709ac83150db8b721cbc30c50d983ba150286bc671051a0c92256c56d023612b2110c3eb051a19c4192822106f54356029907b0065434e3a181df076d43461f88751219f19e43d550cd8ad20fc43a987aaa14f15fc853864aa19713ac0a48174a19316a413d50c78bae01b421a50c5818a16442c7858b05de07a401950c38556430682e808f217f20b43ebc9350fad42f633f86a6a1770c0413e50b98e921eaa85bc8fd105d42d613082b104f542ce4608945101542c6158905ca15f00dc09480d6a15b1f2444650ab8d26174c32390a98afe429e47c893311b9229613080411149429634990a38c3e191a850c26105e609f284fc62105fa191a84ec0fb040e0834121509b883e192c84cc89111fb248c47e50978ec61b6a3e6c7cd123a1b6a452c30304f909e6452893311190716021826505ea16d413c41bb838a06ec12150958b62011c2758422a12713a40a58174a12316cc13e508f82ea42364188805920e2012845c1930df242260db90878e3e421640888db125d420e317859f005a0bb2840c67f06691cce1f581910df60dec38f872590c2251449246ab817a03ea326c7250e661eaa324c5e105860e0403d82a48ae319342b886488d4b1a943c986aaa0ff187c325507d8ea20f0a83bc5750bf5001e003800520ed41ee0a98151048541e642b8933122d12b634484aca0db0fd419940098012000c83650778d6a0cfa455c56d0959228646c88a0908b22ac4224899926622923e4c7c9113141d64998844a0e7226c45350718ec6192a45ec7cd117941be004800111df174c21947cb8f9623ba42dc7cd10b5226e3e5889aa0db187c23448bb9152248c45d484988d21f44424506b914a22ae49988f8907324d441c432f87ea0cba3e8c7d1115520de4998836a0d32164423c923108d1fd648887f4a0cf067c0d18032833706840ce80328333066c0cc8032880b0fbc20250658d4e16dc354506380fe0a92830c56908de12b282fc86b128a24da1ffc3e707fd41761308278a0b71e5c3c781e5078941667d786931f59415e7cf86931f39392e03b807b0485372682b8dc9006e00ec7254dc9a0ae377c0208dc8a0af00e401f80451b95415618282fb1cc5414e17d83011e19) (ReplayFast.packedGroup 6 0x383621d84ae8e8f1d1c1764dff9c8637fc1568e0c840305b4100524387fe081440d8886909321242a05241a3e6108291fcfd506023c7291ec5ef0106116a91dc4e9036548e62438fd4a417483416c8405045208b490551df8f36477a91bc22d080948d614d834f00651b0e3618710a4671f0c883520783b6481a918c1e103c600ca917c1e90485481e1ea9206a45b06440db510984ba4422484c7f5103d1a664848698a25b0794896522b8fda240a914c2d31f01489e38387aaa44b1d341e292238d861eaa910c257243f1f0c202521d8bfa486e3e5882ca4331d441e3521785a218f418b52158f8e20ac13e521383b60f34102521187b60ff2907c7bf04b5483616c878f0f260f1c11a91dea417477c904c79b078d481e39e83b8a40b18bc17452038f6647fa900c7c30d5147fe1ff876b030323ac4404179830205e401951fd865e0cd434182eca3f716d48fcc04923ef106c8fac27b23e720d444b51f187fe468c0db51ef8ea615328f6c0a121c147ae0b681b2a3d31bfc0cb8518a3cf197c35251e38e9a478a8f2c10d027d478e0f483550791478608791df85b241b28b4c16d0dfe45a28eec8171041476e32f91d98c2a1a928ebc76b23ab20744a051d3814204ea8e8c1df0e860ee28e7c09f230d473603982a2a39701b42eb841f215a10ca334c6690d4d47262f082a2a38f064c0db51c5846a04e28e1c73b0a8147062d78303114a46fe85b864aa37b11bc25651bb81de04f28dcc437095546de0b682029027204c46b51b5849646ce3dc83fea3631fdc44351af821e41b28d6c1dd040946ae0879178a35345fc36e51a7911224528d2c8171019468e4088886a34312fc29f51798cfe41b28b3c68920d9458e33a83248ff313ac6f1469b82621fe434d5151917a224a8a0c8eb11cd44f61578f20a25f2254411512380de01c412147cf8f9e208a88ec5b70c31445611388e48ff31fe448a51038cfa12ba87bc021014943c62d89182a1b323a42bf50cf8b6e457a865c67d0d41241639d8904a1933c5c2d88f24a187139476150a1808e460a84ec67f06610cb61fa832ca137014c84e50918812426a199c26b0665420e1fa9122929b09ac8a8494b881243da4a4c03b2185251e13591788a7b158c29e494584da420a4a1c56322cd24ee1fa9162927300f488e49358e8e433a424c0b5109124ce180913c92570fb4897492387ea45021fec3e707f924761309114884710242114911881243c2487c2fd2205241e3e186a6920b158c86c48ef881623ba46dc045212123662d990a091ab0984864488b808e432a19dc267067509d6130827488030f9c200432387da0c8a16bc26505ad11b6206846c885f102c2174435881610d21bdc3eb06f50a461318290851f098c147429384c60a4a192c3ed064911a6206846886ef0fac1bb432187da0c8213dc26104f509de130827684fb098413e434184ce0d0219ec26706790fee1f383fa87f30f9c1fc441f8812107a20dc4090835131e20784c68863102c2184433881610ca262c40f0989132e20784ca8a83158c2a0449f8ace127a29dc5630a751ff644587fc9113222c4444873911621ca434c88b10d1215644588549087222c42148139116204a3fcc88b0ff1089e46d8226829f236c0a7481b91b6206a43ec8db11a91fde46d87f69023236c408401590fa005243dc87d10f520d643e88348fdb21f43f647dd90fa1f7242fc87d10bd1f3e46c87ce916f236445b47eb91b21faa3e9c9110fa523de488890e915b244445648539222214a41fc911107d237e49588de8fc324ac3f048c5925623123efc93b0fbd23ae49d8938919f24ec46748bf927622fa436c93b10d9212e49d884a91c3251447047e3928a1f8a466c945119923064a288c090d725144354861928a2182474c907123921e64838878916b248c45a48a9924622a243bc92310ed1f9e49187e68cef24d433b48b3926a22ca413c933104d1f1e49987c6917324cc45c478d929a1e32473c9470f1923964a5878c91c725243c648e192861e3233bc9050ced189e47b86268bb323ac2ec48df91ce176246ec8e90bb115fe470857e9053237c2bf482791ba15fa412c8e50afd208e471857e844f209c113481f904a089a3fec829044d1fee41182268fc7207c113414f8ffa053a3f0c7fb029d02de3f080b68fbf1f7c05b47d38fc602da00ac7d300291f3e3e780148f8f1f1c00a50bb84c216ac85d43bb87d20eea1dbc3e9076d0ee61f483b88a7f158c29f45158aca145228bc5650a2d14662b2851888cf1034233446b881a11aa232c40d08c9132620784c8a2e70af48b9516f857e45ba8b2c3f122c9455e15e9156a28f09ac8a3513f84da44fa89cc3f12271455620b9154a1db17ac87651178c4a445a8bbc25d221543e636490f8a12b102484a48a58b5e2292869c3e921a5431e20590c6a1030fd4840507d87e241f2198c3f506610cde1fa8336896315b425842e784da0b9a175c26d05d50ba613682e888f3105423c44ab8ada12aa254c56d095112be2b684ae870b0fcc1c244d9882e13621e4c3f107910f0e1f883c287830fc41e042a584d60a92150c26b05410a9e13582a685db09b417644e1882e138226dc41709b50a7e135829e8a4b15ac292435784de0d5a177c26d05dd1116209844489bf105c26f50618cfa41822a6c5690a99456e2099176a2b3)) (q (ReplayFast.packedGroup 6 0x302462e8d109813334c1789315057a313417b8c0898bb0af40248cd3183b122c23f932b18112ffe15e803b008201249aa85a919a62ffc62e88a3106a09dc15492d719fe122c60e4c5d99a64d5415e803b265a01040248001263231746b28c57090a35ac3ea8d7298bb334c9aa82bd00764cb402080012632122c23e8c5d18ce1f546314bff99a64d5415e803b265a010402485a917fe4b5c1548277105a1f2c628935b26352ffe15e803b008201249aa8cd3263230745ff8c23187611fc6178009185133fe9998bfe8fab124c21942bf857a00ec20f42bd99a64d4c3ea8d9319fe0afc669931926aa0af423f845a857b334c98c8d1b1a2e0af43ea8d230013124c004907320dd33fe9a98cd2857b1f546588cff19a60af46c9cc15006e314267fc003057e334c98c917108fe122c6d78da51b86364c249906f113a22a4234862519fe0c2498a517199a60af49a747d5a6a21f548b8931b9a22122c69951718faa45c41549351057e334c98c8cb1057a34b468b8d11182a11fc033935d1a46346c476849326351f568b882bf0faa32c46968d3319a60af4154935f11e61f6c9b08c1518a2019c98f808ea6c3334c98c8d16a6bf334c15493191a2e4d762e9935b8b4617ec3498d22a6b3174c2fd47d5a2e24d4415f8cb11a5a344423e8cd3057a0aa49ac8c5119a64c6460a931f011e1f543e48d171a46346c24988eea6b3334c15e9319182a019c68b5171a6a245c46585357a0e611a28b8d35719a645c41fa83f307e20a842c5829f00420bbc18b84871a214d5e2448d10a6ab0afc696535199a64d449a9c2bd19614d466698419269f0afc98c845a9813334c17893151a2234cc677848b05ea314215fc4531a224d3c2da83f319a60fd489882bf058a302415492eca69f0fcc66983f522620afc6584c09809200f4604534d8b260bba9a5c03d084243d4047534986360c4431782eea68f4ba482e534583522d0a9a1c8a1104545c61f983f5053e005c1f983f522e20a8298ac3f107e60fd4174931505cd4d063ed9334857b0af496b533f90c61fea456c8ad118d4cf684281b2a67716fc3bc86f2a673150c26c533789d63aba96ec04925ba09ea99ac06701214cce16092d6a5bb20b43e592dca66302f4177532f815a035a996d31907e60fd42e685d3054e01cc611532b8f3e0fc43d483f307ea0bc4995858b0c760a9c01082e6a6570fc41fa82f105ee0ba4677532987e20fd4993c63901920bba992c03b11a94c8e3108826a6431894234531f8252348a90ec5a9243a235298ec5670212089a98dc7c911dd4c661f983f5262f17ac03f82a6a62b162c01082a6a62720ac419882f11321fac47e846901ae12cc32353118b6a01249835303815e4c0a920d24104f94c3e2e9842ea61b1a4c323530b816a189423550af815e42ba984c89508414c1e974827ca60b219c40881b2a60720cc3f580daa60320c497fc8e90dad4bf635e86f28e671ebc39952fb87e20fcc97cc1610d920d5a13ac27525ef4bbc06b485590aa1e3297ac3f107ea4b8a979c3f107ea4812978c0ad01b54bbe3f3882ea5db4ba413d52eb91aa4ba641992e7912a107a972d18d253d4b8e05e82e6a5c3174c0338434a5bf01140b9908d04f54b762e99124a277146c89d52db84fa1b644748830a5b31ad436c52d787e60fd496ac073053d4b4e1f4873d11c149ee116823524f54b46430887ea59f22243c652cd8092106c965d1f320b94b26136826b0661488e26a85248d8f1b1c91152c78e7a1daa92ec0331ee64972962c04504e94b0e3c887a10d454b0604890bfa17e09ea95fc065007a024487a841ca57b10b42f7845aa577042c0868032a36346c420052b983b64ade39e83b6a56b1c341c2529f8dfe065c1bd459d821e167494f90e0a567064c37c8516a56320d441252ad86721b341b551ed8b6a10828ebc3d523ad16761c3859ca2ef0cd43c984048b3b47b48bb80bd04da043c12e84050f1e1e4c19a859d21c2012c03991470066162c95682ed03d24abe1a483c4a55b03c48bb50d5817a09b486a52ab83221bec1bd52a99ce60c0c79052a7834a1492952c6f90e352cae0c8819316554a8e0f08214a543057c0ad82428313062410a529fa0da0cbc343839b070e451a94ec73b22354a6e1f881e50485383608c867d1c194a660f283c6a52f1e3c3a6875120ca167a923c2eb0d02491a94ac0ef02754a4e5f58a4b09662f2a948c689023612ba947c2f519614a3678a8e6705ea3e02939c19724e547461e582d323a14a2e1dc886d11014a2605e92878c5e0baa427c27f06350eee886884f07754a16128910d0f72213443f84008d33238434c5283822e0a6c19a4909921204ba940c04b01f50a460328290a4eb1a2493a527f865e08ec1c2527d8e761daa934d269040549ee07c8214a4f321a43c652779ee60cd293ac11b066949ce37f8378a4e312b48959166a4df499c0db48af8ffa22ba936c1970dfe4452935d1d5040949a640d8870909f21b442751d783b61cf48eb8204a4cf203c3fd52658b4e107a931c0530d5549868ea8768a4bf014c07d525d85b641b292dc1dd0a7d496616c91678236459a92bc0d70fda225a92ac897083d494e3e5888ea4a31d4417083c6a44b0fc4912524f886e12a2926d1230149492e11a813ea493203c4418400a48f18e44555245887612aa721c1f10789) (ReplayFast.packedGroup 6 0x172408f932e96ab2d54644494980ca25225aad3bb06be4e3c2858d031a6209c406687a70f2a1a8c18a8b55270a34aa5aac2610b5218842b5856d215234648ad8cd50baa2d52854c6210ba62d56693840f0ad615a434990a916a213045aa53bb86be4e3c6794d0386060bd4681450b86be4e3c28582f519e5142e0208d310b524eec44b841f0a154eee698850d906a4e72285c35f08fa34521afcc8906be4efc0208d310b52098468f8d370606229430f80af270a4eec271850b0a1a4ef29dfc0411a6216a42438d15083e225c41a8d0f05fe4e721afc35f00864efc9e0c4871a294efe01b8043277e360c22a8c3ea77f34c49e0803708aa30b49df8c32a783010c68a53bf806e002460b844b1a310d7e9df8d3727821b346449385278e32d4178879d04721e8c02c85c305120d7c1e286cb279a343c17c8cf2a79b1e9c120862f05d2251414c8334a78f322424393c11a2a4e1469885a5278d33ee05393af19f54f2e0a68340a793124c9cc4cfb815e02b467d53c79a3e34ac65a80af09ca10844468897112605043f688e901b6343c359835f1a121b6c0a683d506814f069e08c88a78b0da46e353bf99124efc9e0ccb506d234f29dfd3bf2782347c366861f278a1fb448190711a1d4f1605787950c7a1e742b480db03ea4f0e3bd855ea7830c1468753bf8a0632229dec40d105620cc44a84211af6361c9d186b3104d4eee2b48833105e1fac47e80db0c9607d43ab855ea773175403282af051d4ede3598763226d4ed62d1856b185a30dc61980af0c3e1a4c85288f9113211ac5ea84bf17bd42c62d490b0a76715ac2b6806700ca4ec66cb915b19d54ebe31782eca75b17542e98cab22b632f29d5c40f09ca24e29d4c7ed01b54e9e0e7939289871f1c26188269473124c0948a38a74b073c29a48af915e127a9d1c56b0ada17542e98d6999b6456c6b44d9b8ad615b4676915b1b354e8602180db24ab1fb492a539f8c5e199a9cec5a9008209f29bec41d26fa225a9cdc92911c54e6603685d7086528ee359917b212528e62b585690ada28e425f8a3aa72f23143fd538589ea4e129cac6b50db54e4e281914aa723160c176485780ea215a3e6c7cd11251446288817289fb13f49c250918b5a42429c7c5690ada144e064863908f1144640288930839126e28985110936126488a4107804203ea082c105020e1f1a6b5c4e51ad54e362b5856926f545ee8bd86daa71716c45a153898f4e1e5435147d9811a03543f387d8a70f1ee41fd418183021da29c2c56b0ad24dfa9c1c4e518dd4e0635e9144a6ff055c26d537d901205d29bdc41721f14de63a981f1078d4dde1ed83d514e147fe3d9873b23fd42e63de90b8a6eb494c2fd51c5845247129b9c06d051d4dc62f0932ca6df0c0c46d5313815e187c989536785fe4d9a9b6c175100a1fa2854d0a926194dae17f827ca6d307f4849536783fa423c13e53658b46308c9b1d21b20b94d860d48534a6bf0214069535d825203729adc0af01ad4d56113888708014d4e0e981c304854d3e057934ea6a3174c0338432a69f187c23442bf8ba60afa999cc2f03fa247c4039092a23f188417e911ea65b0df4152532b8e921dea98fc5d505214c762e985fc907320e482e531b8f321e44984c6ed0ef54a9e38792a6a5f7010401d8dd4a5db0b7c0f683c0a48705341a0924304f920e641c882ca5d7150c8aa52e9809247b2965c34111164b061ea86daa487050441552418496490a40cc2050e3e24a440c50978b6a012413e4c738b6a01249204c4d989a343262bd31d11c93136658909718ae01242da930705e20bcc1808c4d25e631ca84bccb1212e34428fbc0110681425e02485b5212e20cc8c0c89522e316d4024841ea12f09f417882f325ea33ba839c6210c9541be44489309b8744944798895083536fe1a0885f104936be1a08875828221d26d2c7b71b271c6c4988889080136163db840096730f6c59c4d738c7a0c4a6b5d1810db535962c18d298b261bca67fc577067d334e19f930910b9247648e83591961319e18492f4923b24742da85b306ba361248ecd1106b63144642891d0e264bec66984eb212a224c4748c670db1247697d891d09ce13ac1ae8dbe923b0d7448e8d3899a70d7469c4c678d6634a248ec04925f60fcc1f78c67075206a4694814b123a05cc178880525ea20c467788d91a19319e02482a923ed318e03282ab258130ee02492ec985f13a435990969027204c0db4c2989ce1082604c30320b92ffe2e980670bf6023c25984328fab42dc32342bf80ce1f5215eccd326320af415f8d16857b4d5415e8cd305520ac461442bfa6aa0afc6048bff057a16a482e882d0f96348c611c5d3183b1a4c2fd42bf9a66121c15f4c0998120afa608c08f226617ea604c419057a334c6118c1d18110afe15f8c1118a2308e66982f1262a0af417a8cee98232ffc15e93550b5209f45ff82bd26aa16a44198895083e344215fcd1118222ffc15e93550b52308c15892cb057d308e6088bff057a4d542d48cd3184641741548c29a5ae3052611c2bd26aa16a49744c1197fe334c6888c1125ae0aa415e93550b524baa608cbff1a22334c1789315057a4d542d49319083e223444c8c631846304417b8c3b090a30a461780b50c4a124c2344c63912e20d45ff82bd26aa317615888d497ff0af4024804117fe))) (q (q (ReplayFast.packedGroup 6 0x2ef615e82ab18292e062b6811104852a2612781b2950f15945f046818d02167a541c0bd05d929ce125921294df4e0c62d4a3f808a28ea51ccda9271e34124eec6b5067d20a60a581491a85189e022908f04f5118e2318d150f4e1e542f7850526461184414863d0d42189c69348298a0a4c8c414803908c20d9427b89dd1b56330c6d9814b0b52122c63593671aa927762308cd513ba124c23d8d1e93bb15b45e0482988aa17bc414835f0912300a414c4550a0a118441448ef86064d92414cc330bde121c61f93890c4f1a4c5ea44f191822492231c46309ee34aa260c48d1a6d118e9d88c8902964ec464480470b4e1184210889710121cc42b581730352117e2808534801f17bc007835f1912312c9c28ce508be4ec467684e50912336a22fc5ef001e32241af8c4b085e32ac9c28ce50b52118c676845f0d6606a42448cdb147e460c389939288c7003c991445f8bde003c644835f189610bc65585a904c233542058bf1270a339467686b30f3a15ac11c85690ada073c2818a8722962a24541871306b60e3436c8cd919ae0f14537891714e64a7c4138743075a218c22f8d690ce6189a007c4c119da003c230846319b628fc2d38421112e20246068569168605d40d481f5277e452a260c00f08c2118c66d8a3f0b4e108444988e909e2339460686b316861b640d48d8e801f003c675846108c6336c51f85a7084213c4672850119da225c404848d18964da466c400f89e233942308cd508c6336c51f85a7084222342808ced0d66130466f87c908162fc430f8827001e28e447744c199aa102c5f8938f0902334427e8cea88c710942788ce5181a118466a8455181e338c01c847b19be118c2d1848719d5118e033840b17e215ac2b4856d092627745de8bbf26a21304451889b002a118c41444f188c2335411e856b0f4615a42b68417097a43e41c28c2719b613c4671914509b6164c014847919be124c5de8b810dfe065c9728516984f15ac60684610b4e28fc2779381228a33b4356918316861c4c9b04c0d8ad615a40a5814919ca4dec66b4a3f808e01242178caa9473124c67144619472335495e84e308c215ac39881d50a69118651c8d15147e01142d48a3909c6059466a8bf10ad615a42b684eb200e33b420b90f909b645146a481430052008c2c686ad0b2611e46d48c0d067e0db415282a925ba1c4c29a846101463102230c5a904c2102c03390b510561f243e3882708c24d42606d2e710b928fe51c8a3f181a309c65c84eb199d309e27181650ad615a461684eb200e309c6764c2d89c615ac2b48cdb1af6309e15d84db228a008c2c68c26981b28fc271938106ca331a51fca3909ce13a465c83651b0d28e622a84e302ca335412082310ada17bc8fa848908f6372451c9381090e4e2409c8c0d274631246608ccd147e330a606c1651b9230346018c2d188230fc61982610b520c0c989936e9473138c23d87a70f2a17bc51c8c0d1806121c3508c3f06064ed251cc1651b9211ec1208231274631246608cc7027228e466153a38b520ac49d193350fae20b485a53a3856216a42718bf1035209ec41687cb1b1e17f2929c8a1106547d61b284e302ca1e743ca8231047215a424484871b3708549e14a3f8252124c3498a3e9b1f1c4c8a54d698c36187c9298cde9a7f15ac2b68d6899ab34642b6856b22b6335266ec6b30b4e011c273918297e3174c5f893a3088e3462613c2a507162fde1c6853497e3174c2ea93cf17e2138c27584e71b364e046c74bf1a79e174c2ea85d10ade15dc2b5856d17e2366c3988bf722b6113c61391f506ba335a5fbd3cf008e15bc2e985d517e2366c3988421111a05042e885770b9a33745fb93bd184e47d41ae8d3ea3eb011c210888d117205042b5814916860cfc0d481ab06f614d443384f31192363c28c84c697ef0db41be8d3f02920cfa5f8d3cf008e47d49d685d30baa17442e7856f0aee460c38b8cd5008e108444988e90db6460c5f8856b0ac215b48ad8bf711c6218c6a783591a7d353e0238421111a05040a4833f25562d0a5fbc56d0ad6456c3ad8d4e97e315ac2b68bf722b62fc28fac56f0aee47d29e7c5d30baa15bc2bb842f19124eb49c293b10092363c6cd84e523eb460c21085f323e94f3644893c791fa19129dfc6e90abd363e2b5856d19ca456c6c74c278ad615b4613915b181d4c961589324a77b0b048a353ad8ad615b49d653bb817a0baa9d8c73127614ece3ee88a2a763073c284914aa6470d9c644530d8d261912929c5690ada02fc23c512599424dec64650a98a064f0a681c241046204fa5aac8ed0f92431a286c1cd272513f613285a3264510be1b18c8886bf0d7c240842f191113de27b9380885f13f4217835f06c634c49c78cad0c420bf42d1847b1972010c20f889111fa4c34661450ba4a6449227ec42f194e0d8c666442f86be4e3c69885a90082142c68193bb16aa329c854842f1b7613f46c1841f0a1a225a854c56b0ada17542e993b0885f4e3c6818041085e30fc9d982b1216220cc3ed808f025236ca217c5690ada16a49c78d0321521f2402093bd20ba20cc41687eb112a1f2c997841f0bf6360c2258db31b2e12cc212842f178e12fc5e053bd80820aa41568ceb0396172408f932f0fd620cc9ce50a9a71e340c02085a90fca20ac82e90b105520ab461f8ceb0396) (ReplayFast.packedGroup 6 0x55c0c654b38a36116aa58c5e30889517620a945d295f044425554ad8f6e2eca9eec7b727b952ae0868080a18300ec86053df8f6e4f7a5c5cbb325a22e2aa54c63305dd04de1158136a94f04340d0808097732ee455f83d5172552963718f7ca8bf08aca2f54a394fe091c55e431584da09a418a54a181e204ea2edc5db0bca0b3aa4fcbaf253e2dfa9c1c5ad270552763cd87a10b321b2c2678032a8bb163ca2e54958f521e6c3d38793292902ee3d487a7017302ec05c824280af015c07d549b802e006408e54998c660baaa4bc45b0a561112a4ad143054d524e014818ca92314042778c32a49708a4925546584565192a47c4590d4951cea39880aa0bf417c963548d8c660ba2a45c3d728db05b4a3641178042045c8fe533da67a1c7a8c6c071034d0de68c68378a9131ebc123816d290f1b54a1351eb848e47aa8a0c73b2281521602a86aaa9071b8ca40c79b0f2612343bd547f86964e02a3ec6e30d9551ee2a881f2a8f3454c22d527f84da09ac137927e8d071e840d28683254e104c890826b04de0e12341c6830d0e1e8420b943b224209ac1c247258e4a0372a3bc4d10d9551d612583db07fa41bca23547383ba1f8aa38c58d0b261a2aa36c24728da0ffaa37c16d049e0f6c1fe946d9106221c407881b27dd509e0c886fb284d51ae43a83e29c870d2c7215469a1ce0a24027813aa8cf0f0c96ed2dd07894fb60f682ea8ff74fb43fd5465847604f2a31d0b124a64b82a30c2290809517e11d813ea8bb1654345545b82da509aa0ad415036551663148666a8af0794a2ac3430789514e31993baa7df4fbc0d954518f361e4c3bd544f919e239aa26c5db0c31512e3d487a70412061c95d82428d031a14340544986960f12a23c7af0daa1c6aa21c1a528864a9aa22c7a90f4e41ec0c65085a10a2a22a21c6c907095106029818ca87f123409d543d868e0d0c890802d23f950ee13784170d92167aa1cc419091d25764ad895d0b3d269e4d289a70b3d1df63a181df0a7d1c86136826b26dd1c76390877d0e390d461a886caa86f0474121543580fe116aa19c09f027550c606082eaa85f15341198524a3ab475410151f1832647c2313c14b0c4d50b61ed8aa6a8571834a1154298c1a1a928ccd1cd233146968d281aea84f4cf438d5425897a1492a11c6590d4950860d28384a83f47349f1845aa83b065c28b53bfa77e47f2a0dc083059d50661268a1ca767019c97093b3011d505e03a84aa907720ec9b95415902224bc06e541387d61bfc93c929ea37709548dd541186860daaa07c4bf0a2d42ce85981b6a81b0d0c89c540b868644e4a04c2330709501e0c883788a331be428c50d9a1b21b6aa02c16506720daaa01c5d3243944ce033913326b1500683d81a6a7ff03ac0cd53fd886e1a2a933d267036510ae378842aa7f7057412153f983e207a426f483990724dca9fbc1b7210a1c6a9fac04904f54d1e0249346a7e700ec0248e12a6e7175c9b953f1919e22029ebc73727ad42fe0ee926b24f9085e01d8065037342fc04741b58372085c0da53ef8436080a9f6c86306f14fae2758c72a7d3456c877832ea76b15342af510ba2164ed29f3c7b723e14ed69da813ca3e3093c8f8442b8856172a9f2c0710a494f8e03f82a2a1eb43d404a53d380f64f4a9f0c06527054efe08993bea5a31edc12792d0a7bf093c9eec3ff27b741bc38f53d98df6064488a53d78e62172a9eac07300e20e12083c017020d20ee41d88a1218d4f4e1c082a4a7a3019c9a552d1a5564b441ff53cf807237ea669c6b50292334a9e1c62121214efe05e832e826f08ec09b53b582221a2a899d133011d4ec60339382a75b00a407d40dd8df61c7a06cc0dd000603629d1c14b0f8d4e261ad8214a70700f49c1512fa25e42529c1c08f21ea24429c0c1e507894dd69cd871e921b24a4486536f821e0cba9b4c3290d152b6e56e8ae9079e2b6a9b3c10f04aa04fa9b2c25504294d8658283d315e54d7e02384eb0d6a43c29aec14126671ad40a48340a6474dd420f531f8baa17ea984cb0507ba2a7297dc35907894b9e0ba801101b54b960a489dca5bb031417552cd880a08a41e252bd8f361e4c98452b98b0a16041be932d00460d5a51dc4e91475490e35b9242a4bb4b2492e52978f364a5a91ac26f246923be02088ee9853011c61452a98b4e47e260ec5a318394a26021841ea44716ac9995213806e4d72908c5b5259947d69548fdc929b4b5c4a64c278bb6309a604c0411811460e022827aa1730fc485c514584c24dba89dc03f26d1446602184209847168c61150f98b5a41fa852c5a32149435e1f690d6a16300ec85850b5855e4c7a847c04925f53c0638392229d3b0f5495c4d8f89ea44ea6b4c24b242124ee3a8893a9a93102488c4939881224e246dc26111b5350e37d82209897013c6254d05861a4a22674c1112205003e0078ce899db08a411a813c99d733ac67689d5079a261a676c3cf07b625ca675c9cb13b60f544ba4ce59e163a742758f0099c7169c4884a3f89d228fa66fc5b10841336e20680af26be1f1a66cd1fd05cd335e2398115095533462ed85dd0f550de637d8378998702f405c906c99731a94245813a98970b2c8794c338f421e6c3659160985b18c423c4c278c5216dc2cf4c0f8ab6155426f4c0d80f2090a5dfc38d07460a82147c5d5051d)) (q (ReplayFast.packedGroup 6 0x3d8c7538f5519ba3d728c9cad7026a1ea409987a70486012c2ed9195277e0ef457f51698bb62b5c09981352212025c2278b0103aa0ea48b481a529cd45a63d083a928161ea43d3824301760e140ae83472326082ca3d4b01809607543d4879b0f4e1e4c4a685e527a654141be8243071a45643418aff86d6081c28194448d071bb437186ef0d0614d2577c7ed120615c252ccaef161e29645798aff22d22c021fcc3f91106221c43f880f103621ac8e894d502da4fbaa89c79b0f261e84a89877a95eb07740ed8af4aa27544c1d450d78212435aa8fc5e50541545e0c88193170d53160fe8ac0a3270ea43d095172a3614d48c994c4aa3b1bbc1ae9516aa370ea4a8cd2a70a69545e1d494210a694da62f29368aa2b16a403381b8aa270d741c255118b7a5132a87cfdd2a1b389c1588f22a707146c0b14b3396664e0a990cb03153e0f5c57151a9816a4c82730caa916812cc659d8aa3079a2cc272dc7a90f4e4a8489a4ad795ae04ea702ce5b055639826fad1a9083d37766ee8dcb05f237d26eecdcd05ea38126e6cdcd055a3772728ce5b055e3942a85c26d04d20c4aa84d2bd075150a62d88f469e7b1cdc22d4ad781e22b5a782cf3d055e3c1256bcad72a12176ca1490e70cfe514c33d867928a21b8c82989a6aa13196c56bc0f115ad52060a584e71685507e6398e1aa57b0df41b54df18b663f8256bc48901c2123495e85db21ce5204374944d1be22b5ca2990531c2a2b8a56bc45b08261c8456b4df1a86a179422d8df1283d3d162d685a71e89541e2d485af0b6a40e2a82c5e50545540e1568049243954067f084eb1d9d53fe3e493c8a9fb16c44a554fb855a4872a3ec03d21e137c63448df0a19343242d985b51f7d37c62f2826b0f361e8420993e920c6448428d834728f937aea7d8de71bd613946f854fba9f613ac2738e44a9f739042748e3a9e87139c7a142178556085aa7cc6931c4d53de2928534a57b198495e54f580a644f627c94b49c2b44f47128e151bed44f6a7a913d1df953d615882ab1ebd4f4678c93d11e2d53ce8ae84e909d63ee270ac2b1055a381a702ce15055a3812a75c6b30db53cbe7978e371bf20ab47044f2fa9d63cbc1578efea9d70aac1588f6ca9c709e423454d79e663a842748f38a99f3f5417b8f84a93317dca655495868e0daaa41c2b103713dee7c48fad05e63c827a7cfbb18e63c827a0c18d06d53c1e3768f069e231e6c3c9877b257a3c1e37191609bff2c0c54f83cd15ed309e6138dfe9df73c1c15782b11df53c1e78882ab1e9d309e61382af05623c1a613cf4105563dea2edcc27109e176aa1ac32929314fee2d781b9807606e287ac911007a43d29f9c26f27f5213e078884e8bb7028409d80a129c6176a781c04709d643c230bc06700ca3d5a2edcc270bb61c847818617184e176c390810f1e0611342ac87a128be461c29a86110a4a105ca414f038912533ca6b45dba8a63c0c2ed53b18dd21dea781c2c32869176e61394350bb60aa43ab811f0912120c30a844d276252bc345861b1e0616bc9f94f039e2e3c0c6fb53f3a92a53ac13b82f727e55256419882f112a23f48b8864b05ee3e0a9d8cfbd1f8a389c79185b5276150d61678489071250d4a4a51bf860646faa78c6c9298909d605682f504e953be0228de6a9d716bc13d51f38b5a43f262ec03d19c647cc62e5383a9d62af2781c5ad007a24449c1889700ce019441a827b1e0553b678e83031cdd2b5e3cd87930ef64af456b5053a0a653b2a67c2830dda172a829d0531f160bcc79142fd9f020bf47d7505585f241547c554a3a99e528aa76cf811f5e0bdc78a54eb97220f4459f54e984d20a0401951938f521e9c0d29193254d532e3db94cb08012cd695084da95532cd455483cb1569309e613810f0e4219843d080a1230e04eca2f848b29ae185ca41841708261494a73c5590a69535e22d84132907520c8904c278742196c31480a128ba04ec24594e728e252ec61383a30ab2535aa73c0a10276538c05083890276121408884ab0876525422682cea7c316d49f054e58f361e84a3e54e386ca5202861c7b908010dde37d83769d97430c765432186f6219419054e1848e0802486c90d0d2d537e020921c96672ccc55983cb154d53763dc8696a9b711bc25554d98f721a5c8d391b2966b0f5c1e68b3496670f5c1e68b329b271edc37d8d92a9af116c9fe8534a3a329ac5328a9323a229d2a6acb4917362f4c8e88b6ea9a74ff422d53ff81c24ffa9f6d16527da44e2a68c3d7079a298228ac6f90a29533e127824b14a92e8e5d183cf07b62aca5d1cba3079a2b4aa66c0f1091d475639e81db23aa1daa5d3c2d906252b5e3719120956f2b5c1e783db156d2b5e56b83cd174d4ff62f193fc946f282c51b54a98f521e9c31982ef2952030412154cba0de1c72517c26d04d20c42506c1650365282e5058a0d07aa28ba82fd05f240d5326371836aa97b1edca5e486590a62192a63c22b0809282e1e783db14154a9683792a4a7f74fec01954a58f36529432e92bd22c153160b084dea9871bec9ee53478b6a4d1a221c443010153061a386caa7971ad49e554bf82fa0852a17c79b0f4250baa5ec7af176d4e260f2938907894fee3d487a702b24feaa54c0c5295152ee2c885970d1552e63db83fea8bb104ca2e54b7957a2e441ea8bb6a96b) (q (ReplayFast.packedGroup 6 0x8943bf8cc90092332ca9c91712a4a223444b8899106a1f2465185b71b72356c0618ca511b61a5c48987f7025a0bfc6af40c397fa16242c385670ac6158402681570066029c2338da7017e031c06480c318ea34040dd81c5055202926adc5670aca018403a84311b29328e6649171111a1f2444b88350106159c2b28d5b194645440308075086236428a8c5a10092332c6db9171111a22648a85547855230ea6adc78b043208943bf88db0d2e244c3fb812d05fe356a8a8c5890b0e16142b38563009a13e40ab91550066150c05384671b45332e27291509993332c6e285c319912fee08f8bfb00c201d42b385652a7212dc45887c9086254de6c885bd19752fee08f85850ace1594aa384eb09ca54dca9c84b7116222cc3e4888f220a00045fd84310b7a32ec63d8d8f198954de08f85a10ace5524a9b841eaa8f047c2d09546a2a310848a884c4aa9731d42418da6898b158c2b286b3098955260248bfb199716dc2de8ccaaa8f159c25b952308352fee0238043006a16242c3856117f631c46518135026641ec0708032aa83158c2b284e50d6655042115545809216142d0954518be0c0c84b8c732626138c2758d8925d6324aaa2d5450846223444c846509063622aa2c4eb1926550e0e693b0aa83454426244658ace158c30f8464a61f159c2b2930eaa7f02bc233553d8d2612d2a9dc157006554e62b391712a6f548c25b55258ace5492a9ac6b7067d210e18592868ff7187c2354145828e05140a487fa8c170a3406e82b5108624c2301c60b0c06167aa99c793095d392e72582a6aa63440413e55278cfe4204a938330a5b716cc96d526983b649a4903552f849a022c845552d8042044c1529080aa571b1436087aaaa531c1c3d586c50a49549e08982ecaa4b45c425a9523916a2242a90c6bb0d721eaa952c2510f6e4a94200551d8e761d92a8dc17d030e3dcaa89c7c1217953d61e281630ea61d3426c51638212458a380c7030e02167a098c251026153ce12881030f7219bc259869aa3631be438f51a384a2022c098d1b1026114660c985188c1f468c86146078c0e183c3a244d7886e4a4204ac4d70a99024e04a80010125539e2d8888b0d6a45eaa6ac5e70f5552ee0948e76a96f4b240198f7300e60cd2846c26b066d0ffe12883fe90ab159c1f6867510aa0c9213dc04504f642340b754ad84a2532aa46c6d5205134a62df8d290ccd51fe33888e09d4b3a9481d547b8b02162c333545d9fb23eec2738ecca7b74f6c200544b84920f7406890bea88b08b411a80ed26ca52fc0c392baa88718ac333543d8f361e3c35153f38c0a18343a253efa0b23ea2231c79b0f1e1a9a0bbc4631a6105c60bb800502e14abe2db858b0c56193430c4feb829605247f54a9b879e2a6a582c0c9264e4abc0194af3953a2c141ea8af295ab0f3c56a4ba3974652da9f2c3291e814f8e17a8f88985f16ac6175223807e488a8a4c2df22914da631993689e8b16d47a253b1842653d28f9c63d23e54aa63da94aca3a31c3ca214e438ea6390a604c5af18113c063a6947e9b7f17ac9f1419f833e3c0266dc03719b5130e20784c28937159c24d48af8ace22ba66ec2671b7d2ca603a93e496471054a664ad7a132106a341c04f160102ee34180bb291e2b5a341c65b0175176e594828d164502ee05d86830d12176c56b8f41013e1e848848cdc81771e6c3c980bb0ef5464e244831aa2d30ab461d468381761e6c3c993b115ae027c341945d221252ec2ed8ad71e8202ec1d4951327fe5192341c0bb15ae027c2ed879b0f2616741d486830ef507060e08242a2bb1f9c42c504f9e3a31cc7db4f43855a4aa27a0c0732a0902ee88480ba987716d461d4ef989d23a42752d04f09ce3be2751cea31e863a92751c4e509d63a8a793cf671e4e0ab48014ecba0760ab47bb4dff9d423aa41568ee49beb397c72b82ad1d2502ee56b81d50bb61e848b480bb19bb1ba4a8e40bb8cca02ea51fc5b1008e13ac6fa43f9a9e63b2c8ae40bb99ba464c1c6852f0a521c4c8b48ad7017633b404d845908aa07542ed875716020fe41ad84dd26ca37fc8e890c9147d37fe9908fb11d823e8c2758b0e87f3176c580945d28ca33b43d4913906d60fe412a817d170252eca2543f99602154c1fc8b3302a1296673982ad1cb90fe6a518a9f1bfe0fe452c4cdda32614bc294871322d22b5c05d8ced0136025c22c845503aa176c0878721027a0954332875716023d041ad84dd232a43248e893ef147f054466e8fdf1d9a3c847398fd903fa28fa9f7d3ef05c60d244cb8032a7df37fc58794f31d813d06580913923fa00a47a05193a2d22b5c05d946519da026c04b81d50bb61e841d4940b070a09bc1a2919328ba4aec0198665291a12040655193821e19941378661287905460a88faca2d32b5c05d946519da113c04d809703aa176c3cd87a70f261e844a6950506fa0e34196868304aa1994580836b0a0652d4a8d4b018b860a2257fcf1d1fa60ab47ad41519e2a0ab47a940bb8bb62b5c04b915903aa45a43748529071a02ec0d3815102b20daa05dd1690dd2176c56b8133026a025c5809159009607543d487a7048602ec8c9830d15fe4654a2e93f2a3272b5c09a80bb0f5204cc3d3824322d21ba42ed80971602456402581d5232651749f98afe99bb0ab478b8f251d3e337478f51d19ebe) (ReplayFast.packedGroup 6 0x1e4c2b18bd317ce1b543bd8be8826f1fc409b84ef037634ec2b1821904462f4c275852b0a522a4c5f381b30f121dfc84341c59b22317c22c8129184904de26287f1038a10540dd80b71a76159c2b185610906226c2728db717f231b44f78bc708ca11cc453852520ce013409b8c350252291a453c5230946090a44dc5030ac62f4a262cd3b0b62120c44d84e5098a22f444990950842010c621489b8fe234ec2b18c9f09d6149c5e947f19a761fc42a185670902154c237854f17822f342728db90ec6355a3f8cd3b0ace11ec240855308de36045e687631a951e2e00c949288cb1774383859e838b11d40e242938f7a1a9a0e2c5670ac611c45e341bb852634ec0dd81c51a250a4e2238d3b037607143498465052606ec349878a844b089444e42939ace11ec6c44225916a12d20e2c6930b4a089423288b111661f24447930f212a106c882891109ca010c46e848311b506ee69d85a517fa0a4c6c081c509d613946528db90fe2146c6ca930f0f9206ec4468da7083e010c46f47f182ae138c2b284db0a86154c2478be3276214cc36a8be0838b16946c08565083622343e488b9261e13140e24293891a0a4a236c05501f506ee2b3856303750a4e5fe8d3b0b4a159c2b1848111360a4c2368c01261e22743e488a9111a107c001804308ce3192236cd3b0b4a13944538567085a146c236868d096a22cc447841f1222010c46e446d9a76169427288a709d6138c05b8d1d08da09e462187f102ae164c26d85530ccd244e2a984da914f31b413c8d9e91372ff42408c05052731646b680c3114e226c4598913183e113c1494c05890234ec2d2841b111a1f249878c0118a6106c44788b3111a22642278c049803317c13c8d8897fb34d4245847d181622c43e4889917fa030c6004bfd88aa15945fe8c2a9817115460588a7113630044898447261e3092600c4550aca3004970844718bd302e22a8c53180b244c0618c2a97fb4b842238d889227159c4894bfb916a2272489c129096d237e22e954a88db169446f830f061a244c20f888d113211b46784913809232ca46fc5a518a609e602180c304f2107a46ecc5f089e300246dcc651b3e30acaa18c9688db159c2b180b50c4a11b240cc5670ac615945ee8437178d1fde2ba864488cb159c23284b50fc322cc453478ba61e227445a856709691766011818c816f109c05b433d860241c205bc0b71a250a4e9878d66844b159ca9e414f85e2425a096c0bf08de2f7205fc5670aca2f1205bc0b71a7616142d08567025a02fc0218ccb083e223444787c9113222cc98780c3096a1a4c11285c3198a32ec0a78cbe844b36e46ca8da7029f150c28d84ef09b102fe69d85a1017e139426288bd1126106a05fcd3b016e04b40a7848d017d06ee44e87c9115222342338003083d02fe69d80b7025a053c2b3856503764c3c05f84eb212a223c45984b50d2607166dc8d950a3613bc5e841bb8b42159c2b1889d0f9222d4454888d096a107c349800308ce552a05fc5850ace02fc25a86931b7232946c78d94817f16142d085670ac622c44598899111e107c0018467017e120c6cf8d8f1b11053e2c285a10ace311c2e18c750d2612d445888b30f92223c9879095083613943f8412d816e17bc13885cb025a1234629412d8b42012420f888d1132030c2408d1c8187159c2b1953e816f34ec2c280c31a5e16dc2de812d111a225c44c8835016e30f46058465009255046158c350a86120c3f78c01228a301205bc88f1166223444c85671a6a119425b84b5025202dc6238483197d02de05b8087187502fe2418c96816f00f444b8835217620243c4821f04321dfc05b88db1876190c0458a3f10320cf205bc565111a1f242b38431023e226423285a1007a332c44b88350fba16143f088df01220aa415580b70d6a06ec3fb909705e207143f980bf017a33e205bc86f0aca1f242b38431106a42ec1308141081216843c587890f0a087c11180b7212e0bdc31f83b9104e0a4c2ec886906f502de2b287c90ace10c441a889908ca16846658409212e09843c58789043e088c11282f70c7e02dc41387c7029e23723f0c11f0fc2237e0458c3a8fc315943e485670862098444c84650b4200f466588350fba10242c2878b0f12087c111809105520aac46f909705e218fc41386b50fc2005405387f70fe6071663681c518c91fde6498c8b21da31fa3f9c21324bd1fc66368c431b1e317a0ddc897106a06ea19ec4eb02e10a4e35a833c825b16844888c3d1816012488240c78ace158c2a18da31222223444c846508ce3714057848d18e1030e69d8d2f018616142d085670aca04b403080750526106c44687c9113222e42188465098a36346c481c5018d1fbe27c9154852704b403a80610b7a030c2b3856509d61394149888d0f9210c4a9b95451b190a4e8b8910518f6331402181cd2762311a096c5bd01862fec149888d22e2441484a8035025a31ea149cbfb018e0134096c1cd0259071627c92ea825b184405240c78b7a32cc06195392a4a01248b88897106a42ec44988e9101220dc04185a10f16087c10c8225018e04b43f987ef0fe220f4431884d102e06ec19181c50c8630ec64384eb147e1b6c10285770d6a05d40b89407001a0a4c15b41c5a2e2225c41a88db190d06ee17b9096818f451464340c397f6020c2d0878b0432))))) (q (q (q (ReplayFast.packedGroup 6 0x52825e3c5a726952e7ea8f91310d512456434891497131e6c3d3879319a2436a5c3c54509b122c62d788b096e753c49534a938bee0ada548c1b5049e4922543c14d2a69291e2d4827693df500412149e58082490a49ec5ad0b4e16c482848df8b4e50a246ec04324aa0362458c041060622c246dc58b0b061862467c58f0b0e1862461c5910b12186245ec26d211922a63cd83c4914f1edc0c990852361206691882148fe300fc0fe80da8f0b16bc3ea8c088eff093c1288a068e330c2c580426584ca02b43e345f5a4ae244227dd4e322e11326272911922fe53aa262c6b30991129646788c2886351cc0d9427987ea1a1c3d54221a2c21aa210cd4452251030e35e84fb0de502de2b380c304422b1410c80b683df07bc21842198aca159c5e286cd0f120864111877f0a4e14a42958bc11796516c54242218186159c2b18555178d06ee9358768818f1f043de86f28187031c06187930f1e02dc3c485650e5211bc2aa87750a0212a40dd851b17a22b3429a8be117c60e74a3a8bae818f088438980c7018602dc36687890ac60864111877f0aca2f7421b85270e36206449886f3111210043df8bb08443030c05b85630e522f9a063c221016e1af406187930f22158c2b28bdd086e031a110c0b70d7a030c3c9878f08de06ee25481bb1155031e06384ae818702dc11082790d7a030c21b81c4818702dc13c80c30ac611bc3728bd284f3088406180b704f2129428089e5098a1a0423788a8898b030c05b850104f216fc2dc90cb17aa11bc05b85b90b7e171c2e286cd0f0a087c10c85550aa6123c5638bd9019a236c1ed83dd17561bac1cd8bd7161e17dc7a744a5882e105420988a684f3030c05b85630a022f4a110c56501862f442b1854f17b9030e1108565117a2f8c2b18bdd094a1c4c27180b70d9a1e243c282190efe1fc431e933b0eca1ab435d86bd127a24dc494886b098a2b342378487091a15342a88235173e41841ea91d723aa3a745ef80c309ce1c646cf85f504f113162b1856509891fc61108565117a2f8c2b18bdd09c602dc3668785043e08643f885c50b72432c5ef846f0aaa123c56680cd11b60f545cf88b583e2154426e88b491b749ac88d47f1894a1c4c27180b7117a08842b28be30ac62f743668785043e08643bf86f30d761af423791bd0aaa15342a88b71159a08d45cf906107aa2f7c3f8911b152224f449b89410716218c4268889170e350c6b48b1707362eba45ec5630aca08842a98bdc917707c445ac753078912962b28221094a2a441d28a86894b088454380b70aca12945668563098b15545ee44a58aca27ac4f6856317ba1b343c2821f04321dfc37586e90dc22f8c34087f107aa0f745cf8b4f26f20b8438090cc8443129411085630a522f9a110c563044212940888a470a5602dc36687890ac60864111877f152622d45c493f701162c646c984c4916b1b341c493f701162c6240cc6cd0b8a16e422d852b01064fdc54944a5894a11bc92744a58a521e84110823b094e149426980b70d7a105c2528119022a138c99d855310321bcc01985c50b72123c025845a8443088421b94da903316242cd86f28fe349848db4221a372088405b86cd0f12158c10c82230efe10542958529086e27bc5f38a93095e1a042e285b908b6020c9fb44cd8b721bca265c685088212ba110c0b70d9a1e242b182190efe1af4294843717ce4a4488192a716e62f945c4871b124a24c442688611112088458c90c3098b0e6c5d840c38ac615946b68d7918b2053426588bb018510c60f58032837708d4251854c825b095487f40b78376159c2b18565025a02dc5ee8bc7098a146c25484ab0f2619f41168be50a522f9c21884051761131609685670ac602dc5e3856517ba20640e2c4a909561e84063c23b0a4902de09681bb1a76131405b81c5095212ac3cd82350a9902de262812d018e12a42a980b6818f06ec69d844d088e113c6bf8c390b62031a05bc4c5099a06ec05b8d3b0aca1fc45f186d5150e1cdc69747f1882e1344294868113f21b544fe44c5899a34ec2b38565178a13145e686d50fe122c698988a48aa307c48f744c5899a06ec2b38557158a15945e2852b0aca159c5e28a8502da14a42628bca899b22d4266856511622f442a88be2916302dc09688b0916b04b405b85630aca22c45ee44cd825a02dc26688b18ace158c2938bc113ca2f4c4f48437115250bc2688680899b04b40dd80b71a76159c2b1856513da2f745e289eb17a214bc5f086d311621e6c34084cd038a153411a84aa916315942b38bc50ac62f7409684a9088e06ec69d844d089e07146bf80c7187122a625488ab0a36110411a874f0a99229ea1784a88e9f1d2c3a7859e913719f445547f18a522f2a262c7890432088c3bf933c88631e2410c877f0e3e41bc8614137822212ba096c5630aca04dc09641c5888e113c2268c391afe36dc01e85b1199504de09b81bb0ace159423d84831afe316422684591ace307c0948067096e2fec21841378a561fc42628137090634ec2d881bb0ace158c2b28a931136020c48891c5111a291c40c87c9010a10c40e2489b8ac61fc454981bb0a52229c5f344c58fe2159c2b1822b045a2f1c262889b103212ba453c7890432088c3bf908891371e842508524898b1fc42b38563178e08b428d84af1a7613bc24085290f36) (ReplayFast.packedGroup 6 0xb400f897e805b059c4f48555080e27ec36a873d0b32161c0b3802d0de60fa4209816b13e2158c0ef874323861da44fb897913c21d0424c8495207d1d063d7873d07d21d023b4c16b0f5e43fc3a0c74111c51d0e0b588d10e8324a4a234407805a27fa00fc02d13fe007c018c16713d1007e0fa85990b0e059c01686f30062104400f8417080e06341fc440782ce16642c3802d0de627ec203841107aa1b5420b8ede880f1cf44fd87af07aa1b543b4893f103605948b68406805b154c0164669849e430a100c7b728d900b64f8874113f605ac32d87430ac61ef41d583e908221054247855d019a00b43db8a73102a19a4470402d882a104432d855d091e059c016801f13b2080491980fa8403104420a865b091e0334859897901e20e7410089568e8327dc83089f08e7f238439f8741214d418683083e913f6059c20984170ac61d0c0b589e921fe239443e906f13824a9c4f684bf24b642ca837c56320c243fc4fd816b11ca2324470880b02ce27a479b89ed216614ac4b2819123d53cde25f941c9de73bcc2728ee2929f483c4ec41678ab2059a33ac415082e2384969873b2251101e1ce89d882cf14c40b3855b12fd05ae20984170df21bec842416793fe25944fd918f12ae059c4da898313c2042433a906e82cf463c4ab87af048e421c4a784071e6e25044f083db1ad24f9c441888710fe2204041880f103621f443588eb1512059c0b5919f13ee43fc837821d020a1f948bb890524fa0814321935aa33f25041ed8415082e46ac168813b240e03344e78551235a27c28c7d0870822104c865906f0f0e43fc4fb897913c219d44da894107b64f7c91e93e6a0df41bc8bbc54f13e141be3d78247210e451420984170ac61cec0ee822727b223944e086f920dd432e0818101219545ae2fb91b0a2a70f548b54c578cea315a8a8c3db17f129ce4bf8a73139d35b635b8d6ca28b0f9c1f68941136944a64f891198aa2273a87fc66f0ce2432e4f08f37136942ce2ae897ea1130f5c4d3506981a249027a7c2390f5537162da93f49adb053461cc3ad068241a488b4b2383ca0f024e4c261008202bc90a49c584c216bc30f92b104f9270e01d85af0faa41724ddc0bb235d263e2d68910931316d482e498388261054a574979882610546e2497181e20c424a0c9410b3a27624b5c4111645257e05d91e0928327644a0895f12d648844bf496b92e2255c79b90b3131e25e44c489830f620e6c4dd896a931f255c1cf81a906da009c2c78413082e45f4830839b0f220a946b685251e9d1a6e3da869a92e31efc4c7840492bf25044ec895712be25c41c38c3892e30e1c4b849bb849a022c34d839f13f5263e12b897e92e3093479b89711376272412b839f138a1ebc1cd898f01161a6c90f89c28d37040c259866f0bee1a6a4afc9d921120e744af5089870e2762728c383054930e68cf8970928327648448941070e27024a0d0b31ca2482c4ab89ff139e3cdc4f083d503b606441f5836d0492009c2c7856702062fec3f18227128220544388c39240e03341688311062e09fc31e82a5258e42743d889f6a1670e744b2508d8f420cc2728ce5103ea00b400f80fb12ae03444ff83dd1ccd42260fa89d912ae00b400f908901f63944068839b241e454c4b289970116373a728c58f0b2a161c2cc89a69c0b39441588e04a1132764907920b12ae3cdc84480cd0ab2080612489e1139e25944f4856702060fa40ed908723ba0802844c411082a199424750878826105c0c88193210b2704837d2a713d941864fd87b513ed3d3e4cb89fb13ee25947a789eca0ab03e418d50518f1e10127a7c5f72a5d3d163df946122713cde3448413082a046c2584dc58cfa12a26dcd05b22f936de36284d89b4f418c93a4da384a64a6a6cfc7770ee21eaa6cac5bf1aad364e1ea905e9b23548c25c4d8faa56137a6c6c3cf258d3626314862b0f55360605c94369af31af41b54ccb999610126b6c22b047645da6b3c6630caa167a6adc327245e4eba6abd1210b3e18bc8364d4b8b7e350e35e80c69a7748c412a8243027a037c0cd4bb98a86157a5d2c6290c5e46ba56acbb915aa2ad41ed8ba495ab0f3456a4d3585ba0c4a373d5071e8a3cdc2d18f348dbf1b7c373859e9a5f1efc9954d1d85d60b9c31b83c49a272b5c2b84d0183fa036267cc7c10441325e3178c9699e316c499b4ccb845a0cd2664c047083d3316027827f014932fe35a83409977169c2ea932299671ef43544ca5863602f41894ca386124eea0fcc1f9028e05d264fc7910f421aa216bc3ad23ee0b5a64bd3af05d2030419a4c93832642cc28c4c8b8cfa52c2643c763278531fe08783349137044444d4c7b8c5e0c3454148ad8f82184c8cd45178cb61ef48c5449f8df2064c259866f0206127c45685169217242c34b4171a31e05c263ad055224d24ce4998f2305fe39d2638c70f2841142e2858ce298db150ca784c658b8e0a2262fc2a5226201dc8364c53a68220ca623c54309bd310e0c8933f280d30f61e691b4908b0bec3258845222d30e60ed83d5040930d6243877a98570bd49884c2585fe31ca60fc56b244d302e08791ba980b1b1c1ab4c018b664daa5fec04d2a752fee1f581910ff92fe63d981dd24812fa6384834707092f961e691b503b64a2a5f1c74d28912f86a3d911c97bb01cc1994bcb8142)) (q (ReplayFast.packedGroup 6 0x7940138991132625a43d9824b0da50e4e5fc83a72405060613582691dfe09b47a683ab03023dbc24084871ed23d9c88b9101212d0606135826902d60eac013826f04da0f0c39c83c103ca3d3477f8d73133e268c4b6824b17f206048ff80410b6654c488f416b84de09b40b592330b320e6c39183930ace26bc3d883c907861ce41d943c98e4605ac2cc8567135e1ec41c9839b2466267439e83b381fa262c146867107da09ac1cf839d118626ac4ad85f70df64aac6739278872703f43918671073616242cb816b24661664333826f04d209ac1368393004e2c8c39089bd12de26344e3899b07ba1ec43218f6f1e620ab41d943938b12165c0b592330b32199c1e480fd0e4619c41cd816b0b320fb4137826b18e2159c4c589af133a26843d8873d0aca0e4c4d586f911c624a48b545678b12165c0b592330b32199c2b347238b12165c0b592330b32199c134826d20a626a2390c26f04d609b41e183c10f3250222b3c26904da414a1e4c26904da414c4cd416b873605aa1d9c90b24f90e9e31e80cd06310e46114921e86df25cc068895282d727f44aa899506de0e744b183a7011626940b58390874f09bc13683dd07a60e9a1c8c9fd073e27e44ca8955004a00744fa87b1073a02944b1824d11860e421d3c9cd164625f21c8c26b01fa09bc2fb908b1c1e27ac1468c71137d0dbe4ca8955004a09ac00e83b3134a05ac4fa836f0722382405283a713f2230c2fb8f6c86df26542c485910106022c1b78963074e18621c8c99501fa009400e828d137e0f241c880a4879316242c8836f072618621dac2ab1c3105ae134826d02d50ece4fe83b313ea0bc4015801d244203ec38243b385e216242cb868d0c86199c7d743718f2648da1b7c26904d6385207ec9b30e46277c4678995128227d4337856704de09ac136872125920cbc4aa88bd0f421e6c07e823524fe0f244df89cd06de0e6c4eb436f87d609bc135826d0f7209447cd8f851eb60ecc1da836f06e244524a0c26b04da4272467c9b304d609b484e88ce91a3109424748cf93661c84154872304d209ac136801d13be27d44aa88bd21ba3c747ad8aff0106465415688c3074e53cc4eb48bd92aa26cc39184b313bd1f66a6e91a7270d1da61e7899c8ea31d444b683cd13391d461e583d712e51d0e4cf89db07a6272a394ce051b9a372a1ffc3cf07fd1c8e08d86891179129625289428e0b09a4136928c8da709a41368313062218f406690be8ceb03e4517460f84d63d4a2ccc26904da25c22cac24d011606ba2c7c247234a454a2c3c3c1045241441e1402783e2009a29cc34f0791086600f82188a5b1bec0c8880f10c624a40d994070e36059495644f18bc20b148a34499878a0f0431b93ba892b46c4278851888631c8c39487aa882f15d49e644158baa16a415685fc882716d42d38f2087f71c0c2f641818f6606041fd4411803e1d343a886028063092c1248a34804f09bc13687530791007e0188027003e10541cf838d13b22704127860f2459065e127860f151100c60188964804f007c1d18997082a065c4fb802713b20e7c00f4027804e163c1528413082233a48ba89c1136a0a3420b4411803e184c2088413006251e220bc01f0826105c4f0916310a2203c431929f13da14b4382852512ca063c12781b6882b020c00f841108263cf20cbc38d003d05ae32f831282cf1bfc79b40318a66007e018849502ce27a48a290870aa627c400f8957049a432c0b590b3092905ae2b18430803f12542a989f10ac600c48439145003e273c0b389e913f616642c385950b1e260c2ae89e112fe091c0b681dd02d6499c08489b50f6e522c4af89a682d712542a989f10aba25fc0ee803102ce27a40b68247130627842b19087228a25044da810924cd00c624a89fb0b32161c2ca84110b1e104c2a980310aba25944bf89f1013e253c0ee824b08b61edc2f7816b0c2a27dc87f81970c7a19944d383d729b1065e2cc85870b2a10442c78415299a123c4d380cd07ae49020b5c031082610444b2809f08b617bc24a894f0aba25fc12589fb02d616642c385950b1e233c32d896b21124f72018c0310aba1252018c4950aa627ec018914502d625944ab897f13e2432c24c81dd0492158c1c589c11e6e065c9cb44998da62592218c16d086112564ff803113f61b543d785390ace12542cc858702ce1bcc2098415228a05aca238925208e40fc24c86748da714ac4f64539806212542cc858702ce1bcc20884170a7240c482584e71de627840b38413082a105c0e293a48a731da401844978da61b3c897449582ce27a44bc89fb0e8616642c381670de612540b2841708220fe224acedf082616642c381670de6105c24a90411b7a07d42aa88d10822105477b82131d36123c05780430c7a125c0d481cd1c8a04a403387d8892b155476f88d10b32161c0b386f313f6139c5398411082610542498d991dd2084c247863d13e2125429c89ff016e1ebca8e893702d6238276fc9790aaa27ec3a185990b0e059c3798411082e40dc20a8413204629ce4f884bf13c2104c20a8417038a27b24bcc167003e105420b91190abd23462cc858702ce1bcc20a87691f9d125e05b89fb02ce104c20a84170a6a07144ff87af02d627c44f08497228254723b4c9fb0e871b544ff47418e923df2203c6fb0e3500b605d86a6803f) (q (ReplayFast.packedGroup 6 0x351c9bd8dba93af0c0413b8831105e23a447e89d58db615e483849d3a71a32da4e0c9c11a11274629785310751273e1568cb4939b18242cf49cb808a53ea414c56b0ad2050c26d8828938f12cc5e049c1a6f634aa4dfc06500ce33524dec6cb0b3d26e612792d12986064414585ef28364f9a3ecc5f70fb126de9bb8a51079e294a4dac95d12f925a637f941c83a3194432c859e8383006401080c5014a07440e046eb80964932370c6eb0dc2167a32ec7bd0cba25a435349b387de1f0ca9549af8d6a16ac3b186210db6245c83a814105ad131e0a584e7098d26ae2da80491ad526a677e84871eaa16d4024869d0b6e26a47b1877928b20bc498349a99ea63bf42438f55009212342408e5d1eb23d6c057876705fe20cc3f580d70252116470349a78e0a1f8a4d1c7b723e126860b68a90933f41cc835930a933b16dc333499b80fa30324ccc1f10ea651524cbc0c90c720baa4cac1190065264e077936493234fe489c498d896628724c5c6931f510006000800d02e526269a184328b2316442f085df010200ca300c4830aa117fe2d890a08adf18042b785fe917f178ca6a44ed8e3a13b445f8926894b12940b3401f803e33e24c3c01f1609261600f8d569307007c69d4981803e365236fc01f0dbd25fe00f8d6692fb007c93b497b803e2ff23a7c01f0e9d119600f846483df007c0f74819803e2062110c01f044125e600f94b692ef007c9184607803e181a380c01f0e0125d600f951a92e7007c9f94603803e180a4b8c01f1e0d25be00f8f1092db007c9ff496b803e53a24b4c01f29491a0600f868092cf007ca484965803e30ca4b1c01f24b9258600f92ba82f3007c0bc495f803e43524aec01f2241256e00f929692b3007c91a4947803e251a4abc01f22c1255600f90828e8b007c3a2419b803e066a0ccc01f0331254e00f90668067007c019459f803e167a4a8cced01951386362854509c1253e7c482ad1e9525060a486b519b9242e63885348303060424748e38f361aa23d9c2371e9d0ffe3d983fe91bf1ecc6c648cf8f522e2229cc1e90a7122f60248988909f1b145c34769977a32c23b3c04118011d462da88de8e871f0c85e472384a2430a04ac1eb01291c8605b8c9a8e0b02dc69246d3816e35d233ac0b71861183e05b8dac8b3302dc6704567816e31a22b1c0b71b610ff605b8d8a8767007c18e80fd1ee50e9e1f593d88727166ca4e4275808209d21b7c247236d0c862b2941285a71994427425b8562545210fc1e1297d07fe8b393e88303155423c416ba99e3c72076c5ad0c8900be39b86188057044445540279cc60bcc729401d803a1574013401d803a009c332950b003b269400e826f04da009c8b280fd05a6273200ec02700560074076816b0f7e442412d83a701f625b4013802f04da00747c08e6303fa3ac42ac818c82d703b4137826d004e45941d3816b133d03b6137826d004e459407681ff0302272a0ffc2f104de09b40139165005600740ff80fb06de398a076c26d01da0f447c041ffa212009a076c1ff004e03f410f89810ce203b41e58975241e0e7c1cd838712b226144b4896f051a064437d8320843f0bc4137826d004e4594919816b12e907fe178802b003a03ec4be83d10e090606178826f04da009c8b2816b8ea23e02076c26d1f01009e07e802701da0b4c13681811f0103b64e6826f04da0f040f281ff019a05ac07687b303ae0604920897c82d705ac4eb41ff83021c14013418181da009c178816b04de09b41ec83dd0e862c8c4ba40ed804e05ac137826d13b603b41e583d713aa2c8c4c340ed804e03f413680ed1332183c14689c70e4248a44ea40ed82d6276c134838907420e8c2b3402782d609bc13683b3004e26bc076839307b60f040f2896c81db009c4d783b30302166c2c485970b2203b41d0895c81db0e2412783fd11060e8c4d587b304d214b44cd402787660604134826d062628bc0b580fd07da09bc1c483a1074607fc10f87b307b603b433a8ceb12b226144b7802707860f040c886fb090a25ec39c879b03ae08d42b18c57115625da10fc269138e259c500824f0f6e087c20041ff84d207fc2b3c9c712ce280412787b72972087e296888283ff09a413683130c7a28bc3d981ff01da0ff444188810ace23ac10f87668acf09bc134826d0e721cf41e18961136e14b44e9421f945e07fc10f80ed84a2093c4a880ed12b1087e0ff821f0cea25ba10fc3fd1106203c13782690d9a0dac0b2867512b2064454441ff8f6609a413683130c7a28bc06680fd07da09bc1258d69110e21fc440881b11d6159c3b386cd06d605940ff821f03ae076c1e089b713a6197c37d947f13a1159e137826d0e721cf41e189cc879302dc6a943b382d6267c1d3c26904da0c4c2468a2e87271da44cf4181934a060451780f912f906060b5818103ea33ac4fe89d7134a27346b4888111d61ecc0ed826904da36341d39240830327f4137826d078207944be80fd02d609bc13683c103ca06041c9872107660a3413483db133e0f24188848d075609a4135826d1e123d442418f79222e41d44158489212e3dd21e4c16b07b6267c13682691ae50ece4dc83db12dd0e4e4c883db12d106060b580fd0726060414683b313150e4e137826d078207941e187390e42009c13489b9133626f44b7824b07250ece137826d0782) (ReplayFast.packedGroup 6 0x11c6989265112e202444688990f922fc43e882ad19aa118424984330016003403580690002119c4fa824703ba033c041856117e649ba3e8c2f7008e1f440a292651a611f460a287d1111e1f2c4148d191a4e34c46118cb5111a226469b80cf009e349c2408d1f09260b1c8d4871919e520a622780ce90470b2c8ac47d198760bda2b5c04321e113067a182f6896f01cc16291c885ef345422a80ce847b4bdc9ce42318c3e124c06787a70f2a15b422c8d310d422fc434989e3104626243e8800b08d1051622c80ce82731acc4d540cf827232d460b8231047a12dc0a293a70b6a102401d8261089a346403382f709c6140427791ed18e6223444b830310123224260898f1b76033c9d144c189de120468f8d2b015e4e8a17bd14b03520bdc2608c9c85ef04a44a5423d847a31520a2c03b0e261cdc0a24231982e00ec11882f71a6232245f882b1039e20a49c942f78e6e114c9d38c908463305c11e93c10462316c63b8453088e34c46308c6b05624c9490d8c2284630bdc6c18453088e34c46cb82311b650bde01d856b114a0c0c41988070fd60bdc0fa855b01b2036c008816f0352022c29a87130e6e34c45f8921c85ef229441687cb0ad20bdc22984ff08f634c42af8bf105621d5c60e91c10c3e367217bc8a510661fac40385af060600ec2b482f70eae157c27184ef1af6103c0a589bf1ade27249ad808502e526fe9c78cf7121e35da17bc8a5105e23f42d782f7238233dc30f938f1add263e6dd90931b8d08f611e8d2690531c4c90e44c1a90236ac27b938d1b6a33c46a044b798ba34c211ec23d0906347a11ec489027215ac2b6823d1a62116c8ad8e15098230ec25b44c1827232d225bcbf118420ac4992882d0f9630742468d82847b122468a8c17089a346409c8d03096e32d48b88897106a425c1788809111a1f2461d8087011616d401e8493086615d427d8011014e1fcc6448173047a13ac69e44b7898212dc2268d18896f263c44788b3092612da3bcc82d0f964d622bec5850c3113262b585692249130e663938518f9127601d921c893715ac2b48d3d14a21ad435989c0846304a412d41d98076318a0a2cd3117e20ac490e413982720aa4164842f0576003c1188d310b4e011c204826317e2158460b8bf3137e08f469e84eb19be4d2c44688971126223c41b88b910121f7447487cb051e42d404885fd0bf619c408086fb035206b40d587130e2e05148a587c702ea13bc0ec8d2b222a53ac39d84c4847b13dc28087311a56452c0a584e7268908c61b28d15090e0d8c244823084732f8c2cf413986ca08f411c813906c608c611884ff09de27dc6c3423d847204e411e8d310f4e1e743ca856d09120d946c18d4d18421dec6c3876309061a846bb8d6f0d262c845448bce847308f4698842f027208e41b287950f3a1dec24d84e309de12745078d310b4e10bc02387950f3a0d943bd849b09c6108444988e9112e2024446814108121e9c0ba84830d42130c6b08dbb0d664b041a083591a8d130e44888fd098636846ac8dab0c3e1d8c98644c3912623a44468bf10d6630bc6a88d550c3e1a4c4f98826893b169c0238c411b8e37046b189390296225c448880911fa05d42418db51b521a4c852861f07ba191224dc36508320d8c2b585690abe07d407c90e706b2161441484d913ea13ac80342398272126c1b1836504631e743ca8231047215a46cd449b847a34c4204813917e2138c28084ef0936300c63c8c7718de24e4359888d09fa313c9c794388937126c9c7823d1a6204e4204850109de138c261888d099226fc2178047093a052c1328cf289932fc46208c37187e304c35984fc898724e46a48c3e893708f42178d310272138c28084ef093512762778d2a8937011c4ff89bf1272223444b88090fda126c0fe81750022052c3f883051b75126e45c88990b4e011c5f88bf51ac235446b18d59269e02bc30f86b30296132484984c5098e130c78181730f5e1d6412381f704c6126c66a4139847a10bc69883630ac218f42409159090e27ec62a81390812169c3bc84e30a0213bc4ff89bf1272223444b8899117220245488bf51aa2358c6ac80af0d66052c2649093098a131c9c58f030f8e1ebc39d824703ee49f40d586f90afa098c49f893711c211a466a849d044d2a460fe8175141f052c69549ff9836310461b913b222627fa3bcc363047a10bc8ac84870272102462a89fb046208e410a85c30ad21204698855f0ef219949328289111a225c1ac9139003220244148cfb275e283c4df8c1b188230640fe888a941f1f1c132826719e904e61188239042a15b42408d31048231546a68c211ade07f409c8d77025228245078a89855e124c69f423d88a608f23d1d15f070908f611883630e6e0d641b285bd04d21e54202823d03521e8a4fbcd4d1922316c6c192231af51e8e6448d151a7a33c4684423d8f4e1e7411e87950f46452c1d484ef070a1b2c2f089f694e719443534a53829207f44fa4a519a2a43c469e4a2f8ab614d2500c2c326e127fe2d38c2893fb00a417649fb93f6011c01e8c0693f7324401c8c2085ef0bdc83949f98602425a4fbd15f03a21a9a0b8c04702e127d6023937c93e3010496d49ed8e6e073c1d449eb825217d24f4c4f513c30d6c36549df8b664e524edc17f0065274e35986b513a6331a4ecc56b0ad2)))) (q (q (ReplayFast.packedGroup 6 0x2a825fcc3c522552fd61d593ae86bf02f41af820d00f611825f9c1a7028d0d561aa859e97e303ac2458959179f418c22d45c78332171a5dec7bf19952e263b984c292b700744ad4b878986167a59ac2c123992c8e537845a9643169c9914b058b522a462fd918111e5283e2db801d0c0a1f0c34e8a0e9513097409e4a7386fa4c5a537c389262d294603285d518210d3e0258073277602f42c5834f05cd256e4ad83c694730b2c1534a0f86d2167a1a7c01d00660a9c0f4834f093105560aa803293ff51a42de94228c0719643288603003d06ee0ee873b037527ee037941693ef1d3c4cd49f387e20d2405c803293df53b47ea49eb9e3a39bc17f8fa893c708bc11f813c93bf2584065803293b31e443d086a693a700fc40387eb25cd273e0ac81a6939316cc8c1489d91fa22724e0c3e510f21fa24dfc0e1006526ce33c8a72935700fc9b680d8933718d423c48458c422112208c3f1082205da4c7c13d19da058c4b0498386b20c6a0f6c1ed117f07a4019419d833a058a44dc485113520869bc94f08ed744fc317848e8e670b8c0f6920920d90d0603d8077028d0cfe275804519be224c474888d0282052435a88bf13be1ccc19f41f7856247ea034c5b100861ad4205814909d642546788829111a224c12390f103ee050447492e506821b6c0c8873d0f5e1dac82f88eb04ca01a4410495f8d66131a4a6c03d13d5252e038809700de0d7a49ac3bd028d22fe2da8eae911713ac8fd4857809e3192414c4eb1116444c66f48238236440a409c0c5028d1f4612b91848f573c947ef82b11c511e9e2d78276800300044d9479d8002266a3cac00124991bae00086ea8db3000445f41c180020702218c00108611b1e0008d5a8c9b00046c045ff800236222ebc0011b1d171e0008da28adb00046cf45698002260a2b0c00113dd1436000935289f700046024279800209e227bc0011669132600095288173000405c44c5800254aa261c0012a4113060008e4a896b0004957449b8002334224bc001217111a600086c688cf000494d44618002257a217c00125410da6000922486c30004891432d80020cb21afc00121350bde0008934859700048a142c580022532121c0010c99090600090d08463000483d417780021eaa0a3c001048505160b69426819f0004135876d0ee6194c8a1859e80d7051c0fb8174801f15d423440018002003c0a2835e801f000417b8419019e003c0358c45270a29bc63c850d028a1c4c698842f02ee2fc4a818c4880d7051424184e30002349c17b8409019e34c4644842f0b4e084c246806b288205541208cc10986333465b86b7089e08c465e42418ad200046448213091a157c17b8d310f3a1e5461d82ad02ee1dea035c00119120734067400f98aa0514698800f05ee13040bb804900d6033c20c82c5093501ae0008c88801f000417b80cf001e169c2d685b11a6201ac63e8823194d01ae067806b059645649e2406b891a3332007c4830002349c17b80cf048232242178cc10836223444987c9113223a40078cd502ee124c667806b0db20b16389850c801f0bdc6938001085e106c44687c90906330406793c9001d090606784510906012c0008d2705ee1e9c1b084f1096e0db41208cbd198231f4261841b092622340a08899150e46a465b8cad02aa02f44bc4241819e12dc16287a7048243ac8364361819e1144000846106c232541b48cbc88c300046408cab06d30da423043618906000406785d708ce312c165915921d60bc41b0849708c232a46538c83191e26bc2644497800213dc1b48ca086c3033c62582f1059643ac2418001092e0d841b48c8d1932320c6b68c8e892f033c16590eb22b2000417b840908c2329c6418ca9276e323a233cd2705ee330420d90ad2791118610980cf0f3a1e542b482cb22b242a2035c5790aee11a400584328003033c22c87d105ee011c6989265112223f4000845d271e12042418461055a119c275806a88cf0bdc2d38d27092e12d42338dc706ca333225acc4906ca31e224bca3906ca32b2230c0010906120422e8d2705ee011c6989265112223f42d3817708c2371c63c8a3908cf1a4c84f44619a621184035c001090612049c782f7008e34c4932889111fa1f44067806b092e075423344978002120469382f7008e34c4932888f0f96169c5f885f90bfe1a4c35a89d888cf0bdc2d387130bee452c2778c6f19fa427c6dd406b8002117417b80471a62499444988e9112e202444688b90b4e033c041814b0d66424c26294eb2902131c12389050326204a000cd1f1a621f44067846700023354156800f889e32f2000c06b08ce125c69382f7008e34c4932888f1166225c404888d0f922fc43e882a90832033c9e48493001e118421984b900e60004247811f0352465a24bcd2705ee011c6989265111e1f2c44687c917e21f4434985f7199a105466a817708c2124c6e384330bfe002c2bc84fa88cf01ac067804f0f4e1e5469386a105ee011c6989265112223f444787cb0b4e2fc43e882a9081215b469b8693214a187c32285f905e20a242c085c710ae34f468c84970926278a035c2f7008e34c493288970fda1f4415480cf1a3e01ac8ac868318aa0bc405787f11a1d01ae0358d310fa2273c69382f7008e34c4932888f11661f4466a81770926333c4e98f030bee12d2035cd2705ee) (ReplayFast.packedGroup 6 0x3e9a301c68d08962a4225cc13b1ab212e456180270c5e48cc00e82f119da180c2db869f0d3a18142cf8c0b06d22aba301cced28ca50cc25c8ac3004e18bc919823905e2238c64f8c0b155e0f1430193e50d521f041a183a88c0748cc00e8ac304720d2c301895991360ea2459c3c505c6256225cc45928662b0c6768d09246608e4346811f11c6113c22a8fad1f4a3ea478a802705e23e8c8b88d55111e3d4c45993e50972316c24983a91f4e0df45fc4c0b981650c48dd4d759e1e3cb479487e11e5535ce11980cb033535be1a184989ad73cbc6ee8efb05f238126b3c5bf0de521561f9819b0066051c0ae83848213042442a4c8986d646141ab4bf39d4e3d547818f6286c30d845f94b0b89861bca385c70b0bd92c1e3858c8895f71534277913494b7296c57d8b0b13462c1a380c67f1e81104638084109ac706e478b4d61a1f6386a6adce691e2e0bd47c14d598cb62b0e56186a48dbf007436f877a9aaf0d641c24d55809217541568b209a8316a401d8d408333066c0cc83a894a30abc5284d539e0a37f2695d2dd1a5535462c0858d0de53506158913299d3152c23c4ac38c262b0a606cd9122092b0e2268ac28fc3124c25c87e123512b0e5618fc508a62b0c17882391a82333c7918fd50d1a047c7de9171111e22cc25c849309063f32561c44d1aa2114c1788d4119d218343028c0d05e235045618239199e3c74346811f1aa611646fb4ac39586354611c82f11a82333c8294ac388a60bc46a08ce90c1a18145618c0d932e3004289913f021e153c26891cf0a692b0e08f868d0602354422c8ac31f4a3e9c6068fa29587387c70e8ac31c352e5e0758b969aa73c5c78c8c0d1e3535466a082f10472333c55c4b9781c206644b683a8816b189405a849326ae4f22561c4931b2245c255ccf1d1f520c047ea4aaf972e2ae455783d3158530362498c0c9a9b18dc0bb4d4789264d3c3f084b89a83116409d4d3f818a00ca69ec3bf18b534ee6288d33060632c269bc35918e134c680f90051dba33c47f34d2b85d20b9c2c18019051131d67d68e19055e3d4a17ecc7505fa449a68fcf151f5a38641588d1e9a4f3c547d682b11c31226e1a183848a2f031417682eb03d219fc4bc42398a2e474c050924b23b2194430a88e311360f1c11c8d05053245d244dd1d301de48cc44d82f116652ae61e583d91571295e4db8a56972f0f5c1ee83d1172d349667782fb1a65226e28b811f0d1a185405091d90276122c70c8fad05523e8c01e85a714a20aec7a945178142185465c86150d4a474c44d80a10c2a116c1678517235629ba28bc0a10c2a116c167915b0a36149c471924b1a4a1a948e9923318f634141e293670a2e0d6c1ae83f91805349630a80a119723e8caa38f149a3f3c547d68e191f4a16a401d9132960b3c547a98e1927c23e8a4e5c5d513952a4678a8b051f4513c678a8f531f4616a42ea8a90869f13c41a742f399de0bcc6584d19898611a41b54d159e3a0bcc7c24027a51a009c17f82f91e19343e78a91f91f45342617892f31a1124ce4998f151cce0c0c7d7402d8f7a00b2684ccef251e3142681c5a70b463ef267ec0471d3d33ee2d78df099f33c748fc8fb699ef064498292aa99eb08ec324833499e70bb4a9385e12a5933ae38683848c7718ec2cf4ce78b6e32f2670c49b21b5335604b91e499a32bdc39e8b1e999f16f48734ccd8f6a1c7a663c7af17d916d62d885b523e63d22660c4cf0b3d05ae9dd816a991b478c019424187e205dc1208c8c996f1e6465b4cbd8bfe199a65bc63b0e1932d62ff8754995b123c23a855e8d471ef4351476b8b26162c22a876a83834a1c31794310381165e33086530e1916262cb85890ccd14e668280e10a71069e01081a6995711cc45548e38f1e238a654c45b084a14d2653c341053d14e629c803299431beca3a4b2396460b3a260d315045a50c42c584c084f716a413d4c138e1a05da608c021182103a60748c12993b0c9c1c24c9b8cfe0c7407e83f50f821c040bb4c99849228720bfc97b02fe53da64ac25f07520e040a347cf80ce174c3e74c9182c600ca647c62b191b1d342cf4c11802e304260fcc1f0e16167a644c43d0bd9135627786ca899f133c26a8534990703d402f4c8183fe116a63ec74f28ed31e62c9876a98ef150c2894c6f89ce13ac74d496b82c625aa635d4b30a6931a6948851297732ee4247470d8e1a1c242cf4c658a42456a5c5ca9517162faa2e3c31d01fa0c9c17185c698c7325c1984c618c5e167a0d3c029034d317611a823b07664e0c8774c5b8e4e1cd40bb4c579946160c8734c55803a1d1460b4c4f81765162625c22f047e04fa5c9c0c102392afe55f83d1172531261298214988b00e49d94c41a2f605d261fd3c711e130de291845a986747149b24c31817a30a624c82e69843102c206900892e700743de89730ef525d611a822d12ea085260dc5c3273d17a62f48e50983317fc2cf4c178dd20a0e3dd877a84730074141823898270a944bb819b028d30460118978981b16b46c88910980f08441058146980b00740878c051309300e60183d907ae2b2a602c67f2356492c1b48c7a98072eb41ee8aba8d8f0b0c8af435f817a0d7c92f44f18cfe330c025897907ea007463d86c703d2066c0ac84f1078a1e3c3544c01817a18e4895860108f12ff698483d707b2)) (q (ReplayFast.packedGroup 6 0x169c46e478586061e12602c3d524d112d631484b492df00744b7494f89e64bf23e0c4ad1b7d1c06016844f08b21c0435492010b92523c10886830f820ea44ef92bc8dd73f3c81491a91f190bd66ad8c3b14b20bd44a742118cbe523a105c21104161baa594cb290a6925062d283ad1281287e00e83a90e1a281250cc23317c528161d48b3d003a013c8ab81991aad080650f8a09143208045024b3d803243da552caa516792fe605e933117e300cc1aac1e906a92d8e310895a96a72ee43658cad0b3d14460238510966f4be4170943a965f3c6478d8efd1e3a02d478644f9803a13e2579c9070cf2255c90f831b062608a45f19330958733a42474aa1891e153c23c46038d7e180a0bcc01d02f231224a8c03312c225421aac01d06aa0f1a54ec15d028d10461a583c2805b10440164a9ba6b648ac851441188b21042531ca6315e60f6c1e68af894c72a8454d8a9c94c30d241e049ff9fbe3c947b18d551f7d092e1259202934b2c7c52f8b0f160651bc54f499397b22e6c1e78baa86ab0b841aa83c492db0efc1b54945a64e2f8c89f463ba62e0b3a27cc9570c7512e606282ee805b52840164411a3ce00b21dac3391d3908e660f8176805b00b41d083b4805b08e401684f909721854208486596c60f3c59b453994c2298a208c613082113e61c48ae2897312e4a1f86a4897302841da4411a4660ea21dac23915c600b627c838b00590e6678a83b51ea500b620884f9055200b46679432805b14e427c839d09f250cc1cc8239005a03bc29884b88c071af40b1456995862cfa29cc4110c0a13e43019187021a04ec3b4945f04b202e434f869d0b6e03ac328801d0b3e00cc0bd8d188823180c27c91890a720aa46df86030ad10e66154886509f20e6420848658c2614e630182a90a723852301c09f09f32cbc432838709f219fc301813b28be492c11c8b5310ca0aa44b6826b2a0a03bc6df8017004627fc2b484532856255c1a389450a4e4a9c0c68d78928b1e6c33f9453078e25124b6c67b0cf21e841c28d5717d209bc70a88a78c1a167a301c8650472180ca3289a512d9180e27c867f05523d043d0886517d20e14137942b12ad13e6432838709f2114c4328b5309f2180c15489ff027603840758239134a264c07788a7053600cc2268b9f0a02140c95e4b9f8a6a157c26992a6949f13bc281819c914f229c4328b5309f2180c15489ff027603ac11c89a513261834077924b2392008c1548dbf0d4e293c6b78944949f149c953818d1a864af24a2c53509c62e8c45948a790ca2d4c27c8603055227fc09d8239134a264c302860d01de17bc1f9868d023e1a7c0e8848509161c2426184c5089a09049538c7b0a6a4af42718165167e229c4a249938c0a04ec07580e128be2fa422694a703a200cc4ec83450709229e5558a4f114e2a92459c8b31e29180e22c84f88a731a948ac813a89f313e429c85699972116a29cc2a909f21a9409d91591c2a21941be924b11c636fc8d58cc3078a4eba27cc6a509f208e4900801d05521a0c3548c9f11c62d4c43283f30d1a047c04b809b0c060a742f58569026a04cc2428d0501de25b424580e10a72051c019815f254e14d42718ba3128b35d4459cc731f4515a62f588650136025c2c68b5328ca145c00e82a90d4a1a0c64f89df257a140c3c5817f031908f67d68e671e2a3e04056823c8a2f33b44c9855b0aaa4554a8c434f869e2cfa27cc01d0d52251415491cd23561a9443288e301362e9428b88b3275e00a400e809707e6043c2b48b53193e508c4c28683089e13e44efc5011a96546227cc347257a1b2c27c818c8f671ecc53149458d4a026c04b8c9f10ca508c4a281350266038442a4945a8ca33b45f4889b070a167c4a283450c5a277a0f2c1e703c92d4e1c68865a46608e44328b3e96731d249d74b2f8cb600b2208c7c104d62e7c8d5867f2a262e948cd9065082233ca432c2a907ee0ea43e082390c2622b435485290cfa2192582c3d5165d2b5e6df845a94d30f3459c4865964a2d3c5968b47051a219494f4a6194d20f3c5304ac3a85a2d72552caa507b62d4a548c17d030e00ca527d4d1149d1ece53483db149d079611b87b303ca32d24e2cdf9262238c20c2c18502f600ca4adc5ad15ae191a11ec0410479219643291628c07113c2f642cb857a0b2a25ccb5d167e2cb45538b5b19422d2225bc40d13890d3e5ae8a65169251bc553423985e208e44ff834e88a31694528434f9586196c1a744498e1a502a1a7cac30c060d3c925869f0b6e12e49198605180a34144ad8bf9158612e430185b7069e1a7c3028c051a0a08e4346811f1f023ea45488e191e2a11246df8b0505563d4a1a7c603069e46ac25b84b91586012c919801d012e1814228848513e603bc07081d1191a2aba4f9cf811f523d4c7d280b51f4d180e30184b9158608e417888e3249627cc3178d05150602f48ba8bf1078927ce301924b11c612e491982390d1a047c8d58f7b078e27cc5fcc0ef155d27ce78a8e191a3e16a401d8dbf14a23d4a301c603069f12e409a8ac305e234141a791748c07180c04b84b911c604d4025923301de007455783c7078608cc4f946039ef646ac25c8ac304721a3408f8f811f52180c6df8a91890a3e943f08fa68c073c542d484b91f522b0c3468f5302a217542fd88ed0f92180c7d284852792) (q (ReplayFast.packedGroup 6 0x1ae64c68b088703116422a89510702198c0678b3d1672326c00e801f089e1ae4026836706b60294037870918224d246dc8d1e9aef1a042574c1192ba0cd2384c04d0e1230449a48f011a3f140c0c647098f421e4c3cd86cb22fa44f235cc2f11a162f0c3328663070e00741fb87090b1a1ae4949929126922f8c11482352a661012384cd1f1ab62e7c1b590c906ae0eac3848e691e2e3b0c9ce81fd106221e41ef4709a622107c7298e9f112e07f443d83de8d7318bc4bf86b905e21c246adc83913ff39a401f8ec290734c446ad46b992fe199437286bb0d7a1ae429a8525046608ac10a848127691c261788d0b173e198c1b590c9069650ec9a483f9063a27fc24087091e2e3ecc41c8f5493ff43245e185f71aaa27fc988841f1ca63a7c78f889703fa20248494d0b9e3a4c447db49518702199433180cf070e326c2e492d5228e482c2c683571a3e0daa1c0c0cf167a2ce41c38c9b003a4a1c9d78d7712a219843df83811e8a332c1a5895c92a32cf49d79287003e2f84a3d939f228e170493a801f1a162f0c5ad896312a1342e00f89eb1a164a4a6bbc04d06b635d64bc87930f364b32685cd6f0fa2342a6b7ce731e420bfc7d642739aaa09cc6adc0431ca5342e6858a1d13be356c72980d1153d356e17f8c3b1cd1342e0a885f714b2394c74f81fd159d296617f8a5897bb1efc91b4b3988aa033c59c8027070e0fbc3df8405045a2f742408d0a9673033c1c38311003e51ec8a380271672199c31684551a17113c3804b398622007c5f0802716b617045e18adf96b217dc571496396b217dc4c68ade92a32bfc57143818f7e2cf41628b390f7e326c1f785c925aa4f94162920b09f61db41b540698e0a399c6858fa51d823ec47cb80691f4508067378ec903fa1122067c2010d06013c38c8359019e0ea467683c104d2519404b836306ca170c00f86550cca1c343e28d5707022cd42c682cb0eaa15140ce854912a10e068d7879b12ba1b2c267848112a108f6941896284030ea41c08201062218bc178801d019e11545cf86650479296e1a183c50f32226a11ed4650432198c386889b174508061c083a9019e007c22a844f08b233b4100940d0176325c6ac4201a8ca33b41d4811f04020d6c63883850f321e8451783c5192e08f2100cced07524d946ac939f0b7e0dac1a18a5b17862e7c1008ae294b72abc0a889df9e2a30ec7d14381870219941c0831127ca0ea400e80cf003e113c04d82190cc6296c4ef4ba589ca3c7a5cfcf1526223e8a52dc503173e06324efc3f3257a14044c4c7c51615145e064803287030ea41c183f30702033c05d856c870311541d4838106fa0e0c039801d019e047c00f8be128f647345d286670b0a16fc95e804d089e33b428b823d13120b8c0bf803293134ebc281878a847b009c1e0823d15c62f0c100c20115551c2620d8c3b111a3c6477e94ff1e3513c678c93c91e35033e06786830b86195450f44499f6e3e6c7eb88291d9108062fb8ad4819f033c1d4844f08aa116459e801d003e020c22482f10cc619543328bc30e1a277c4c4835d18e20e14119822b042a1404379870917c64a441008a6315aa35542fb9311156e394ca628e9e840322cc0a88fa9040213c42598a5a8893033c2278455003e11246acc02709021c0659793111f663ed47aa8fb7016a3e0a224c3a9167a007431793af0e0216fc22486669aab3d541568f169a970dac6a1c4dd07f12f0e7dd93111e41033e1d485c9019e198c3328bc3166a163495e8d1f8a021bca5e1c01f019e19943e283a90b920fcc00e829d12fe0c449f28d18819f0ea42e483f3003e2f0c59a858d28f6033c95e4bc38b92007c5e183a9053a0df400e86530cc253242cf4bc387520e0c1f987c50bfe199c2df92bc94334b5c03992d5021e0cca384c7090b1a47349a48a190709290e2fb8a4309662f0a687cfc31ebe3f4c7c480b51f95326e00d914c9313007438692bd06d60d0c1a393490b3e1a1c2f649599b7e17ac0ff494182a2343a380cb3d0d060ea41f981c1275e0d0c1b5804d13be02943d092828c4b1ad4789437f9f663ed47c18fa31f323efc20586251281007ea478481003d01b617a8fb31f763d5473485d3055a537a00fc70108b2327c471948f0422194432c802d167a007c94393af0cfe326c84092010476256200fc45506fe007422c948f0cb2007c35682110e021a0c036437f8e02523c10886830cb2116400e837f07521f0c11086ad00db113c597806d05eb0bd4988406d84c23eec7d98fb51eaa3e0c7db85a90816174c249806d0c4a26224efc04d014a0d6c9ea437f8e02523c32c801d13be255c5f481a50a6a0dfc4b349df88b2238c1f98c9f02ee1c04a47844f0bda277c0e891d117d214d4277837f0d9533ce115821486bf4c541af494b8042252a0a2c2470289033e33080ce893b0ac424e4ce98f5e521a4c2c01d1309260600e89809033007440c44c1864e1302627c02d189d20a6023882880d700fc03544078f6e101a4bed2c912f9331e27594e692ab00744aa44118e9a104265cc3092909315e3da8cc698370c2462b47338616306a089c1130e65074600e81d0812b1d2c04a4cb5813a0264656c01d0065195e32b864f191b00742cf42cb85160b2a2b2c56524d917d601e85f498870fac6214c7b83d253d260fc02d2215302e1eb906891bb) (ReplayFast.packedGroup 6 0x113c3878d370a4a4f9409b8624819f01a404d831b050e0c5c3b58a1e8137007403484f107de0e1c04d804f06c60d641448583019e4424676946504ba2a249b2898f1702042c0bfcaa11771033e27883870136013c1ac9173019e0a242c1845910ae0d8c5cc8069003e2cf417582fd15be2d6a067c59d167a326c1d988dc8137113c22c801d00d2007c499857d173e342c247898b0b92025c04d859d28ca097454492d5132e1014085896111de1e440bf8839019d262e685857d0dce124494892d511de4c4441c8f1923963bf2477cfbd1e2e39a47d98c1111dd23766ba91fc89e301a400f84f108b2113c4bc885706c60d645e48b990752013c1448581166a34dc2c1835906c6007c04188dd19da51949b28a5b070a0ba498d82fd17463ebc4c5871891bb013c1448583003e2cf450280a505d61e8403782fd095e1722278c3a900d2007c22c844f252225e4027885706c60d645e484f11732047c4d18b5920b21a4c73a8fbd11ba3b3a4d1c2fd091e44ac45d851292f324cc2be8d0b16b21a4c4b1cf2326223ef24a0cfd31ce622c47e5471996822d7c53389a316a1189663b848e8b93258c949457da3ea2f0a278cc9b167a02944bc87a127a90fee2c6857c870308d483641c1879e2bda036cea71eaa139c7ae406980d21cc4036415198f600ca036c15100d20e7c0368713038209a41b183590616115413a8ced04320f041c042759f463ec4760935f1f2d070622c81510136025c034839f071a01b4178852f0a52115422787270e6a278c67685ff04ea09b410c8b9f03820d6c3c5866509e24b541778be3078a25fc3cd83fa89e30b645d141c180da0bc45cf826d1a164324034839f071a1c4c6ad8d4b03821ab42e4866312fe2c3c1fd8c110f3625744c384f08b934b5416c838084eb047c50c8274870319945d1427384da058497c82df0065054622c8150838307047298f250ad63c5a0e0d3111cd227c47df415180da199464d8b3d003a01b4034801f02a216042c5858d03821ccc227838107f61e6c4ae868105de14bc29484550e6244d4864827306b64e048a7438199360e342e492d505b20d5c398836a8383007c0a8858100d2163464d801d089e0e041fd81c10d020d941b183590a5e14a422a9135179217061fc82f4898b2ac456583cf15750e0603691570621054659e801d00d20e3403682f1003e451c262862f0e661b84227852f0a52115468590c9173e25fc0a88d4b229e3c049a492750d72304441c838082a31ab403682f11786342c59e80690e26007c0a8914f1e024d2493a82f482a3356c5f981511e4a43c478b44c580d20e348a38c9b00da007c0e0804f198a0d948ca807500de11541ac8363003a1c4c5e4852f0a521c9c39a865512fe1ab45f984c50f361a2c36584ab08de136a262c4af09020bd41fc84c508cf33bc68b80b51a350bd65ea89c714810706188806c82a3175415689cb243a0104726406d88b201b209ec5850ccd01b6034813d071a119c03689e30176054464b874918b50546034813d071a119c17a806d80d204f4374838d08ce1d5c3418713003e01b497981c124ea11540a886b90b1327ac6854151a19230440a88a591ca63c949448a3f11263a7c474835b0c4a1b5a036c069027a1ba41c684670eae1a0c22a80690e26113c864871900da394c7868f170a5e010c9448a3f112e3a7c3f6914f004e07d497844678f761dc4162413d88ce007ca3d868300d20e341cf9147165e18bc9cf85a10b8216244ef813d183e095429789a4827b31fca18813d04aa2ff4571458980d20e348a3868315fe3044227815114b2394c0218381890213c217ac11f0d06115413ac38105ea39a478b8f831aaa09d217ac41305ea394c78680432512225c3f68027265d119e64d8b3d003e51ec2c4868300d20e348a38b2f0c5e4a1c9d7939f0dc249d42d085850b82113c2978529231a44d4139804d229e0ecc107846684e70fe459c894115fe12046088a5909e23c841398838982335547dd44f1883e22343e48a5909e23bf252cca5926212ce635c8cf8965f007ca3d8069071a451c3418713089e11540368481165d033e20982f5083e394c7868e9f112e02b40fe93a880d311640678b390d0601a488387930f220d641b185c3009e09a42ce838704ba519409e898f0caa258496a844f0bda33025e4c2011f5123760fe88dc97332f247d64b39819e01a412e859d1672441c3c7801d19da04f40859349078a0d2404d89609673033c1c380690b3a4b5412e813d02164a1c22a844f1ab12c262598b988e333c947c68e7718563efa1c0ce731e424f8c5e1406987021a0c662806f00ea0d641b183650c7a007c38c845500d235ec1004719819e0e043418359009e1c642c38cc500de01d4332836306ca18f400f8b3908b2115403482011612347c9494b0996122f267398ecd03fa304259ccb3907021a0c662806f00ea1994067835906c60d9400f81f522fa1e4c2438481095e11249498459182217dc5ea8bc9291a2fb259cc0cf07021a0c1ac8cc500de01d41b183650ab61094341804f0e32455c31e801f00d2080422c8b391af7347c35c4b398b0e199459c8d1f890212aa59cc4250402007c59c929298233eec7ce8fdf10523b3259cc4811a1e2c262fb8ba117da0f54567495195ee254454f46b98d722c6a4a8c3d5163d1c263c9897d2691)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c00f8133026a025c025873101c20334626801d006605641b5406f81f6013e04d80710a5e007c0258c9b009e03e40c6404f80e2026c10885290a5e1154178801f0096029464d807313a6013c8ac8cb906b201ba03ac6931f6d01be389873104ea01bc1978075090627ec6878d0306fe281437584eb190a1384764404f803e012c052807100e6026c108845505e21c4c246889d009d07ae7d48fd71f363e144d78fd4813701c4294852f08aa007c0258c9b0e261cc41c6809b06c6456414483590b0a09d489a83f9161e1b741fa82bd25ea34942ed409b88aa007c59e9281019a31341054073803e012c03980a501e201c400f804b00e602943988735071a4b5450c9173058a07ac05e809a80e31154038441b89224e6218acb730a6907ae099813507ea11844c7407183d6007c0388133026a025c025801d08360ea41f78314883707ac00e801f00e204cc09a809700960fcc18ac231137d0836023919083d701c400f80f100e207ac2ce838725aa0fbc00f8133026a025c025801d091a0834a34836506b2306c2d080e1006610bc18a440392a6113c292431587f2113c24189f31a1e0dfc502841b0dd6223444987c911d227c417d876329d63e1a106c01d003e04cc09a802d009603840198159041a30c40f492e282b3056454e41eb80e2007c07881ea85673e747e58f891ada3f62103caa9157e39820f5c071012e03ec00f8133026a00b4025808307520fcc00e80e1172e00cc0a3842f03d20d14246820703d6215495a8cd90f420acca3483650b424c6c1fc84830056111468789f306fe2abc37542b3a0a60c520f5c3a907e6007c03881350266012c04b801d005a03ec0708033085e081c5cb848d028e07a40f5811f01060a2c201827128d216042c191cd05da49c48d781ff08f202ec29b8aab15aa2abc5528a630f6a0acc41f892d22d514de7d48fa51f023e9c82c87e0880701c404b83a907e6007c09a8133009600740708033085e081c1a2845f06d50c565e189631a161a4c18a4207889e4a9a07dc0ef003d01c607d8071003e0fbc1038503229d0a1e35c8d0a80e3271c00f894b06120a1c17880fb06b245641b2804b014a326c59e801d0422274c03a807300de0cbc2c383ef090627ec4f98d0f1a0601c4201837f0dd6138c1fc85350a3a54042eb947109be14dc50284eb0ec63ac44cf8ec6940b3f5c4ffcfc71ec63e3405a8fce8baf2c1c2eb874f02ed1bae375841a86ff3ecc76185d306fd1bae446889311221f2444c88e911fa1bac4f8876313a927c67ea8fc51ec24f247e6407187de01bc0388147080a07cc3c8854f0a8e2ca24e3c94b05e2007c02580a5042212344b1889d8906342c5e1807300ea27ec35c8c1126223c6477e8f1b214a22749e4494b81f60fbc36ec9f1003d0836829896317861b7468540fb81f6007c02580a500de01cc038801d06c60d6c1d493d5256a0fcc5f4894b040e453c4bf842b06261c34170825f138e051a103c04b040e08343ca49f1967a082c94040fb803e03ec12f822f0415278e7608fa31f6220a47cb49a38f92431c287853481f7007c02580a500de01c41d483f3028e03ec4d1853493a703e400f49a380e601d463892a70a8e53c207dc01f00960294037807107520fcc0a3807319362cf400e89a301f6274c65c82871aae0c3c1ac8a1f0f4232dc83e847503e5274e00f804b014a0ea403889a300de0fcc0a389c7068614041b549c7967a326c2a781f29347007c1f9820a931f28649b7498b8baa3d5a31acf1524223e8a318c6310c6a260e12188da92f3436c3df876d093525b626d83f886a70d4c1c248ef8a86136a46ec9ff008e010c7264415882a16a49b144e18e620bd41fc84e1226a51c462d484f9f6e3c747eb93eb1d9120e625584a9252208b411d94a8886318dc319843080d30124034476b87e6304a38cd253218d145e6d39290862b398438c4219877a4d341ab41518b16160c63c40cf8fda340204dc63712da0bb2034c041008a393a00fc09b00d2007c067836506c6145c0a884e308aa0fe418a8529109e086460b8bb882a3026c39b80cf06c60d9400f806913060bc40a845c99ce63b347ef8f9d1f7607f43b18cc682a31c4c22a81508a2f026c39b80cf06c60d94034801f13060bc43898c9b0a5e14a422a815107f2136c2a1848e82a309d45cc85171a061722067c0690636007a027cfdd1d9e3c8c4e58f60803f115422c809b073e0e34034801f12f2013c42b836306b20a248b98bc90b0a14bc294876b012e33b4a329365091e4ce40a883f905fa0f040674151803a03240a8912a8ed71614034801f167a326c052913500de0fe417a9275248e1c3e17e8b488dbb1a4c5ac44cb93de342a09bc78f130d026e22a809a819f2d2c598905881370074034809b13060c5c18d804f06ca0d8c06783ef026e2f2422c8b99089e01a418d8287062e007400f8b3d198a01bc3b584cb0a6a2a8427784af0f421e6c36586808997123c29386dd252212bc26593270f421e6ca2887d116a51b7694986b90c4a17dc1fc8bd48b93172448f86dd25b21d8c7cf45c9912a106c7348ec30afb07f44e945179cee3b447d08a531f7d04de676946504ba2e0428b40cf80d2026c4c183a9026e033a28bc625131d13c67d88ec109d63e8a09bc01d28ca33b404b80690636013c18b81370a6a123c5278516826f) (ReplayFast.packedGroup 6 0x2e5e1b581cf121529be10785d882f312340bc4a3986d620841fc46c594de36fa1cac2cf072a28e20bcc13b179a05e2360c4ab09520464a824537872e14d2252c4a507f2146c26e44a5961e43b470a4353a68e3eca0ffcf25268e3efa0f0c95903fd060628d915a82f30c441b1835904fe0d4c22d85f50cca2e5c1fc86c50a362e8c4ac81f51682026c5ca832f0aaa136426d86ad0d8200a401181e1070a05e41d4871317e60604252853701162c0a5cbc31104fe0d641b182850cca080400e8b0f05ea10e421d897f08220f3c0fa8977172a2e5c520808b15152fb6535808b15d907fe4aa858d03fd2fae2af93791745142e7db8fd31c42142c7ad435386a62f361b283108beb2adc2fa435386220a141b1835904fe170c271801d0a5e14c41d4836d06a623745e286650caa156c386875517762e8a5e2cfb11d823eb47d18f970b4a334a1a9c31104fe14bc29883a9050a170c1a9829d17392f0e72992111cd12eee9768b68975b3eb470c8fa30a163d4a5d4c295059d2e762938c808beb0bc47338fad1c323e047d180ad0b4e17d25cacde31c36385c4148e288ad7373c70d856b1c512d0611a822d04290d4e8468352965f3c747e982b11c4125369088f1c8e533d4c70c92bf1f450d4e4aa832f04760d4c1d944b19b7e0a7ca8f8077096101a66e48f2f0e52309c0348b411aa602bc4a687f103fa1fa43f68805112e424c20e8f32950b12cc5d44a07940e2a142598a9495af19c4472494d9bfe25345ca8ded055a377a084c28d0211265610f8c88822b04544ca4a719ece0aac7184755a2be2b5a2a2c6c50a8a1d524e2cf2f165e271450e934714e11c2e95a83a8888311043854b99815a1fc25cbc1cf189125363a8894c841f083c1048146951f2a3c04587b51456182c51245db958e2f5c5c1824718ae14b442885da972b382c9888df2921b1ed44868ccc971f07647564b8d8a6a29ec2af4b81893644725b9d00124223cb25b4c19b070929f63a885b30b5240ea53dc6630a4210f463e897e94e339540948f2c8f471c343d14a6d97562b1c1ed8bd883832c7c0e08b028d8b4de4a7883c307821b149fc44a594da29c453e84a514f5065e5788a5f16362c0c0c881969217242c1d445d9802e17625afcf391c820aac7bb4b538f321e8411c4b518a4a063ca0a8b829697151418a4b419c063d1c1578f0a967b51c468c4b39858a3cb2034d3111d963c9c2d98068966b0e9400f4b2f9e4e1ae48004ac5959e284c2598ac496531e643d087a50471271e9489063138d2c4e1c5801e9043208497c4b0da9e235e426f4aff963a287452f8af1163e0934674464794ae191a4fecea520663bd42728ee489f72b1c0688a40877f18dc1df89fd09f52b7e00d802927220a2256ac74f0a992b4e6378ef91d2d15a62b48ad3176e0f7455e4ad387b20f5c5694ac1a5f21d4ca784abf8e8a1dea3cec79d1577051c060803292df1ef44b786a6956f399c7d481291c3107c60f8855e95534a444cb48138182204a54ecd11187632c2544c571216e1e9a502c01b275906fe502848e817306fc05c925e950314844c744439626286c57e92a51619068e0d1844288474bfc47f40ed81da108a0fbce211e3a3f4c0fb8fb694f330ec7294a679f6e30ec78e45378a6e28d2221c1190885296697a8d4d1505295e84c841e94a708ec6b949cf953e0f7458f4935939e24d220bc41f082e2c82076d09901d928c62d693cd2209266e4cd8a8107a629c2119c0330466020611a80808fab16bc3ea827c847b19fc11e4a1f81ee017a50cc67f12f92816237855e936f26dc52b8a81079a29e2105cab7041527ee02c8b008683008c1a049f192ae1a9a4edcf1d268e3eda4e9d41f1bed272e24d859e938f1a2408d8336937f47ec6fb499f8bc2317a4cdc3d9079629e24c7c1770db21c421a0c02103e60d024b1cfbd1f460c14734494b8ca6167a0acc15906ad245621480eb00bd08c611894408f831f048ad48bf8c861ec4a25418b8316276a285c5d50a1522761a091c890af19c41468697122a0dea42ac10f28611a0634084a88f2b0f0c1e282e3117d1bae5638bab079a2e6a36ed0c308024aa45f545db97062dbc5878bc121ae2f52105c20b172a0f545dd45d7a25612b22d0c1a5254e051c2a384de898b123c2a4899a827b164c09e43cf8b4213145d683d5171d06060c083cf171a2c7c1468b7883032bdc5bd828d16d105fe0c0817e80d34c4403492ef1bea37fc3f880af204e0ab47b845a1898a0f6c1e68b9c8a6f29341e78a3089c33a8ca6b449597da29342598bcc809b013410782090f2911865bf8bb1175e12945c8442f8f924e621bfd4f106d50b1616293111ffa3ffc7b380b51f1d0b167948f0f1dfe02d4795427583ca0852108cb3b07b62a8a105cab7158104d62fb849480d301a413e40fb8ee61db43b5409b846633ca04bc4ad22b501ce242870080e3011c643406f83de1532027c4b325262f1454287b52a5d007e22c8071073e115400f404b857a321469689cb1961007e027801f01e201bc00f804f026604d4038804b00e60d8c297818d04624bd46888d0d05e64c44658407380e201bc027801f026604d404b8713009601cc134915910ae0d6413a852f089e1cd4070803301360fe4241842f1a360af497a8d231a2e02d4677409b81361dec3a48b328137300c5a4407380e2)) (q (ReplayFast.packedGroup 6 0x2f545c183d50df6064442b8b66845735441fc84bd0a8a126c3d6801d0b6e17bc31e84810d024a4c24a86d50e3a13b449388eb0eca1e043c1873d121a2ad40b68a7683472c3c58e8af114be2a7ca448b1e831f05e439b866509a244746a885dd07f616dca2690cf089a12942f782f10c7a0e741c383110a6a068c8be8257043e26540c387ad0f1e25f40b293890902303c41c8525031e0a1c86e9293092a15245458bd517062d4437d8857049a28920d1c4a506220b440bc8737073a14d41c3866509a244746a890cf089a0da486e839506d608ac3d681a315162b1c1fd801d0b6e18f42408681092a176c6c9920b1735068e02f82f107f209cc0d19293092a152636a8bcc872b05e4252866509a21cdc867836921ba0c44168839d07f611340b2835b072a2a2c5638247003a16dc240855f0d0222ec24a8c0517350e56252839d0f160d6c0b281790cca134439b90cf223a0da486e85350bba0fec2db944d089a00742db85ef0902157c34088bb252612549a486d519ea50942764369894a0c440bc8737073a14d41c3866509a244746a883fb219e113400e85b7072a017c1b5822b0f1e0da435c92750d02068c8628986845717741f7849b080a2b0411543958e6e0e1c0b28394845708ac29244d18736129609d81790e6e1c2486785b7289a007426889d111b61c3433287c50ed644742528359050a1a2c5dd8549222112962ad84e305e222cc281850109491c2617884d102f20b24304801d0cca25fc2808b9f0ab6140c1b5834b1745158678b8e1b03b23d52268c1790b6e1cdc33287c5003a113426888db219e51342b0852b035244746a887d10e6e0fec2db944d0f8a007446d90cf0ac2074c88e85dd039e09d46a882f10e120c2c5f547d19c323e8c55b8fb10c2e53f2384cb97173e13741fc8a6c8ac314d41d4890b254e2d2c3b544d182f20b2433285b705e20c4431787090c1200742db862f0b3e0b24154844d0e6e0e8429a84d11e0215843a5d3271071134631785b708ca2a742cf87c509a11c26164831105860bc493a82d90ac3182400e859f0592113439b83a1173e342c29a899325261254232819f0daa2e8c5e6855506ce1582268c4810abe1d2c268942f02ed1a2e1858d57050a294a31dd347196117d63b68ce08bc7007499380c917e115ae3b6877319c1158604d8b0d0a4913566888769242232c20f0ca4317a905e6a50848d02f20e740f0413595a2315c09a8a55049a2b3426a8a9e826b04d4504450b92aa067c1cbc3b3065d08067ad8fd3055e38820f0c17907360e1c1cb830b06ca0d641b1828503c20e7c22d83bb08b6199400e8b8d09c617d41009293087225fc3568a970ad507861858285179e078225cccf11cd107862c3839f08b607841ddc55b04ae14d421f881883c3116c21684810cca198c00e82f1171a13bc29381e1077612e40f885f504920acc5ef8a9509ab022c64944b985e217d456782b38bee0aca09aca11140604d450a43bb92a217d21cbc39702f20e1c1cd84b900be0eec8be82570fa2038c95187088777385402f8311073e198c332801d0902116c1dd850126764bf42af85350d7602542a6843f1a7d0eee18882d1073e199400e836b06720da435c8517086e10e429a897f0a9e0d2c58d8a9f15ea28745768af719a20eea25cc397062205e41c3839f0caa0fbc1b3835b09aa45f46dc825702fa061c3c9897d269212e401080c1028e30dc2b044d5803a199422d850317190e5e0bc838707362f3a1cacaff161d0e3e1c7863a83e3289c5168a4914960a342fb8f5e834f4c445754097812e116a07dc0fb0751062601e80471bbd05e6a5081790c5e0c3418582d104da19940c487a90a1607c438987310a6614bc294845b0bc60e5c3458dbf094e385450d897f175a0e340d38f011c86157a0d3d34914c600a40d38555041e25b20f8c1890a1619940bc862f061a0c2c136845b0bc64ff4345843b094e0e544bf81f113a21404281949483e31ea429a81c3039e074c286805f295220640f8439588b6062428581790c5e178c3cd87a1061609b4167839514e625fc28084d48a1705e418581890652385416786890d720da61788d0a83130624332836909c6116c0bc830b05e214042ad85030d8a0b3c70a89d10c6a1296a088ba2831319941b4852f0f8a149c22d8179061a0c2c13682f107ea0b6416d8189087210ec0c583359a3225fa0c4c4e322b60b3c70a83350d7208d4116818914c62dca1b4c45b0cca05e4136898906d24ca49938663094a1cd43938c5b219a323c21c8512894b198c0bc830b0f8a271458584a486d3262422d866502f20c34185826d14f61c4c39a83971b7e385428586b9087222ac4bf823501820da49a44397872e0b3a53dc66302f20c2c3e289c51b7e38542528a9d161512966df8b9706b612924e2c17906161b141674397872e4c5a4c4c48107ea199433189c50e6226224e2c1790cca2c4418684ad05b20c2c1788a7b1c2a0cd435c89c50e26142a4e2ce15172e27141ad8b4114c529ee1fa845b061609b483190ed0bd60c9c8ad93d314f6157c10792bc9623198c25683f508b60c2c13682cf052e0a64193915b292e25fc29485230f8a2c2c234836b041e2e32575cf171f760ac470d4a1b95d62bf4588928514352f367928537a6223efa1cac7a90f361e4c167807f06524c5c9fe83950a6d) (ReplayFast.packedGroup 6 0x1c4403d85b708b211349cf8027121901ee1c4804f09c60aa403d802906924ebc013809a80f7013c29384e30552097c1ab83f10bfe026c01383bf077a0cac0a38361126a01ec167409b954e134431a81fd1785013604d804d01ca0e6c8ac40e5809a170c138809b04ae16442ad853503ea03944fd805d0d062d0495184810aba15548dc947b027a137c1c38359130a11245ca83f90d722a2c0f08a8f17a9013624684870136156c29a859101ca0e1c12b83ef003a1574a3d813d17c226540c3817d0eca0824026823b128e045422d879d1c2a009c14340e58736026e2c8855b0a6a007404d83a9003e039410785c313f6017469b8b410aba215c3aa40e58a6a0ea40d2801f091603d4072819d08b60cbc5f085570629067621f851b12ee00cc1a2817d0339083e243855b01360ea4240855d0aaa179c06589eb03cb0b6c38440cb9a160b6c5e6409b891a16442ad8535041e170c1b18359058e0b245a0809b0902121c2ae845b027a1f143999459087e146c29081e5019625aa107c5910ab614d4139820f08aa113c1608549004e1c2431784810aba1c2c16d454996b612042ae8555027a22f43f781c5092a15245a448bd86d653c41fc8b48841f121c10742a7917a1dfc59f420f8b22156c29a801d054e009c684862f071215743e2899d059e116c61b86c5065214844ba83bf041e0daa153c5910ab614d41c4801d09021574a3d890d089a10fc28d8523059e0a9c98c89751692083c1fc490d88b616dc161939f0e0109ce4f5890d08aa113c139490d93d60aa42ad85350a1e299c223845306190bfe7d182ff1cd122f6596929319ee281a42bd47b027a2612427ced11f42052476889f51f7d179e29a845f0bce31c22f6c2c10bd91e0e38386cb0a4a1e3ca634765809a30dc10740e381c63c72196c32d0d891d4631793ed2409142e285845a8e3b0dac1d492bd068649d490243bf877e05da385d275286212aa384cf251f620bfc73b46c389c22e3c6f546c182c20fe2195c32b28611a2e4f5884e8cab1e4459445e78a6a10dc18a45e3a2be0fec4aa45db8202310a162cb39058a4d1c80043cd946e282c51983cd142d08fe11f87a91155078e21c86850951032e0f180ca88c311845d54591890e013a285d063184d117e2568dbf0d810e4e22a82ce86ff384473181291f090cbe88e90cf0e150c367108f1d1f82518c7e941ffa9763f5a039cfa11fb63e346b68fce809f013c03982cd05bd067e53e87511e72169479a407380e6013c0cf839d003d067e1cd8073809e0b7c02781ff06ca01cc0cf850b0132027439886630f521e4c246850126760cbc1b38b3c85bf075400f41ff809e1644027850b03aa007c16082c70552120433282f103fe138c281855b0e0218d45d182df06d507fe178804f0a16075400f82a9058e01cc4ed81ff013a026424686630142199419782db85ea125436a9292833f013c0ea850b009e198c039801d12ba007c160819f05b61cc422f42db809e007c16082db0052027404c866300e600744ae830d069a0e4a186c50b009e007c160866300e600744ae819f0b2214d2039c04f03aa007c1cd85e3009e075400f809d01320b1c32a8663003a142c332859100e603e440c809b0ab6155411787c516160dfc2ed4073809e075400f82c1058e142c1788073009e199418681d5003e178c163850105e20c441b582df066b2e8c5cf430d809e19940ea801f058e0b042f1859105522a7400e87c50a6a2c1c19a4073861a01ca2f1c04f03aa007c1b38591058e0aa4050850b0cca0bc424085030952342c949849503fe1b5417a45db8f8a14d45a985248b4f169c6e1459187462cd22c3c115095d15162718a388a17113c02744ed89ce3c7a268ce9f18763b0a25ac4e71f6d05e686481ff02f23c5c7cc8fb913ca39a21cbc23318e6520478f41ef83de2b5216dc09d196a0b6c1cb44a58066045465543958bce1b0a1b8cfbf18e63c921b4cfbb1d9a3f7c6788f9c85bf0b7c1a48cb486833eec9a38f2086631ad4198432f8d1200741974331a60209da197c79b0d0a0c442f184ab10720d5408a419f813a142c0cf82db196909ce0ea801f05820b1c1548fb71eb63f0478e8273117a138c4d1882a84e70aa4163894c8143028404f801e84673a7c6398ec284570d04151421f925e2494408886103665014a0341a397c645241aa823282f34c445d2413987f20f3a09bcf251ec60aac71440e39fae3edc09c8fd0819f0cbc1b88330809f05e439b804f090a0c34187817905e2113406790cf0e01033e0bc844d009e1214186830f05e20b0c380404fa942038c252866502f216dc1ce839f07360e1c867911d289a156c2ef80cf04e20d8c185836506b20cc42c38527026e2f240d185ef2526125462b848113e6087c0278acf07aa2e8210fd29314260f54511860b1451068e88e85df07f600742db818f89021a0209bca1d12a22ada067c179094a0e7c1cd911d0bbe038c1fd85b7219e138c00e82f1026e0a1c68585031b922e7c6b09311083a3a7c6fb8e53112e04a40674137862249d43408cd71aee046411a822d0316101402f813681c7063c185817906c6134439b911d089a12941f784b50cca0e741c38359050a068c12b821f1682038c04d85908347161c86785b707f6255488e8d5107de17bc31e81a3179208ac5458ac717ae2f6462b848113e6))) (q (q (ReplayFast.packedGroup 6 0xe1c90f952d133e08a450793ae872b0a2c15e8605003a44c4151838707061dac010802300ee09043a781f3192901a614582bd0c5e17fc1c1899e806b01a41d4845b003a194432c870d006a28bc21e851b03a20d1c47186ca806b007403483a90cb21204246845b006a11f41dd835b00be0e521ddc069075200d423e801d0776116a23ec481091a116c29385030f820dac1a18220806b007403483a908b60d641b1803507770ea432c86510e1a242c29a855f0bd631f40e84035865e2c0401a84e306da15a45e242219c2a0cca034c48d08fa116c110835b00be0eec246847d04420d6c02f80690902196422d801d072b14d41bcc43d087e146c196422180d211f432c845b003a0dac3e1920122fa1764233406988fa0e1c3e183ef0a06123432c845b20c60cbc00e836b00d219fc1104069865e116c831848d0902140c277852706d60e5419c842d077e01a41bc4221844238541a58ae3240a009a23ec65908b60cbc00e8b0106b2005c2339200821328f45228a4b145a293451386f90f5e0422233c9650a36322a1bcca5f162e545c5788b1d06f21462034c3f91ad601a2232c62b150217fa224c3ef12f22f82220cdcf055e3972214c2bd08ce348a202c40908164082201d20314690f7632f804e86ab00a41aa82ee871f1cc448543618a6a0ea40008782868b480433f838e866728745318ab6865f197c2c8432d83de157a04ac0950abd0cae1938b9285ff26dc04583cc85f7120456a855e85b710e46bb400d8fb60034048421f8ec6087a10cc0c504310ace17d89ae8233046492242a78d0a1102144cd091a750a1e11a84c085030284a5042738c660caa136c38916250556137815484ab09b463040e984aa03a2125c26d17f1087e2d589d684230fac2b2420f8f761b7a104c66b0cda209a0f8c5b71399078603d84a4838b0bfc78b41b58c12113c2f641359806277a08ec7b3154a06d437c880b1022230449792b3288e12fc5ab40cf969a2a8c59d824b1806084203dc43b0b0d013600e807b07de026c2e1804d0cca1efc1cd868305120174202838706b2005c00c822d1e8a4ebc19980cf0ca615643b885351702534c11c404d8136170c03d83ef009a18f439981c50736007c8ac859128865164a3d813d0cce27ec1448be100ba18b400b801b070e0d6415280cf023a2b1424a86b902f20f7463a411d803e116c21688ab086e08d429a898f026a2bec27787ad023a078410481f101a239dc6e78e711cd239342d8808b2901082650e81e5939e2ada0f0cae303e22adc1598b58823b04745ad40cb81963ea20e2c09b090e12341b181a386b22f220bccb59144212cc5a3411d94962fbca258be68137121c2c8807b070e05e408e801f07de026c35c819d0b6e18645f0944d0bba15b20cec45b20c6385204dc04d023a007c0bc807b070e16440ce809b21ba433c285419d9a161ae4562929316b2281c2fb87b5165a091c06e8191043d05e608e807b009a121c00e838702f2067428b801f08b6061c21b8ae30a6a277c2ac89ce833b16dc1fd844d17c22f746bb418788b61b1470a417d9a163ea44f58d051a2905e628b801f0cc6013c212848b088e10a423e84b10a6a0c44340910f107216340d1411d873601ea072cb7d161228a204dca1d153e03442468e8f1876396203dc04d00f60474223844d0b22026c4fd915906b22f241d485c30512006c00c88dd003a1204072862f0e66210c9d7870d0ab212b4a0581810b8103961d483f306da097c00e80e522ca165c2ac87710aa61ddc29a890b03e6148c19640e58f8a510c65e83c30a422e8c29a84e31789032e73782f91f09026e246811d003a026c1b580cb0e1227ac2818535086e10f428d852101ca0b6a065c09b06d60474223801d0a0614d421b843d0a36148407280ca813701ec2c8811d089a113c223804d06b643b43458e150d7210dc38e8535004e138c04d411d80f604742e1859100ba1a0c22d86192a222f842ee83a907e615b20a9d44307862aba08ec07b009a007c08e853502a60ea41ad81a5254e0cbc89e842908b5054e08e807b0b22007c1b583a9062a121c22d855317c10476212807b0b22007c22d855917c101ee246807a813b0f2c558407b890e027403d8535023a146c16382c908b5047604e82c9009a01ec04e84810502170c29a801d023a10fc21e852103de157c1ac80e4823b0274163845a813b01ec29a82a9009a12042438591071202742db8609089a0b0c2c4811d0f160d6c2db84870902143c54e81530a3a05e4943939f063a15b44d4883b1e3230ec7d94179804e1c020a9c5b7090e120400e81c505ea054c013862f273e119407241538e022fd40bc411d86d60674410862f28750276026807b0b22120429a825f003a061c2ec878b06b605f404e844f058232d44bd89530806054c0e287990f421e940a383c518c604720bec18706b605940be838900f616442438535003a116c1678437087a146c290828b01ca0794153418782fa0e24026807b090e120429a82a904be0dac0c38099013a113c00e8a9d033a147c41094f102c2151c55d419d838a17020c3c53508b610dc28d85c082fb121c1548a6681cb194c3308771137901ee026807b04fe0e241ac85c30a4e1564a3d813d0f8a1ccc3338711197a41f45d18d0c80f70e24212804f0a4e013424085030ab20daca3d813d0f8a) (ReplayFast.packedGroup 6 0xbcc686407d8c2e4d2a026c4370d0100d6067804d006a01f400086e30eda1dcc2df801d0ca607c42cf82cb059d03ee53c8e68819f0cbc01a804d027a00041d185011acd013601a800107460e840264097946a2a145d9407d800201e61d183a106ca0132039c3d9240500d600083a30002185401a82cf11c6327c22d83a106b20d940398535087a146c36581d080e7000430a8035059e0d9419783630736196c346848d0ab623742b48ab71ea638647d684511f6101b609a8b48806b000430a845b193e238c24080350a3617ac0e8806d06ce2782036c0010c2a116c00e865b28560aec1a2807f090200d428d8527091a17ac0e8868d05520cbc02f83791e0201b43668819048a05f44ef84d11326517403981c5187613b2039ca21167e033c43286f71b4901b61fc899313bd00d622d80970d8900864df8e1a8003000439b80010e6200041d28001065e007c297845b0a520e3483187350e4e0e7c00f8713004200d432d806c806b1d5c00e8363006a344469c8a3f190900d61ac85c30ee21b642ff856d0b3e054ca724021871a418c39a8727073e007c0108481006a01b670a8b0f1a9605940cb4035a8f6170c5808cbd002e08fc2224021806a01b435487a90cfa19fca588b0f004201f403c928714de1512036d063003e385201ac01d0b8601cc354400185be00d4000806d0ee603ec2fa8365021103ee01a80fb00da007422d87730eda16fc1b286e30716067408e859f0c522a74232411d953a1b6207dc06d006a16fc000832f003a047446d88cf089203ea0becf1d1c423f4c1588a66823b116c01a806d0ee61db42df801d06ba1bbc371894b0bd61b641f7890a80db000401a832f0a0234a201ac2df065e01b401a81cf0a6214ac08e84dd02a60daa036c06d065e0004a2c85c3027a1e4c3cd87a91702116c01a838b039e14c429581d3033a2c3c53386b907f2129c72d406d85be000403680350a6214ac08e817d07f6154c26c417d806a0e2c22d90630a5614c4036811d09ba0e741978b9702a72c0400d8912823b0e2c0d48531039e0fe458783f90eae0004330811d223a0fec226815322b2121407181e305e9054e0a981a30d15054e00e818f05e90476197845b033a418c8ac8359040231d41b48b4905ea110493a82f90ea23dfc7588f8319e23e32036c001065e51ec5f0813d08b600d41ce838b039e14c429581d30f8a418c388806d07f244d426c848d003615548668b01044101b622d9063065e04f4587819d0b8645641ac8733169209d40a98c74806b0134000c2df00020d9401a867f0b7e00744b8817d12ae1b941b386bf0d7a1a74366868d08b6061c362819f023a0e742958a1d00da110a0cfc7a118e20e140d08c8a823b19ec3c983a922fa487c11482fa806b000401a87bd0dc61aa43028656806b0b7c0008365006a181434f81d1098604263b48a9c806b00041ae836706ca16fc366868d240200d470a850125fa0e3c2958a1d0886299c036d45d00da175424680cf9b922c84065ce1b025239a201ac6a90f2e4804471845b00020d741b38365065e1b1483185eb0716032c35686bd0dca123429a850f20c60db42f5807f003a017c62e879520da4ebc06280a7192a07d401a8a1d03822ada01acdc9019e07146b78413083e22340a088b9006a0ac46f184c71c45033e575841326224e8472940cb8b7e09545ce86f28003196c000407396020d6400b846680d3072c00f400185be0004295832f000201cc2db86050d3e1a74067838b039e01a4065801d06d6137408492f307f2343417984d4821334643888c188197073c0e9839d019501a60008073039e033c034869d0d3e18141b584dd07f20744587876908d101a600e832f00020e2c03986050d3e1a740e78069089a0e740d4832f22b215a43e840698b6e0a2c034916f057a34642cf40cf87160e744e840738002074c29585310716073c1ce81a900e6116c831832f0196067c0ce836b09ba1b0c5708b1515fa0f6439440cb83ea2c048ac8359003646142aa84db13c60fe44c940b595ba2b6454c8ae919422b9a039c0010a5614c41c5845b20c6073c1ce81a9065e01cc0cf819d06d62c3c26e86c280e719448ac835900e6549c45d855e80e7238c69583c3066615a463a40359e262a1c78f4001806a113400e80350c0a1a7c34e800100e6149c0e891d106c20ea41f7846880e716dc14593d300d20af42cf844d0991000601a844d145e033c01a869d0d3e18142db868d065e007432881d100020ea41f9870d0ed62fa4120823b192e440c201836300e612144f98aaf0e0101ce0138569173d000601a8605019e0744328869d0d3e17bc19783ef070e487c0008ccb045208b45079103091a14d408e8503192e11a468c8271090201cc08480cb13e627fc3ad80b514260f44519411d943a0794571410980e6032c4f98109016b0dfc17c8e6b1cda02d472e407394422c945538b5d156e01cc3b08b5b07aa182c59340cf806a113451780350b6e181400e869f0d3a01a42cf832f05160af4346839510460eec1d483830ed609042018363019e330c92f40cf82ca00742db874f0e720cbc31e85030f164ebc01380cf06662e7c1e689b70416022c08e4403803a1ce4197863d1a322c048ac801913ee4ebc2018aaf01963e947d38f81156e1f82201d4a316ba15a455b840287771a7c34e80690c0a)) (q (ReplayFast.packedGroup 6 0x184430481b50276014c04f80ef296a414c00e945f089a14d42928791157e0d3a0dac18b089a52aa0cdc10f18fe22a49df406da3a612348e9839b249603bc07080f10042014c154809f06b60d8c00e82cf00da414c6188299052e00cc0c581570912172c4ef853509ae30040f7855f22722cca036c36301e201b20b0c2eb05ce18dc9c0407d8c6e0baa036c39b053d0086010848d23a500868e9806d05920b0c154945f06d603ac070801d023e114c2268201295600cc0b0819b0042185c03e8d6280db06e409d806d058a0e6c1d181b501d603841698559091209bc154809f0a6a116c21f80330692081e59989de83373ab46f58065033501b603681b981de30ca0cdc4e1037237aa036d4a1058a0e6c1d18389036a0aa404f811f059e01b43628ca90a1e15a413a406d805a1f1409d80eb01c20b3ca50826f05520a5c019834924e2066c2238c6522b6149c1038329147201b2103c3bf235d066e09d809f005a047c654845b0a1e122c15382750336081c3498244854f0a9c7e942c5836a0daa159cb8517b626e45464245848a3c8a153cf1d1c42096c7e0419b9c4a3f0c033819a853f0e2404f802d165a299414f824f167d0a7e5ad92a90a5a2cfc44186dc84b303ac0f2413d827a00849e891fb04b63eca122ce2704b63f120dac2a9057604ec122830f0b860e6c1ac8c4f04b2156c24584e318fe492c24c811f166606d212cc13b048a0d641d1805504d2122c12c42759c323eb47608c451f49091609d827f06b2492c13a849907360aec08f80ef1666091213ac27f0576043c63f93bf0f364bea12cd24b28be027c070825588b614d4635843f192109167d48f531c323ec47d68ec120b200e42284241960a2d1211fc57b0ae6192a11ec5af237e302211cc5c50e5610c45c340e5a02e3dac1578e34813f0a0404f80e48457175c4e340e58a660392110c3f915c103961d0813b04b204fc086811101ca01748738ccf0b02525a072c2590742039409f810d21be04ec016822108a6472446d844d286205f2110c2590742039492590df18962b8c70a838b194d039609d80eb04b204fc08690df1896073c1d08531035200b411084532392236c461943112c2050c1c5822b0a8a2c3c6b0851101c908ae1fd84cd0ad6414a110d24b04b2437c62583a10352047c1c58ca71c2a08ac08e82210ac108ae09d80eb2496096486f813f09160074829896118620d249714221987643d46fb420b8b461a4c61f8c22840316d487e41f18c862eca0f2c26b00fe00ca0e8c6550a49072e1848ade838b24f40e2903b0b5640e20e2c5a30b4a40f20dace191ea601947d18e19178e3eb20cbd07d032d068e78a8fa3073247ea0d0c751273d067e2d887cc833738947ee93fb1e41065e208859e81471dfc051824d1469063e7de8fe11f3e20a476741159f7e3e0c7cc82b31f79020611d8163022901be2a6808100dd061e170831281cb438c6f140a38efe29fa01ac3cb07b22be2013c55b0a6200d400080e50f221e3c3de87c3004e116430a86050c1a27440c38ccf0d1a138c00e850309de53042cf861b0146277c95e839881470dac95e8343155e298c0518d60830f03943e180270c2a274430686050bde1e3c3c887ad0a5e14c42938035000213bc468818722560d4489f418785fa29945718a21169e54bc5ad40e58002007407284f506b6061c306896500021a9a0c3c363258650f435085cb13d2255a072c0350002009c22686150c1a0394667818713a200741b5834713e1061e66781070e860e1c14f86a728a6414c0bec4830e010396013860d0c2a000400e84ef01ca27443538957068e2592072c0010e86009c30a83872262234401a899709c613bc3068459003a1a9c17e896515c628841ac8d6113a643240458396814731cc4ad8f3105fe380204dce991de207f480c40358002523c8ed852f0a62000400e80270c1a19742ad809b006a0ea417884e31166140c95e941114c626dc1e68d61011631cc6fb409b8002009c4ec801d0c1a1814226852f0a620a141ac80a30752026c072411b9f5e2d8c7c040e58a6200042ad825f0a5e0ea44ec8463003a039418480e70786066c6ab811b047a45e411a8a4e82370fcc2a7822a81cb0c5c2a7851311a1028e4b3890681373834881811b047647246ab40358e862bca013c6a5000304240138001006a028c197844f0a52149c04d8d2906ba0b0463887730eda16fc366850f058e0b34154801d07361b8c0be8653153a277c2cf8239054e1a1c0bc80972526519c1e5877f1b4a1bec072409b804e14a401a809b0213000401a82cd058e047416080270d1a143c154844f021104762098f170b523eea084c18702123714415882d0f921f2c08e8fc3218e3d7a084c1091e41061e7d98f55218e228447993591f7505f67ad8fb71e3a3f040a9c7191b89042678c81091df904f679091fb1f7504d67df91fb1e4904265aa9358804f00041d18027000200d40518534804f00041d18501004e00d404dc001058e028c04d40278212009a08ec5fb26b2262a084c01d000200d41668c9f0dca0472013c00107120e6c01a82cd193e238c22782c70582028c04182a9065e04d42c989e906d60ce41a59527240a28bc240848d004e0b14a518a6502122aaa09ac001006a0b3464f801d023b19640e889570369042659581b710162184a038b2c819f) (q (ReplayFast.packedGroup 6 0xd941b18ed1094e1d8c00481c906c2010c002829f0b560d64446889311221f2447488fd015a1b5c32587130aea0c241a881c906ca0d8c76884a70ec600241b0846509ca138c20c8007000a18f416485bd07f618648af85df08363ad475d8de100ce10d4235c50f2671106e1fc8ec51d4e106c31243518d2610642e443098d260d941b18ed1094e1d8c00481c906c2119420c8007000a18f422c844f03aa27f4184835115521892232c5ab0db645fc6a4436186c60014726430fa256265c45d8c6886133ae43498ebc83930d8c761847b000d00261b283631da20d642604007800a0d941b18ed1094e1d8c14f84b1000e3b4476485ab1c9a41fc48087eb215e378a003c3631d8d0016244848306ca0d8c76884a7053e0d6400284b31d7e1d8c2d582d71d6e3acc87c8901112a11644888de0800b120c02a836506c63b442538763053e16ac232855d00120b5c0028eef1dca3af487c83090d5624040508895122237b2002c36506c63b4414f84a70906002416b86b504ce18f4232855d28a232cc02a87630b5600146888ee11d663b8c206861f06121aac8528693214e0da447f8ae511d217cc36b400586ca0d8c768829f094e120c00482d704ce18f423285590aba1c8402a876306b210240028eeb03923adc1b0861b06121aac2728a83013e02847768749182e31aa002c4090d6a099c3b185ab0c3e43e416290a711f223fc2e785d1113223a436d86d709ca1c5c2f985f1082e000c002800708d632fc1f583b1289e1df2004c36506c63b4414f85ab06b23b5c76d8ed31db2187c187803d001237942278ed488cb0d941b18ed1094e0a7c1ac846506123ac475f82d78ec616ac310907311f241d40a082d688db0eb4422446589060d941b18ed1094e1d8c14f85ab06b211b43258901112a11947728911096237b2232c29f06ca0d8c76885ab094e1d8c32588fb0f960d6423285770d6a3b6425586930da217e2232c5ab0c9623fc47489b1135a18f485386d70be617c4574846516c107262d5864b1202225476b8eef1dc21ad467190a71bd217342ea81c91d5511b631e861b0c3e18847778eeb1d6e1a4c05e8ca315062d84016918b20b611b2260c6b51d7d12ce16490ea85af1ad416b44b1858e0b7a255ced306c23b62253c3631d810a7e1b1829f1d8110ce36d917f12710a7e17884a700ba0d941b18ed10ec60c141ac8ebf1c9a3b0c13386b5199e3b3414f82df1bc50a7e01e829f090610cc76344a786ca0d8c7688763060a0d6415482bb05920b1c75f8de31d9a393475382670d6a175425384891d85129e01e8b21053f10242d5863f19c62234449882711d20a7a219c61f14610c966f78e2f1c9220a471f420b9b7e472422d41b38ce20c92069cab3073e027c1d1838d14ea091c0168ba11722430c441880f16f6064412381b302da27445cd40938b1a0e2c152408d8c3e082a005c03702de200c40087e70fae024c04682a90016017417880d2801b01144e492df001a20ca173c1490d6a30e205cc2e7233101ee21f80b8804b009403d432b8b3610ca0f4c1e914c1086603b832a82bb057410c4405881a1012252c3f30b4103a613580e8833b0aa40ce44178b46105a125c24b277501ee00b807a866316cc19844338b1a10ca015c46f0055127e2cf847509f1126e17482ed19ea204a242c6111399120624682ca88fb38940948fd2885f00ec82e8949105612cc21744698b521a4c83b878488cf04a4860446585921a92224cfed20764ccc772444582521142219c70718f9003e44c87c900ce124c00784328887254c0e84441933614e20f5c2f503d510fe0668489087e32c42418c67123a34441b3848d1a1a34e46838cef1a66346c2d883ad0ec6211221fc2710862122461d8d10887b0b3400f4431855201a43b444158f3e0fc43cb83ef1a1a30d4531441389160002208c7a90f261e8434e8ce6880712a413984aa879b40d481e84e91dcd0f2e2d886da80830104156841482b30a942c68158806b00d456d43c3a3be248a1dfc7b727b50eee066831a874b1ee41f386fb259e1c8a1cbc66b20e10e56160801e84db4c749ac935125c2127c99a41c984da4ef205cc1c901710e3e2d482b10ef242c205cc09f01710e1603c884286f316b432340ad815a211c3f388fd223e036c1ea907286d30b1c0104109805a114c08443618b5a1a4c689435184fe007a1a7d4510d450a0e00e8282868f0cbc18d43458eea1dbc374849b0c310cce00e8607182d0916020930304890876978922b20e5048e10e812304090ca63de85b90eda193c34e8b8913950c3e3498646804f00b4013430b83ba468217fc487000108c6109823085f70b0c2f442f38d1e1cfa173c10f05cd0bae35a814918810b2e04f91d305950b9e04f801f027d0b8658d87b516390b4e04f82cb803e04ea141c607050505ae0b589ee858b16ac42c885b028223f42bf89170c8a0a7e2f886d6852f0b340344275858201a2122c04120b906d6193835e80f30c2c03c805d036a07be0168000836b0c2c03c805d00020c2c03c8b0100324ebc1ac85c3273e44e43419159238901e60da82c705920d8c1b28359058a01e20dac2bb059218bc18590812a4e08d447192fa83373e7470b82b11e2503be1d48d3d06ad01b611a83c480430e8ca1f806d004204ec070945f24965284161836306b60e6c00e819b1862) (ReplayFast.packedGroup 6 0x7140928055111a072e4888fbe80ab05441b280551f7d04ae15d87c080ab050400481510962116c02a8005024a00e41ac83651f420524133840904fe1f1c05381ff02560aec83181e506da0cec54383ab03960b4c80d83ad1f290b4e15d851b12b107fe00483651fbd04ae0ff800906ca001409280391fae04ac0d08f6284ff05041b2812500ca3d8c00481510962116c1ac83651f420aec831836d150e00240a884b108b60aec1b28fdb0a36120c3e041ff86ca001c7f04151800e0d947f0800506ca05440ff81fd091239da0ffc3651f6105462448009000e1a940a8812506ca12c41b181ff037239dc52481291fad07fe0a8812506ca12c409d81ff142905461b280091fae04ae3498fde824b0d942588e288243240445b84ba810f15c432282f10c36187c54184831f2102160a486930ec600e42d281250256021c0b781ab0116021409088ed11f21fdc60e41218d6a052413387630b4a050499992e507d20eb41d78227103e219c090864511fe23ec47487cb0dae4c7c95541218af6187c3e987c6810f049435a814904ce1a4c3b180390b4a1ffc4018801100e050447e87cb123e4ccc32286d707d20ec41d683af0aea15ec30f861d0e2a1c5c60e88e7010e1f7c3e340c9891e00e42d2876314761b4c182821d04ae35c47f4902b1f26052435a81510c4a032442e88590282201c3f5887711fa245c0b780d901b60f8c1f285710dae06ac0d6812101560ec43dc868f0e2a4452064c0c926664b941d5836d05de0bb413f851684af1a4c577921283d73fb435a87631afa16ac18292130fca1fa43f6814111d2240c22492e50dae41c42b883b10df61ed438f861d2735023e67188970fba223441b85d5055e01949dc90b50b4e4afc2ed808e83430abc65d419789d6068208ac7630d6a1b6c48b81151235046e1338196815b1d8c35a814904ce1754157811b015a120c812840d0c3e065e66e83d1214d046e3b18693183a23b44788115828223f499983d10ae1005640487ed02de005404280d4818b3f9c0fe8e808103173c9694009889a0022017c03f005d00262de82c9000e00141ac8365001243a487380f105e20204062839f0c32457c2e684530906078c4f98115252610144ff811b1f163f341738f9e82371d8c2d584950ab20bd436884eb226e3e0a08acf9b1f0a3f5416b8fd6818b1cdc134836306b20b242de800900aa439c073808105e203c48748007000a0d941fd86192a22457c2f181990bba2da41d481a90a56114c4e881d3018a0fe424191350d0210a4011815f0c9903160f5811503c2050c2884081859216f400490e721d2001c002835906ca0d8c134873701f225cc302845300e2065c040839d120e14d44ab832b0abd0206038868d05e203e404083cf02360452040c4f10d1a0bc4241808109d63ef47cc82d71f0502067df8fcf1fc2011c30f837880e31094013400988a60022017c039008e375200cc6d529590026134836306ca0d6400385bd001200bc00c8c49004e25cc302848f1772157c23a874f0b3e2764365401984d20d8c1b28359000e0b242de8009005e184c01389730c0a14d424780710abe2d0412b91030752144c95380810b2611e400c82fe81030b240038309188d01c623a832b0b3d00be39b80090592001c1ac836307f600bc038852b091e070c29881d32672058c16485bd22be54441fd88db000e0d941b1826901020fd42f189b5050a126a040d32707f20c5c387407186c600240408257005e12c4003800506b20d9424780c5225604ec038425784ae0852038c2fd17922a9c51080cb156e0dfc0fe8e7500e239da062c2c9000e00bc2de915f2a220fec004835906c609a414280c484532fec49880dc818b123c18b9327252226d467a862502c5020616485bd22be18641fd88db000e0d6413483a919d634dc11d848f05b614d4550801901920bfa017c2c90b7a0fec004800706b20d8c24788bb078244e41348513061e00bc6bb927b0abd00be1e088bb04d2123c289830f09de35dc142808080130b2400380090032031417f4009846a16f41648007001216342c98ac3095e19f40174009800e123c2a58237046a08a42de82c9000a0d641b2836304d235dc2898ac30c62009c16981a90a5613dc17e83f900110b4e16485bd046e001c247854b046a09a46bb8c2d098a090c561863106ca009c289835920fa0b4c1d482f90613006c17fc31721e50be611a822903e6129451742d3800e123c11b82c915860e44318418f9b5e0f7a056ce8f03fa4002004c0ad001207f42be884f031e240448f829f8ec616ac4ea41a18b62052435a92ca822b04547d140ad9f623e5c6788fa2814b028405240099cee12e47324007865e001c1638682800f0cbc1b280ad00ba001c004800506b238a47088e191c2e0eb4999885d0fd6122c6e782f9173102b61b280ad065e170ca3480008013068400482d305fd067e0cf8cde8013121c0418365001200020e4c1fd1a190686243808306ca4564056c00118960da203ccfb11cce11147a94009a1ca0da2003c2c904fe170c1ac838500f203140d0920511c60f12002c363000a3b3c003836506c6121c0008c8506d1001e0038001065e0172003d15905a500161b283631da216ac14f84a70ec607241b08043000a295c2b84005800a0d8c764400586ca0d8c76881c906c2010c2d5841f0d1a))))) (q (q (q (ReplayFast.packedGroup 6 0xebc1d583e90b4a11b404388f9120223fc44c88270fb623a42e885d50b9e30bc36b87170be623943c6887d10d214fc1bd92ab0ff6065400180911c35004e30f840d04ce1ad41629332801f002c24480091f75002e004800b001e3eb4002800903fa39ca007c00b00aa12c400283590b4a003c00981fd0ec6005423d801b1cfe374473e86930109006e223800500aa1ad40a4876303fa1694735840b0ba6046c30f8e6c802b00140fe84b11baa0d6473c800f00aa16940048365015a116c7478e5f0d260aec831811507160e342718c6b15a5004e005800f1f4601542d28009096200140098dd31d1200e423d869300523a1c04990a28027015400484b1000a0d6401f802900260054349803f0b4a11ec03c401588f64042009c4470c3e10342d280131c5638d471982670d6a42aa009c0af0c3e103401f85a500263f94805826702921ad43e740138d2604a454d400f801212c4003800506c6003c8028e8d1c7211ec01f809b202a00a409480af00fe035a007c005000e07f473a400b803600bc004800b1ce600242588007000a00fc0098e47209a04a423d9049015e035422387e5001e410a009c0050012183c02a83590ec60c14092801300ba02243f287e90fda05044748903002a0e5c2b84089860a0024258847d01b100562d587630d6a1b5c0a883e907624b9400a86fb07ca4dd443c869511fe15c202ec47b1fe9005635a815107620fa497286d70df61edc9ba401388f64112005c02f00aa12c400283590b4a017401f80150ec60c1409280ab04ae036c13381490d6a05441d783b107d2032400980a90262002c0ad808902421c5409386d720f22772044c00500aa05441f483af029200fc451889f1012217c43d88e902de0f94382808882b716943488717084615c2093c76302a20fa41d786b5029216943c486fb0dfa0dcc3f186d710fe247c4908919100e21ec3e5816f07ca19a42fc400b835a049c0054121807e048411181ab0f1a05bc444880310ee10041f241318b9e18748534121915e44549a8844707f9032600280550ec60c140a883b10d6a099c01f85a50fe21f943f487ed11d2201443c89030dae0f9411f85710e261c5438b83f70d1e032206dc47b1fe503261f48141000a052497283af02de1f1c1b681a9035606b403280630752445415d8598815704941828763007e169433a80c902921ad406d86d702a20fa41d880ab075e04843f8915d13b902ae3b1830502a20ec41f485a50d6a00fc06d86d7029202ac098812107ca21d44ee4151a8d64cca098c3e70156004c2d287630d6a00fc06d86d70e2e1c540a48267060a0ec409089dd10ba2164162880711fa15d40b7857105e621fc33440db860a247c490891b0fd621ec47e80db01b20f942b880a90f721a4c0984121860a1d8c01f87150e2e04840b788030fce21dc47e80d907ca15c434783a482430c140c88121049a093c4e080d882430c140db880b0fc62384054868f15de1fc2064c47b1c5902262d286b525ca1b5c0c8871726a9005600a84b1000e389a00ac0070ac63f54002803f000e0d64094801508f63fdc05780d50fca003c2238ff0802b04a40028055000e0524005801508f63f3200ac1ad03560524133803f0b4a1034057801501aa23d43f281410f8e4ccc972806500c602241f483af044e219c1bd92ab0dfa17f202ec0071cea11ec02a802f0ec61694258835900ba376c6ec8dd10d26103430f82670d6a191447c88270ba6111c6eb405d8ace39bc02a802f0ec616941ac869300ba39f4042c61f0c8a23e43e482bf088e39ea02ec693000a00e40178055010a114406482f100ba0aec72e40c98ec61a4c0908570805f00242588007000a00bc6e98e8d1d1600e423d8e8900523a1c852809391f21f2415f84471d0900be00484b1000e001401f802f203a38e423d90190052405409480d9015e01fe3f2800f088e403a017c47b000a00fc00484b1005e405c71b9013025202bc06a87e5001e111c806402f80aa16ac002803f001212c41ac8447184200a403c86931c6a3f94808900b04ce052435a802e80f32adc54d8fa6805312c4003836505e2017415d8e1927de01e47d4401b803600a2017c61f015e174c00a8824805300141ac8fe302923a0c0049003000e40142588e31005e015422d90010d2604a42288f67057601fc2f582a506da277442e87eb12c6484a00dc005096200bc00383650012071402a835906c609a40648e791d26375474a8c590ec628ec1758e9109c6123c22d8e8f0a361a4c04288ef2672114400d80290046056c0af858d1cbe0aec1528093071a0952064c00509620154004800706b20d941b180c9064a3fbc2478149005e071422d902f025207ac3ab815102ea26ac3ff83d326b9054668884e3079a150c28d8db709b223bc2c9802902be05440bf41eb9a2228ec175903509c6150c28d8db709b223bc2c9802902be11e40a8c4a30942143462d8c6a819300142588365001201541ac8363019235fc71e81eb20590496182861f015e41c491587f081930c1400383650012071400284b1005e01543b1821d244634441ac848f08b6032471d8e130c4a13bc2a1851b0946128427b8db709b223bc0e98c5b099d01561b281511f7e0d947d88365000a001c004812502a2071402a8cc9112e1fb473b81fd1fc20c149098fd680ab001c1b2800902a2) (ReplayFast.packedGroup 6 0x12b43448439087611740158ac7025a033406f80d9060e0b4419b402b813e2a2c334888710fa2f64482802b17a502de05d80b7024e049404e811d0f720f9c04f80bf16de2a2c5e8866910fe0e345c186ff0902034c5e0866f11c21ce460b40d3a52212b4115843908e212043a4820e817f14a409340bb824e14a409380fd017602fc3038092817f044408e8bc10cde02ec07e81251692047408880bf013e02a409390c310fe04ac3dd87b901420f9c5b78ac717a2043c1eb80d70e0609e439c874911c2034c37f8be517060b4414e833681af0394213874501ad039622d915b01c9044608e8125013e02a409390c311062314088868916dd044608884af085a2f448f4838d170504ae0509294824f027c092802d169204743ab83f701521b744418929110a23dc5eb85f7107a1ee4a4c8ccd0f0e1bd437b86970c8218fc4f390d904c2098c15a411f8df22f4200dc01b027d04760168bd4820b028448a40a9849e2a2a04ec12501fa2dbc5e58127005a028409582bb013a02a43449369074602ec6948130815346bc39882bb05860474154809f023e0d741b3813d18d604ec92585350a4602f40b18258813b04ac15d82c3052a0a6408785c5026602a44c0895d0b3e0414172809f005a46ec04e93ef056504ce2e2812b05760a641fb802d0d7e04cc8d78105019e1f141b394c8826704ac15d802d0d124da46278131a0a62d22095c0a106ba043c63f879b23a64efc92583c4824f0284010409d87ee2cc41eb809c824b2eac2ce8b6e82434c9401d8c5282371adc0c74015802a056208ac0150461043600a8328821700541a24021802a0082077c01501dd041600a823881db00545c040e9802a29ba06ec015180d036e00a889c81b3005407440d7802a316a06ac0150a19033e00a84c28193005417b40c5802a05da05cc015028d02c615482de815b059403140ab955e2a9c5348240815325748d7409b9e420c047ee4093802a090a047d407080e0ce4044c6cd00c5021e37186ed0b3d02169888e1a810323a447e829e80ff120c78d407585520b7c03a407d9cd207f47d140798a56137203ac0031c29018e001836a80bb4a444cb840280ab11a490d8c08809700742cf82ef0e9a0d52020c3ed15ad00fe16c83c1046a0f0a017cfd30ba63f0200dc003002a0bc4099810f021600b4829827310aa01f400d802f00420d741789053021e042c11a8c28805f00544c1401b85e2414c087810b046a006c78e8f231e421a4c2d18d1d005e0df4143402f826637dc790810d0216047c77e8a5101d600e40aa8e9e803700a4099801b1c4e0c0470c40298b5e16a47ee401b85e2414c42a858b045a00a401f801b00ca00bc7b0401b803600a201fc2f1023e010401f82171eb50106180803b05e2043c0858235023e1a4c5288d411a3a3e945398f52807f21542c5822d005f02e41c4828680533f741808fac8037047ca4140158006005422a8cb10052006c69685a90e260af414583f307de305416783a903520762014c01508a6012c6588431087e0a240178029002a0af414583f307de073c1c983a8805f0af40148d2d087e31443898040805310fc6288015057a00a43978d390b66115c60a8d2300ca119a014c029005e0b3460a402f887e314415e806506ce34e42d984671a4500a600a83f307de0ea41b381830829006e2298015802a34441f8822f046e0fd46868cef264e346c014920525ea0ba46998c510c3616b4182801b060a0fc41f78363086232c4122823d07b62c12014c00307ba0eec6264015800600a4168822f046e313406780cd042a0c4400a402985a234440018431019e18ea00dc215002b2a9c0e48c848027196c1a7400f9d4237fc75484590556379a005ce7502523f52004c3eb0df64dd2003c5ab0d6a00e40cf90951e061d7c3ac888d0026223a002c04709d6067a001c4b1000e00141ac836500120154001893d0016003c7cd8359000a002402a8003000e0d9449e800b0962003c00a80470ec613ac664889311d20f2c2bc905701d9005600284b100120154001800706ca24f4005800f06b23e5a007ccc9112623a444b8809111a05044478197079213ac35a83cb0eb24b643d7814125ca1bec67881911052091c99981db032e10240098e37001e06dc1dc880b010213f2009c82919e2091c0a0933303b64b9435a814904ce13ac0238409001e0ee43108827002608a42e783a68027018c05887c6801f1bec1f581910292099c023840910de21c443688631252089c4738d4f01ba04142e7868f0c3a0c7c33b400b8012001c1b28003127a0014664889311d222340a0805509d6011c20c840909620d641b1800b1abe3f9c6ae8e391a62052441486b526664b6412381ab07961ebc0ed92c723ae364c49f826500c6089a005c009000e0d94001893d000a332444988e9112e202444688b9028201542758047083212c41ac819703f23fec7178d45001607ec062808f09063d9422d812b0a1e146c4af8ff88017332444988e9112e20244468141032e1f24275804713ea05c4849814303523fe4277800b001e3c0c38985350a1e146c9708ff0801f13bc35686cf181e44d42948ac8801710cc3568c0f09be154c56540038016000c2448fa28007002c24480071f7a002c36984b10906003c02a800506b23e6403a8fb50ec6187c35a840d04ce0b1497280130762)) (q (ReplayFast.packedGroup 6 0x2724415882d0f921f2c2298fd3088e3f04017806b0241019e76480031e3a016c1548fb700ce37144198895038a3edc02d82a91b8a20bc47e82c31eb61cdc01584ef0d7a4cec2668fd51f521d5c18090f9089a3f2423580a680cf3b2400181eb03ee0274033406ba8064b849a893590d621abc38b92b30cde035a032c6b5005d016e032848d00b601940f5845302760002032c06b00ca016c229802b0996073c9d8406b86c6019602d84531f6e01ac271802b1d9213ac7eb86bd0e5a16e403240a79f82054c7db405b80b6000c04ec1eb1c423f4c78e93251066111c0e4405b80b601ac0018ec900cf3f4c78e85a904c207ac5978e211f82019c2058039005612f46909325054e04844158833105a09340b481ab0f921f6c3e587c704da03fc05980af01c9016e0018f1d013a014c02d8fb713d64c4204ec3671fae073c001802b02ae01ac271835b031a3e6c35a802f0a3615549bf402f83d638847e98f1d264a20b43e588330fb620ac3e485a900760984597802b097a34847e0802f054e102c98e935126b2209c13687150e2e19cc30f8623024901ae001809d03d62cbc0358ec9013a029c02d802b09ea055c1b381cf1fae06347d4855d162a1d8c91c40a783d6038a04ec1eb1c4201ac76484531f6e00f41b383631fae3c749748897106a02747d48c2511b247ec6398e6f1f0a43741788d05090206d204ec1eb1c423edc01e8fd521763ea2035c00303d601ac39b8f1d08a63edc8fd90dd014e3c7455c8c7280d707ac71080bf035a06ac01584bd1a423f4c0018f1d013a050c4028fc1005e4c94153849d10561f2497093512566040c46388cb0fea0364035812e828707ac22381f681c7000c0fb40bf83d638840018f1d028e3f5c05f800d1fa502fe0a5802b03d6388401c80bf100a000c0b981491f36050c0a684dd01c61b2413790dd0bc20df42cf835722620b94410414d89de00aa0a5c003028e3f5c78e81eb1c4200347e985b70b763f547db815127d5051e05f880503d6388401c817302920d747cd40e38a56297205fc003013b224c41881eb1c423c7404e932503f502769748fb680cb1bcc99d896f021500ae00181eb005601947eb850509c607dc01580651fae142428280e31d91019601581eb00ca000c78e809d0a0e3b244e48453165d027600186cd0056138c0f585031d9202740fb40a783de433a032c0031066225401584e303d6388478e803b0b6601942108fb680cb13fc015cfd103d638840a58fd70d66000c78e803b00563b2427480651066225466f8fb7090e11ec244844708a63f547e489ef005e12da032c02b1d92000c78e814b1fae07ac4e481d9165d00ae0f58e2100063c740158fd3264a00ac7e9814b1fae3f440f58e21105620cc44a806527563eda032c1411fa2052c001802b00ca3f5c359840f06b63e6c54393cb06b63e6c0f58b2f1fa63c742d98261090e3f547d4923f0ec60ec41988717088e0c3405f8209064101960f58b2f1fa638841ad80650baa3f5c78e85b300760984359840f1f364c940a6882b0f8e20dc0a08827014e0a3c9e5861b05aa0c741d582ef1f0900ae0f580031e3a052c7eb8fd108a63edc272802b21ba47ea015c00302963f447eb84531f6e139478e8737058631cc0fc802d0056433c46d831d028d07e67db8f1d18e6000455c41d988a602720a5c1d91fa207ac71083671d92139c0a58fb708a612241ae8fd31cde000c09989eb1f363c7459790b104ce09ec41588330fd6336c23d8fc883b307ac0ec83671d92000c597845301c507660ec83671d9107667e881d91f6e07e40fdc4531fa507e60ec8fb700063c742d48627091204ca0f5c45503aa007c16380b114cd07668fd80031e3904ce73781fd1f51038e22c809d0e5a16e47db8fd109ce059478e91fb055243748af810901c502760b28003013a16dc071c1331f5102767eb8fd108b238847db85b10e6e000c78e86b309ce052c2f791fb01c651f45a182a90556022c86e833f22be3e6c04e802d004e0df451541c99fa622547db8ce31c41071684a8fd681bf037c4298322836f1b04031418f86ce0082002c6b30009062611a83b30c06063a023c049031101160238045279d067e9538bf681af232406b4197a5221d2a01ac03526c22b6a0cac837028233fc148418f869a018a0bfc5af060609120bbc2b100a905d6146892b0f0e0dea021c043007a01246e541718326503a039c64300e500362d282b1001905be00f8e2482d7414c0afc0ab173d056ea5e871e82b300eca774155824e08ca0a8c3011f51051e178816a827f140c09eca05288104ce7e88ec9247e12d48274131817a4a02096c4710d01043600e895681fb0c7407e895c81db1db43b9810d01d9049e74f8ecf06023b02020c705008100263828008800f1c1400341258e0a1a6208ec70524cd04463828bfa81cb1c1448440df8e0a207a06cc7050ff9035e38288e481a71c1447040cf819e33f478b40cf8092011476140bf9e3a3f4c7e0838f1c4102ee2e98f56816f16e4067859e815309441df409d86ee1ebc392404f809e0c6a015c281013a2c3c5a48125013a027c08e80b716de2a2c5ec866907b2190c4418885101e218c47b802b178219bca6e87d917ae02a42948bd08153027c54580a9071a2e0c94f82af238d00ae04f8a8b0cd222044258bd90c860f6408780a12522) (q (ReplayFast.packedGroup 6 0x2dc0018d34802303240434009806a004430a8003005a17bc22c80670296042403589d908a6017c09f810723922e7c00480270c2a00b408391c9089a114c39b80030a6a01b44d987c3075202ac0d2889a80db1854016810723924eec0be405f889a114c30686050212118c4ec80030296019c22c8737006a004400e807d091e009c4cb85350abe2ee407f847708ea1b2c221835b00bd019e0a5861500060e7422c8737006a004408486050a6201ac5a4838b016a0a842b48398806b181430a8011006a17bc2ae8003021201ac29881cf07160a8422984590012018c03c83f900cd00d60848463000601ac22986150056116439b92210aba00b41d4945700da084c5cf8441006a288404580af019501b608484630c2a488439b83a928ae000c035844d08a6157401685ef173e028c2aa8b3f10ca532c3668027062a018a033c067169900660848742802322b433f8003005a17bc084845300d61a9c3a187bd167e01b4008802716922d6c510801916b901b6001810900d6118c3a1802d0cfe1a9c3de84530c1a330c3f98093210245e4038806c812719fc67a88ad046a024c1e382e500d9024e001815f0ab603d40c48b490de606dc1d9406d803a01b40494071864e00b405e94350c92000c31782e500d60a4c3a180dd0166057a036c02d036a22b405e94350bc2185400e8a8300e2280417d88bb092e01b482d80b700c501c601680170536041c2e39221075101ae30a802d05e224cc829806b27762a0c33f88ad19ea1d0c038835d077a029c0da83271402542405c8253020d029e829893305e201ac00e809382920272038d05312660bc40358a8311764eec33f802d13b21a9c24b905b00db02cc2af8501004d01ae829893305e21854016858b0b06024c33c8639052601b403586490d4e117c3e1821906be049c038810701660a94151836d127602ac7cb8fa31e2a45c44468141150e4b947d5894f1f6101c606e893280db0bc4499867920a60a4c1ae858b0c2a00b435387c300e2041c059926302624cb403682e5015613c40d14071805a007482980930c2a24cc05e86790d4e1f0c07a819906ba01c42aa94f1042627642f7845307f21134520852517ae2eac08f80a880db19e435387c320a601ac49982f125c60ef4149835d012618e42c18149005a007430a86ab00e2157c45a804d29360d0c06a83a880d70bc4499867920a60a4c05e802d00d60584931806d00c501ae33c829305e224ec08b90531266052405e89d9210208b490f8093003a185405383a9030a018c4e8806a8293164c9dd8a83210208d45f1406da0a624cc178835d0292164c35d93bb150601b484041498e5e0522004c14b06ba01f430a868d0b721cbc071894f019e2e7c0a68f171d863e647f58fbd1c3635847aa8a890f4e270c58e87af0eba20ac30e8009032905369888f2306f201fe30f807e8297038c4b7407d81c625bc008c0e30b721cbc1b38003129e24cc0158b9f08b201f49888f231e3e3a7c72985ad09ce004203ec9331e2e3b0c734807d1f7a386c45292ef2425052628084cc81c7121c000c4810001004666488970fda07f43f88011041901e6298807881b3377c2758e0280971cb46a890da8083153c58c8559065e156c0a48a9f03ba326450e868d0d72007458f87b10e7601041ea8af724160e1c5768af10ce204041088527162d010658f87b10e76156c54f81dd0096117448288d311ae233443e8853103a21cc49b820301c6446c0b286cd00c60ce48698af724160e1c5768af107da01040d9837501b1012e2ad8a9f03ba23442568119019a039c07b804b031608140dd8af7102a1b3443583b500c5012e08c81e30066062c0f681e90692494402586f100c50526197855b029611745818a9f0a9e052458c414b8ab62c0c54f854f1632052c2ac8b1e829735a49f8890482932344066855922a22c7a0a1c30b0f0205c2099c13307422c0a099c533176a04cc04f8413028617bc2fb86a51765050e0a684530266050c1548ccf029214cc5da852b175e1be42988bab030615745db815b0daa2494430814b1e2e3a7c79284e700d61af478f414d8266027c2098143167e15743528fdd03e22eda0a5c2ab253e051a0a4c0b11c4a04cc29880b10a662ed42958baf0df22eac15481430306333c229838b16fe052415b828b1ac215746f1815b09ce24bc464896882931be4420883f119224b40b3815b0aae2ec20a3c38b16fd050e07c8132827714ac5d741338ab6060c62481e704a64614295838b08c104be46d87a2824b11cc2474049807a01246fb4123807a0682090c04902b10096011802481ff007424f40e5867e4d7a071c2490245035e00180d181f20d1a00dc01b027502fe3df8d2f0e8e1dea052c3d701a20c1a028c051014902ce05e8056812718cc31b809280b3014c02c8346815f4c446fb40a78476327204ec605114d010e0de81c7017100de021908f1bf600dc72b409b85e24c42035c72d0999019e1b8815511661d8c79193eb1f7901960bc845f00ea2b8a02dc09b1f5900be562816d140d00ae01584531f6e016c00195471e3900ae017800300560d9c1ad8fd700ca3e6a017c00300b60aa42238a6680573b2401584ef00b60aa40018f1d00ce11ec7e4802f1fae1af4398933b09123f54737813302fd00be0018f1d03d6388401c805b055200ac25e8d210b66) (ReplayFast.packedGroup 6 0x41a057c01b092902ae00d82f48143006c35c409f80362632018c01b0061023e00d817880cf00743a7405f80365062022c01b0d5500b600d8a26804b006c50e4021946a006e095802500360e6c01040258142063c00d40218596009407880030142006c033828b2496517c00e805f0042038c04f802d0e62111c1ae804522720e2459993ef1715009616580030142006c033924b28be0384075805f004202d40f2802506ba058a012c0a10036008402f8731013e023a00dc09f003602dc00183a9015e0b2c050924b004a02cc03a80c706fa03c405540b3859603c405b802d11b6027c00d82cb08a6009400183a901c64eec8298b9f01660d0c59940b3804a0284925801b059602ae24c8b32804b0284925801d013e006c05b80030752030c1be829b004a44e445d811301560004a84818b0abd02ae04f801b016e0ea4061837d004a24ec00e829d0142492c5f1859f117644e407180030856157a012c09f003602dc1d480c30536000c05782cb0156009406380f1166500961be80a128be00740168001025e009405c40ab813e006c05b83a901860e0c00180af0596038c050802d0f8a0a0405580b31a4e414c2298b9e818f028469340c3821e0284925945f013e006c05b83a90596296c07893be817300b446d91c9150626ea05bc2cb01e20b2c0578731071a000c07180a1016e0a0c244819c816f006c05785690006028439b8d2680370e7c16580f10006028412e90e1016e492c06d84890906038c00d802d11b64eec2268700816f0b2c05090e104ba02bc0508cd500ea122410540af859603c405782cb09120b2c07893210006277a057c0a104ba038c05740b58142116a059ca830c662962057c01b15c5011628285c50186359402240ad804e14d2054c213027901f61f5807c814f3c8477e8f231e2e1a4c65d40a5844a0afa003c4eb000d028e07186a4813b0fb406f4095812a027415580b11c35027604a82ab051602c43fc8136812b02c404a828b21f63c940588095051613ac871409581b237ea033c067059d023e2798c6a811352d42ec832c810f01ec09f40678142017e00080208097093c0c88a0d011d00fe090827c8067113402e4017868e0022008c907075100062dc872d003a0044226845308b200cc66b804b0dc61b9402f836707420004641803e800300441cd83a106ce017c2dc801d0c2a1134019804b0dc61afc35d85932522182422c845300021cb400b806700ba519c0b54067943e013c1258312802f1b943718cd7003a005c01f405f85920042025c12d090901160e8853480670114008861500661cb436685ef00564a4c1d080970146532a022c39b002100d60228ea0802316e43968035129e0074008403580ce00743968605006a03b419784110d3e194405b403580be164c025850112de0024001834701f200d42af86012661017e2dc810d0a02031c353404b80be140402580030085017e00e872d002303b400885dd13b2436a008c01d00ce1814008405980060c4a021c0e300bd00fe4a785351aca110a019c02d00ce02841b381b900060414229801d06ba113439685b905522f2c161839b23a6517c92580e1295600cc0b1894f2272081a012c6110b6e00942de85830bc2157418d8313194a4cc419385590aa603c432492b900c600fc0bd81f3008500fe0748115054a0e1c01f4025850216ec2de85b7174e09ac2c18585090a4724a288025226234bc3a0855d005615641be82f5132201641fc407380e615740434073810e01cc5cd808903be15545e9408980e62e6c5ec839f13262eac52083ff0a66220c407808902ca2a2c1c68b83032216540544089975629041ff887f10d64adc19c888111d61cf45ea80892235021e1cf8bab17aa01cc5cd8a41158e30f4443881b03b61bac1288205158e01cc5cd839f17562f5461e808717b2220447588df09f62d240668ac700e62e6c1cf8bab17aa30f443f886b010e2f6490b9206810f0e7c5d58bd500e62e6c5208ac7187a21fc43588871036076c37587b9010e302c5a440878dd2076c3328c170e7245b404a83b680e70e7c039808717b21d240718c16810f2b1c5208bab17aa35a4440884b013a2d2432188bf014a021c5e9409d958e35a443f884d0eae029c9bc855e80e702741cf8a4117562f542ae8bd900e60f645a4832f0cd221fc42680a701f2000c18c4073873e29045d5825117aa46cc0398bc102060e7c5208bab04a22f548d9809d0f7201cc17a91a301530e8c587407390fe2134520801d00e62d2419780f9014e4a640f483190f360a140f040a785a20b648868b6e80e721fc426888310c60944178807305a201748868439086e10ec5b78bd105c60b9454886e100c60ce41a19273170501ce896929917b21ce4039409d8a662a2a04ac3390159024e69389de810f0b449bc400188a6000203ec191023901c6a7c8e2480db291c84b92c51dc9019e28085b90216012a02fc313001100660018018807f071c12f4019803a0024084831305ba027400c8035115a052c30a8453004e00fc02c805f064e542406a90bd241a0bc42af854702722e7a02fc31b0906017a02cc44d00b2073c4f6913d033d017e18d80f7012a286201fc0090212415201ac0090cbe000c00e800906260c6c0a5867f0c0a00d43e1835d19ea0d9c00e82dd013a00fc1788489066a03cc0c480dc806b)))) (q (q (ReplayFast.packedGroup 6 0x2a600580a5009202d4054864317b102de00580031f620c0479240b58006049c00584f106024672057c0a7005502b622a804e814b000c05281d50071029622980a50006000401580e320a60bc4019852b0a62021c6a18062814b060c071800305e224cc05a90528037116400d407f800624ca02ec7ab02690126001804905e215742ac80c30056038c02e8087005e049a02ec04909060bc407184ad00fe414c362805c80ff0124244855901c601fc015800b01521a4c2ae8ac705e2414c02d80c7017a00040d180bf07ae2eaa03fc04909120bc42ae8559018602dc2a980e3161a414c1fc80c7009f000401e40498006038c499403d800600e6027802b01c6002c01c8f171e421a4c0249105111e1f2c01e8417164215bc2e885cf00fe1b34037407f8f5e32bc071800b0e362494069875d1e2900f601e804f0056038c00580391e2e37dc790869302463bf40249105111a0504154819d21da0db40cd8a871e3e146c0c087c10922303409484831ca5013e01c80e3001600ec01a804f00fe0c04049407f81c6002c01586930dce09f4419882d112a1f2c8828aeb183a15d43ea404f807200ec01a80e300163eec8828897106a27e47d6403d88b600e6071800b0056111c056803d00721a4c0278f20807304a4071800b0072038c005807f1e3100f6223802b015a02bc7298f211e3211fc01e8f1b09260292057c02b01c6002c0578693091239ca057c447015a038c2448e731cd624cc1c740ad81c6002c01580711bee00e42448dce8073038c0668303007101fe6a3847b1e35013e458804e802301fc015400980120042017c009005d02ae00486c6815300245ea4073801201ca051c009163502860048b588137002417040978012025a047c009015d022600483fa810f002405540838012028203fc009011d01ee00488da80ef0024954406980122eca02ac00916e9014e1a98f18809f11ec7e5403d81c600de349800a8037000c28180370036084c043401b85e200dc07184530002006c0058df71e2e01bc01e807f212100de071800b005611342298001009e00dc6fb8f251e2e394c88288970fda243c786831b001200ac78b805d0c4a2e94055401b85e214dc00585af05e2006c0e6801f055209dc41687cb089e00ac9888fb3184611647dd403b81c600ec029804f0912006a029c05304e21154058829700d2038c00580fb0606011c029827108aa02c4071800b0056015407d405384e21154058829700d2038c01d800b008a277c01580470ec61a4c544403b86ce00ec14b82751fbe3d8c22a91691f7d00ee071836719f6013c7148045007609f441988950912072a027c053009e014c005807706ce14dc71484531fbe05dc015407786ce39da029c2711265013e027847b0035013e015801b08a609c400580390d26250201cc00906362d62014c3011f45006e005801b1c3600e473488a510661fac0148fb50056243c7c180091cd2386c01581771f7609c4226804f06b60c3a01cc03b001616ac1098483010e3ed4178861f04fa20bc47e833d1f45006e00d82130136021a014c8b10055006e13889332621002e00d8f230016389c01481cd003e0aa422a807a80370d8c014400b8006006c041950f00163f1422380388017014c791801b1fba002c12d40538036020ca878489007301ec791401b805200e41b18f2308a63ef401e801b09c6107444b8835212e0116109805306c60bc402290528073114c7de803d0036138c20e8897106a00e473a401b8006114c7de803d00023f842d8841f112e20d4791801b1cea1d9c7d7401b9e4600a40a7801a8073000c0008faf1e461d9c7f0402980723f740018f23005200047f08fbd1d9e4fac49980891c4e00a401c8fdd00023f847de8ecf00063c8c44582ab1ec219249f582f101ca3e7c500807701ba02ca01cc0291f7a000c79180892a1a30ea014c00301123c8c229950f00523f747678e27007223544158833105a00ac3e487db0f962ffc2238fc48113075422a801f058e3c8c154807b98763ef2004c009014501be7918f150ec63c92033c5d50175019653f81331579011e15482c70681004e1d180030026109c02340138dd2019c1c680e300060b7c0098c55005601bc244919308f624cc032406f833a116c21c80a080d72fb4016406781c60cca023c0e327ad010e0718d2e8037006c0c1807a804f038c0df401d8006542200cc2ab085d00260718008802f4af48984011a5220282004c00112e600440e18453004e1134306860508b2007430a846300320024001838b00c60d1c18980f9143e0a8403c815d128a01bc2af40118002114c013844d0c1a181422c8737003a1854015868d0022000c1008035015a14744b98063287653c430d867900ce031400c8009008601ac3e18187264e54242aa89a51ac2107c9888379111a3cec79f94ff1e110046001860d003a000400b8063002219e40868043069619fc99840178006005a008c7370c2a00442298001004e11340cf401d8002114c013814b0c1a18140e780470426014c241801c808f0d8c00b4035808e048401a401b803602a2017c01b005d007600e808880e7006c03940878036021a020c01b0081019600d8064818f006c09840c3803604f205cc01d1521013600e804c80af006c02b406f803a01ba04bc01b012d02de00d8a04816b006c93140b38036) (ReplayFast.packedGroup 6 0x240038271034d002600c800d002a1134004401586ba038c00c800d05860d6c226831d04e200cc01a8007040209dc4158837106622540188026801b00a400981a9000e00640198271003600d403688330fb6038c1c5835d03a6009402c8ba7001a0c9c97c801500c214c40488deb161d00961ae801b00710036014801306ba00cc1c580e3000e006c036882b106e006418e8271174e4be4012835d00360032014c019006609c416780e306ba0a642e580290696323407e82e507024862014c01904e200cc1ae835b01c62ea400392f907f200b2007c0e3006609c4988803b001e2d7c015803d0ec600a40474009801200aa012cead13fa4ee46f54019808200cc1ad80e304e20d741008007007e20cc44a8035004a005c226802b0062358470d8fb300323d52012c04101c6002c019835b04e20d741008007007e20c443c800d09c613c41fc81b7004a208497c83ab00860fdc1ce83e100261d8c3d540438d9201e40128013075203bc03a85e5177d00961c5837d00490036003803304e231cc4e9805d15d63b0c7dd800d0352004a020c0e306ba0d6c1c4804105520114021800707f2208436484dd18da18243088b37009a0042022c4e30087001c0164041806609c4591403d806638fc1558f74807700cc53840398026001c2988079044100c6882800a805b47ec138800b1f7e087c45940279f664dcc7aa402580ea004e01c801301ae2a7a00fd20b003d004e0168b1f004a001c5718a5f00be004c01680a30056020c0208b0f02da00ec00f8027020200c2013c1f503ae07740ed8b1915ee11bc3a983c524a2078c45a8551237204641e384d328760304656842701ee009a01dd20b22ce2bdc1688c048063028c0158041161e027c52f805f00260fb401d836f102a00c44d3403b814619c4003805f07aa2bdc1c3803b15e22c640c881110e76027446b884880770404051867100be4de4168809d006306441c38af08027297c0098007005a028c01d8b1f15c62a7ca378031161d00ee0718013000e00b4051803d004a2b8c0e0872310fe213401d403d800e2b8c015855b161e03e4041802d163e028c0098a5f049e46cc44088eb110e21f4441880f01c6010c08c848f08a6014401e4043814611742378b190e764a742a0853b043648ea01dc05905a20b64886801e8073001c571402d8aba00b452f8a9f0026028c33485591106221c587880f103647ac10d800715c6000c07183bb29c100b652f805f01c6154c2ac839f070e026c58e8a9f004a2c645878af103ba05b467b814500fa0a2c366810128a22ef400fc01f005a2daa00fc01f15da0e84535803900aa2ddc33488831252218c407801f15da012c1c48b648073007c1d18aec805b007c1cd8aec803f0aa401c839d00d6011401c801f005a09341ce8a6a803f00e41cf803900aa00b4071805900162bb45bb85f70d362db41ce801f02de3864229800100f600ec71482ef0ec6010c5bc4045800e2c9201cc039008a14bc5b74045800e2c9406b801300aa1ee4556804514d601ac4d040458a6600e600980550f72038c0038aed005a2ddc12885f71b0a220c41e8929236200ac5b8852b003e01ac54980710572000c145845326223582018c0410055006600c80a28037006c010c0330079004e00980970055004e01080391606004c045853314fd004e0038b3f0072004c5db804700620084581804900e614cc53f816d008a2dfc0c881af0b1e202c5c8884d10c205d492c8b6a808b004c5db804f02da00c4022880b101a230446688170286454c5d889991721013e2948bae808f011c55e8007167e000c1098346808f011c01c806503520084581808b00a62ebc0278867003e0e34001949f1bbe1cdc1568dec80a714a401c4047807201240398529175e013c4338065000e00e455e8021049a2c0c04581a902d2471c405801f071a23044668e1916fe011c939811b12d1013e0108065049a2c0c0458811238d01262978038808f250c2aa8bb0807300ac0348039035201945da8b030bee025c02484d7175e1be46668097095a117426b8baf237a2ec4344892f124a21f40238905175615645db404996d619c4010803916062ed42fb8049125621444948077236204ea024cb0316d600e4146814680730084581800714fe022c00f8003007237dc2298084808f12fc46088cd0a2a14f4216845d095101160c9816d036100ee0738124806f001c01b80a08067075400f802b000e0b1c16080b101c6113c22a84590016014c0238693184623d4478883511fa00cc2b880cf06ce00ec03740338dce001c82e80a6805f114c22a803c805315642ae802f010d001e0718033014a007c154800b01320bc4001905300fe031c0228643000e0124000839500b602b422780cf0056019c0538b210051012603f800320a602f405c404580fe000c82980bd014a0bc4019801f018e026405c80030066029400f82a900160114180845513bd011603f80030066029400f82a90016011423f844b08ae3c6c0158f19011a016a022c0330006029400f82a9000e033c0008395015d00ce027800780560bc403f800320a602a400380c7014a012404780330079001e03f82f10152000c82980c7017a015c05980450a06049c27180b7001601bc3b18e191f46024c8fd8399000e28047cb40a98ab6011603f8045091202a2022c04500fd)) (q (ReplayFast.packedGroup 3 0x4229832f0006004c3898023004a00640048a3e80270084229832f0002000c10082f1089a0164014801307520074a08801121ba065c0438559066900a603181a900f20054011948100490026004806e802f0c7400b402780123c82012c0091e2d008e0048e9e80330024792401580123c7a008c009012a3392007c0091e2900361cd839d0025002600d8009004200040314009805e0064071800704e20034226929100122e9c0084009801e003400482a90e6e0224019835b000e0d7413880e3040200fc419889525f20d5c1fc802325d228046b0400f801a002400c844d25220d741ad800707160df4007400d8066) (q (ReplayFast.packedGroup 2 0x141ce843c801300141cf802108a6000c00d8035000a0034000800900220cbc1008d610842224447e889311d20bc40058019053e003a004c00100c6000c1cd80170156007c95c40058042116400d800301a2004c010832f00b2184430482c90002114c1c48063166e008c01280190012001400a40138042) (ReplayFast.packedGroup 1 0x14071800b0006001c00d8023005600dc0138453000200940678019220a13ac44988910102003a002c0210012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33308 : (runProg 6 (evenMask 217) (s33308,get4 s33308 0) p33308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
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
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h88 h90 h92 h94 h100 h102 h104 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R (R Z7690 u94 94) u104 104),(R u1 Z3 1)⟩,⟨(R Z693 u46 46),Z4730,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5955,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2673 u36 36),Z6762,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z139,Z3615,Z139,Z139⟩,⟨(R u90 Z904 90),Z5011,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6108,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u127 Z2846 127),Z6969,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3816,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1094,Z5263,Z1094,Z1094⟩,⟨(R u110 (R u108 Z2174 108) 110),Z6343,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u127 Z3045 127),Z7178,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z496,Z4178,Z496,Z496⟩,⟨(R u92 Z1375 92),Z5625,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2525 113),Z6563,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3462,Z7733,(R u65 Z24 65)⟩,⟨(R u15 Z735 15),(R (R Z4795 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),Z5992,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2707 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3649,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z965,Z5072,Z965,Z965⟩,⟨Z2015,Z6148,Z2015,Z2015⟩,⟨(R Z2906 u104 104),Z7043,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z354,Z3849,Z354,Z354⟩,⟨(R Z1151 u24 24),Z5311,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2223 108),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7212 u24 24) u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4290,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z5702 u48 48) u112 112),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2541,Z6608,Z2541,Z2541⟩,⟨(R u127 Z3257 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3514,Z7786,(R u1 Z41 1)⟩,⟨(R u79 Z755 79),(R (R Z4885 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,Z6028,Z1808,Z1808⟩,⟨Z2766,Z6847,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1004 92),Z5146,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2095,Z6204,Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3879,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),Z5370,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2319 u46 46),(R Z6424 u104 104),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3139 63),(R Z7275 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4456 u48 48) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1494 u94 94),(R (R Z5819 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2573 113),Z6672,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨(R u49 (R u1 Z821 1) 49),Z4940,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1887,Z6068,Z1887,Z1887⟩,⟨(R u102 Z2796 102),Z6929,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3771,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1058,Z5201,Z1058,Z1058⟩,⟨Z2135,(R Z6267 u104 104),Z2135,Z2135⟩,⟨(R u90 Z2995 90),Z7129,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4074,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1323 90),Z5416,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2401,(R Z6528 u94 94),Z2401,Z2401⟩,⟨Z3190,(R (R Z7318 u24 24) u88 88),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4636 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1522 u26 26),(R (R Z5858 u48 48) u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2624 113),Z6733,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3365,(R (R Z7566 u24 24) u88 88),Z3365,Z3365⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R Z7697 u94 94),(R u1 Z7 1)⟩,⟨(R u110 Z704 110),Z4751,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5962,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2683 100),(R Z6768 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z149,Z3619,Z149,Z149⟩,⟨Z913,Z5037,Z913,Z913⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z6116 u24 24) u88 88),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u127 Z2852 127),(R (R Z6985 u94 94) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3826,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1108,(R (R Z5288 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u108 Z2178 108),(R (R Z6352 u24 24) u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3057 127),Z7186,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4188,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z5643 u48 48) u112 112),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2529 113),Z6571,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3242 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,Z7747,(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z4826,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5998,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2727 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3665,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z970,Z5085,Z970,Z970⟩,⟨(R Z2024 u104 104),Z6168,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7058,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z366,Z3860,Z366,Z366⟩,⟨Z1168,Z5345,Z1168,Z1168⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6378 u24 24) u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3109 108),(R Z7239 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z565,Z4302,Z565,Z565⟩,⟨(R u92 Z1445 92),(R (R Z5728 u48 48) u112 112),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2545 49),Z6628,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3261 127),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,Z7815,(R u1 Z45 1)⟩,⟨(R u15 Z760 15),(R (R Z4898 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1847 100),Z6036,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2777 u38 38),Z6883,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1011 92),Z5176,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2108,Z6223,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),(R (R Z5399 u48 48) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 Z2329 110),Z6448,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3154 127),Z7292,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4468,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1499,(R (R Z5832 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2577 113),Z6713,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3318,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4951,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1894 u38 38),(R Z6075 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R (R Z6949 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z284,Z3791,Z284,Z284⟩,⟨Z1071,Z5207,Z1071,Z1071⟩,⟨Z2146,Z6284,Z2146,Z2146⟩,⟨(R u90 Z3004 90),Z7144,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z463,Z4122,Z463,Z463⟩,⟨(R u90 Z1334 90),(R (R Z5450 u48 48) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6536,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3200 u46 46),(R Z7345 u94 94),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4660 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5865 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6740,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3376,(R Z7590 u104 104),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3437,(R (R Z7705 u94 94) u104 104),(R u1 Z12 1)⟩,⟨(R u110 Z712 110),Z4762,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5970,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2689 100),(R (R Z6779 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3635,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z941,(R (R Z5043 u48 48) u112 112),Z941,Z941⟩,⟨Z1977,Z6132,Z1977,Z1977⟩,⟨Z2870,Z6995,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3830,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5295,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2203,(R (R Z6362 u24 24) u88 88),Z2203,Z2203⟩,⟨Z3068,Z7199,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),Z4210,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 Z1426 92),(R (R Z5659 u48 48) u112 112),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u113 Z2533 113),Z6591,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),Z7445,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R Z7753 u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z746 79),(R (R Z4845 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R Z6003 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6829 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3689,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z986,Z5131,Z986,Z986⟩,⟨Z2029,(R (R Z6178 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u49 Z2917 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3864,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1177 u88 88),Z5356,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z6392 u24 24) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z7246 u94 94),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4311,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1454,(R (R Z5743 u48 48) u112 112),Z1454,Z1454⟩,⟨(R u49 Z2549 49),(R Z6647 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3539,Z7852,(R u65 Z65 65)⟩,⟨(R u15 Z766 15),Z4909,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1854 100),(R (R Z6046 u24 24) u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u102 Z2782 102),Z6901,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z261,Z3737,Z261,Z261⟩,⟨Z1023,(R (R Z5188 u48 48) u112 112),Z1023,Z1023⟩,⟨Z2121,Z6236,Z2121,Z2121⟩,⟨Z2968,(R (R Z7094 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),Z3974,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z5405,Z1274,Z1274⟩,⟨(R u110 Z2380 110),(R Z6504 u94 94),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3165 127),Z7305,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u92 Z608 92),Z4502,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1508,(R (R Z5839 u48 48) u112 112),Z1508,Z1508⟩,⟨(R u49 Z2596 49),Z6718,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z864,Z4991,Z864,Z864⟩,⟨(R u102 Z1900 102),Z6091,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2815 63),(R (R Z6953 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3795,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1076,(R (R Z5243 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u108 Z2164 108),(R (R Z6295 u24 24) u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u90 Z3011 90),(R Z7156 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4140,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1356,(R (R Z5495 u48 48) u112 112),Z1356,Z1356⟩,⟨(R u49 Z2510 49),(R Z6541 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u110 Z3211 110),Z7354,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4696 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5890,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z6747,Z2652,Z2652⟩,⟨Z3393,Z7603,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R (R Z7716 u94 94) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z730 15),Z4773,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,⟨Z2695,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2695,Z2695⟩⟩,⟨⟨(R u100 Z177 100),Z3642,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z950,Z5057,Z950,Z950⟩,⟨Z1989,Z6140,Z1989,Z1989⟩,⟨(R Z2883 u24 24),(R Z7020 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3843,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1127 u94 94),(R (R Z5303 u48 48) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2214 u44 44),(R (R Z6368 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z7206 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4250,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u92 Z1430 92),(R (R Z5683 u48 48) u112 112),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u113 Z2537 113),Z6597,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7766,(R u1 Z37 1)⟩,⟨(R u79 Z750 79),Z4877,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1797 100),Z6019,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),(R Z6837 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z996 u24 24) u28 28),Z5137,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6196,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),(R Z7075 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3874,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1235,Z5362,Z1235,Z1235⟩,⟨Z2312,(R (R Z6398 u24 24) u88 88),Z2312,Z2312⟩,⟨Z3124,Z7256,Z3124,Z3124⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4426,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1471,Z5751,Z1471,Z1471⟩,⟨(R u113 Z2569 113),Z6667,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z789 79),Z4926,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6063,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u102 Z2791 102),(R Z6910 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3756,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1051,Z5195,Z1051,Z1051⟩,⟨Z2130,(R Z6252 u94 94),Z2130,Z2130⟩,⟨(R Z2989 u26 26),(R Z7100 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4050,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R Z5412 u48 48) u112 112),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u110 (R u102 Z2391 102) 110),(R Z6512 u94 94),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3182,(R (R Z7312 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4540 u48 48) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1515,(R (R Z5849 u48 48) u112 112),Z1515,Z1515⟩,⟨Z2619,Z6723,Z2619,Z2619⟩,⟨Z3353,(R (R Z7554 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3602,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z887,Z5001,Z887,Z887⟩,⟨Z1923,Z6100,Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6961,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3810,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1084,Z5257,Z1084,Z1084⟩,⟨(R u110 Z2169 110),Z6319,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u63 Z3024 63),Z7171,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,⟨(R Z1364 u28 28),(R (R Z5505 u48 48) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2518 49),Z6547,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u110 Z3220 110),Z7375,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z677,(R (R Z4714 u48 48) u112 112),Z677,Z677⟩,⟨(R (R Z1627 u24 24) u28 28),Z5931,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2668 u36 36),(R Z6753 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3399,Z7621,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R Z7694 u94 94),(R u1 Z4 1)⟩,⟨(R Z694 u46 46),Z4733,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u92 Z1651 92),Z5956,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2678,Z6763,Z2678,Z2678⟩⟩,⟨⟨Z141,Z3616,Z141,Z141⟩,⟨(R u90 Z905 90),Z5029,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6112,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u127 Z2847 127),(R Z6982 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3817,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1095,(R (R Z5264 u48 48) u112 112),Z1095,Z1095⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6344,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u127 Z3049 127),Z7179,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4180,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 Z1376 92),(R (R Z5634 u48 48) u112 112),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2526 113),Z6564,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3463,Z7740,(R u65 Z25 65)⟩,⟨(R u15 Z737 15),Z4801,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1737 u38 38),Z5994,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2717 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3651,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z966,Z5081,Z966,Z966⟩,⟨Z2016,Z6159,Z2016,Z2016⟩,⟨(R Z2907 u88 88),Z7047,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z357,Z3854,Z357,Z357⟩,⟨(R Z1153 u24 24),Z5320,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2224 108),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3100 108),(R (R Z7213 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4294,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R Z5704 u48 48) u112 112),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2542 49),Z6619,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3515,Z7794,(R u1 Z42 1)⟩,⟨(R u79 Z757 79),Z4887,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,Z6031,Z1809,Z1809⟩,⟨Z2768,(R Z6866 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3718,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1005 92),Z5147,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2102,(R Z6208 u104 104),Z2102,Z2102⟩,⟨(R u113 Z2953 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨(R u90 Z1262 90),Z5371,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u110 Z2326 110),Z6428,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3140 63),Z7282,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4460,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R Z1495 u94 94),Z5821,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2574 113),Z6702,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3299 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4941,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1891,Z6070,Z1891,Z1891⟩,⟨(R u102 Z2798 102),(R (R Z6932 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z281,Z3773,Z281,Z281⟩,⟨Z1063,(R (R Z5204 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2136,(R Z6268 u104 104),Z2136,Z2136⟩,⟨(R u90 Z2998 90),(R Z7130 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z455,(R (R Z4106 u48 48) u112 112),Z455,Z455⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5417,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6532 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,(R (R Z7319 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),Z4637,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1525 u26 26),(R (R Z5859 u48 48) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2632 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3366,(R Z7578 u94 94),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R (R Z7698 u94 94) u104 104),(R u1 Z8 1)⟩,⟨(R u110 Z706 110),Z4756,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5963,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2684,Z6769,Z2684,Z2684⟩⟩,⟨⟨Z158,Z3620,Z158,Z158⟩,⟨Z917,(R (R Z5038 u48 48) u112 112),Z917,Z917⟩,⟨(R u102 Z1969 102),Z6119,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,(R Z6989 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3827,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1109,Z5290,Z1109,Z1109⟩,⟨(R u110 Z2180 110),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3061 127),Z7187,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4190,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5647 u48 48) u112 112),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u113 Z2530 113),(R Z6575 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3244 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7748 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),Z4831,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1755 102),Z5999,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2731 113),(R Z6807 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3668,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z973,Z5086,Z973,Z973⟩,⟨(R Z2025 u104 104),Z6172,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7060,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z371,Z3861,Z371,Z371⟩,⟨Z1171,Z5346,Z1171,Z1171⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6380 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u92 Z3110 92),(R Z7240 u94 94),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z567,Z4306,Z567,Z567⟩,⟨Z1447,(R (R Z5734 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z6632 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R Z7822 u104 104),(R u65 Z62 65)⟩,⟨(R u15 Z761 15),(R (R Z4899 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1848 100),Z6040,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2778 u38 38),Z6884,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3724,Z244,Z244⟩,⟨Z1012,Z5177,Z1012,Z1012⟩,⟨Z2109,Z6227,Z2109,Z2109⟩,⟨Z2961,(R (R Z7089 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),Z5400,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 Z2330 110),(R Z6495 u94 94),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3162 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u92 Z605 92),Z4470,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1502,(R (R Z5833 u48 48) u112 112),Z1502,Z1502⟩,⟨Z2593,Z6714,Z2593,Z2593⟩,⟨Z3320,(R (R Z7543 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4962 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),(R Z6076 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2808 63),(R (R Z6950 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3792,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1072,Z5215,Z1072,Z1072⟩,⟨Z2156,Z6288,Z2156,Z2156⟩,⟨(R u90 Z3006 90),(R Z7145 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z470,Z4124,Z470,Z470⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z5460 u48 48) u112 112),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6538,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3201 u46 46),(R (R Z7346 u94 94) u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4678 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5869 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6742,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,Z7591,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3439,(R Z7709 u94 94),(R u1 Z14 1)⟩,⟨(R u110 Z715 110),(R (R Z4764 u48 48) u112 112),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5972,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2690 100),Z6783,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z166 u36 36),Z3637,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z943,(R (R Z5047 u48 48) u112 112),Z943,Z943⟩,⟨Z1978,Z6135,Z1978,Z1978⟩,⟨Z2871,Z6998,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5296,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2204,(R (R Z6363 u24 24) u88 88),Z2204,Z2204⟩,⟨Z3071,(R (R Z7202 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),Z4234,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u92 Z1427 92),Z5660,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2534 113),Z6594,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),(R Z7446 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7756,(R u65 Z34 65)⟩,⟨(R u79 Z747 79),Z4848,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z6004 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6830 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3690,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z991 u24 24) u28 28),(R (R Z5134 u48 48) u112 112),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z2040,(R (R Z6179 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u49 Z2920 49),Z7072,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨(R Z1179 u88 88),(R (R Z5359 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6394 u24 24) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3114 108),Z7251,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4354 u48 48) u112 112),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1464,(R (R Z5747 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2550 49),(R Z6648 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3268 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z785 79),Z4910,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z6047 u24 24) u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u102 Z2787 102),(R (R Z6903 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z268,Z3738,Z268,Z268⟩,⟨Z1025,(R (R Z5189 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2122,(R (R Z6238 u24 24) u88 88),Z2122,Z2122⟩,⟨Z2976,Z7097,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),Z4002,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1277,Z5407,Z1277,Z1277⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R Z6507 u94 94) u104 104),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3166 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4506,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨Z1509,(R (R Z5843 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2597 49),(R Z6720 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z876,Z4995,Z876,Z876⟩,⟨(R u102 Z1901 102),Z6094,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2820 63),(R (R Z6956 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z290,Z3799,Z290,Z290⟩,⟨Z1081,Z5247,Z1081,Z1081⟩,⟨(R u108 Z2165 108),(R (R Z6296 u24 24) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3012,(R Z7157 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R Z483 u26 26),Z4142,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1357,(R (R Z5499 u48 48) u112 112),Z1357,Z1357⟩,⟨(R u49 Z2512 49),(R Z6542 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3214,Z7356,Z3214,Z3214⟩⟩,⟨⟨Z669,(R (R Z4709 u48 48) u112 112),Z669,Z669⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5898 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,Z6748,Z2656,Z2656⟩,⟨Z3394,(R Z7605 u104 104),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R Z7722 u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z731 15),Z4777,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5988 u94 94),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2700,(R (R Z6796 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u100 Z180 100),Z3644,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z960,Z5061,Z960,Z960⟩,⟨Z1990,(R Z6143 u104 104),Z1990,Z1990⟩,⟨(R Z2884 u24 24),Z7026,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3845,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5307 u48 48) u112 112),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u108 Z2217 108),(R (R Z6370 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7207 u24 24) u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4262,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5689 u48 48) u112 112),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2538 113),Z6600,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7767,(R u1 Z38 1)⟩,⟨(R u79 Z751 79),Z4878,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1798 100),Z6022,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2750,Z6842,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3701,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z998 92),Z5141,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6199,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u113 Z2943 113),Z7076,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3875,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),Z5366,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2316 u46 46),(R (R Z6399 u24 24) u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3127 63),Z7263,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z593,Z4440,Z593,Z593⟩,⟨Z1473,Z5752,Z1473,Z1473⟩,⟨(R u113 Z2570 113),Z6668,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3291 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z790 79),Z4929,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6064,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u102 Z2793 102),Z6914,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3763,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1052,Z5196,Z1052,Z1052⟩,⟨Z2131,Z6256,Z2131,Z2131⟩,⟨(R Z2990 u26 26),Z7104,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5413 u48 48) u112 112),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z6523 u94 94),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3184,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z621 15),Z4550,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,Z5850,Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R Z6724 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R (R Z7556 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3604,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z888 u26 26),Z5006,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6103,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u127 Z2837 127),Z6962,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z294,Z3811,Z294,Z294⟩,⟨Z1085,Z5260,Z1085,Z1085⟩,⟨Z2170,Z6320,Z2170,Z2170⟩,⟨(R u63 Z3025 63),Z7173,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4170,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1366 u28 28),(R (R Z5594 u48 48) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2519 49),Z6548,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R Z3225 u94 94),(R Z7380 u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z683,(R (R Z4716 u48 48) u112 112),Z683,Z683⟩,⟨(R (R Z1628 u24 24) u28 28),Z5943,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2670 u36 36),Z6754,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3405,Z7630,Z3405,Z3405⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z7695 u94 94),(R u1 Z5 1)⟩,⟨(R Z695 u46 46),Z4734,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5959,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u100 Z2679 100),Z6764,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z146,Z3617,Z146,Z146⟩,⟨(R u90 Z907 90),(R (R Z5032 u48 48) u112 112),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1960 102),(R (R Z6114 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2849 127),(R Z6983 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3820,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1096,Z5267,Z1096,Z1096⟩,⟨(R u108 Z2176 108),Z6348,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3050 127),Z7180,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4182,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1393,Z5635,Z1393,Z1393⟩,⟨(R u113 Z2527 113),Z6566,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3464,(R Z7741 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z739 15),Z4806,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5995,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u49 Z2719 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z188,Z3661,Z188,Z188⟩,⟨Z967,Z5082,Z967,Z967⟩,⟨Z2019,Z6163,Z2019,Z2019⟩,⟨(R (R Z2908 u88 88) u104 104),Z7052,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z360,Z3858,Z360,Z360⟩,⟨(R Z1154 u24 24),(R (R Z5323 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2241,Z2241⟩,⟨(R u108 Z3105 108),(R (R Z7214 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4298 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5706,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2543 49),Z6622,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R Z7800 u104 104),(R u1 Z43 1)⟩,⟨Z758,(R (R Z4890 u48 48) u112 112),Z758,Z758⟩,⟨Z1817,Z6032,Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z6873,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1006,(R (R Z5168 u48 48) u112 112),Z1006,Z1006⟩,⟨Z2104,Z6211,Z2104,Z2104⟩,⟨(R u113 Z2955 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1264 90),Z5372,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u110 Z2327 110),Z6443,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3151 127),Z7290,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z602,Z4464,Z602,Z602⟩,⟨(R Z1496 u94 94),(R (R Z5824 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2575 113),Z6703,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R Z3316 u112 112),(R (R Z7537 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4948 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),Z6071,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z6946 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3774,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1064,Z5205,Z1064,Z1064⟩,⟨Z2144,Z6272,Z2144,Z2144⟩,⟨(R u90 Z3001 90),Z7134,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z459,(R (R Z4108 u48 48) u112 112),Z459,Z459⟩,⟨(R u92 (R u90 Z1329 90) 92),(R (R Z5439 u48 48) u112 112),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6534,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3198 u46 46),Z7330,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4658 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1526 u26 26),(R (R Z5863 u48 48) u112 112),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2633 113),Z6735,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R (R Z7581 u94 94) u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R Z7702 u94 94),(R u1 Z9 1)⟩,⟨Z708,Z4757,Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5964,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2685 100),(R Z6772 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z163 u36 36),Z3632,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z922,Z5039,Z922,Z922⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6120,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2859,(R Z6990 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3828,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1112,Z5292,Z1112,Z1112⟩,⟨(R u110 Z2181 110),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3062 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z507,Z4202,Z507,Z507⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5649 u48 48) u112 112),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2531 113),Z6579,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R Z7751 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R (R Z4834 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨(R u113 Z2732 113),Z6810,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z974,(R (R Z5098 u48 48) u112 112),Z974,Z974⟩,⟨(R Z2027 u104 104),Z6176,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,Z7062,Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),Z3862,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1174,(R (R Z5348 u48 48) u112 112),Z1174,Z1174⟩,⟨(R u108 Z2278 108),(R (R Z6390 u24 24) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3111 108),(R (R Z7241 u94 94) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z576,Z4309,Z576,Z576⟩,⟨Z1452,Z5737,Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R Z6643 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3264,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R Z7830 u104 104),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),(R (R Z4900 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6042,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2779 u38 38),(R (R Z6887 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u92 Z1016 92),(R (R Z5179 u48 48) u112 112),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2115,Z6228,Z2115,Z2115⟩,⟨Z2965,(R (R Z7092 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1271 90),Z5402,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2347,(R Z6496 u94 94),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z7296 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4498 u48 48) u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1503,(R (R Z5834 u48 48) u112 112),Z1503,Z1503⟩,⟨Z2594,Z6715,Z2594,Z2594⟩,⟨Z3324,(R (R Z7544 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4980,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z6079,Z1897,Z1897⟩,⟨(R u63 Z2811 63),(R (R Z6951 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z287,Z3793,Z287,Z287⟩,⟨Z1074,(R (R Z5218 u48 48) u112 112),Z1074,Z1074⟩,⟨(R (R Z2159 u44 44) u46 46),Z6292,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u90 Z3009 90),Z7146,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z472,Z4126,Z472,Z472⟩,⟨Z1341,(R (R Z5484 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6539,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,(R Z7350 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4680 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5870 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6745,Z2645,Z2645⟩,⟨Z3380,Z7594,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7710 u94 94),(R u1 Z18 1)⟩,⟨(R Z718 u94 94),Z4765,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5974 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2692 100),Z6790,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z167 u36 36),Z3639,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z948,(R (R Z5051 u48 48) u112 112),Z948,Z948⟩,⟨Z1980,Z6136,Z1980,Z1980⟩,⟨Z2873,Z6999,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z341 79),Z3832,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1125 u88 88),Z5297,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2210 u44 44),(R (R Z6364 u24 24) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3073,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4238 u48 48) u112 112),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u92 Z1428 92),Z5661,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u113 Z2535 113),Z6595,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3251 127),Z7478,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7757,Z35⟩,⟨(R u79 Z748 79),(R (R Z4855 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),Z6007,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3691,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z992 u24 24) u28 28),Z5135,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z6180 u24 24) u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u49 Z2921 49),Z7073,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,Z3868,Z390,Z390⟩,⟨(R Z1180 u88 88),Z5360,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z6395 u24 24) u88 88),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z7254,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4356 u48 48) u112 112),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1465,(R (R Z5748 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u49 Z2551 49),(R Z6652 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3269 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3543,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z786 79),(R (R Z4917 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6048 u24 24) u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u102 Z2789 102),(R Z6906 u94 94),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3739,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1039,Z5191,Z1039,Z1039⟩,⟨Z2125,(R (R Z6240 u24 24) u88 88),Z2125,Z2125⟩,⟨Z2977,Z7098,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4034 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,Z5409,Z1280,Z1280⟩,⟨(R u110 (R u102 Z2383 102) 110),(R (R Z6508 u94 94) u104 104),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3175,(R (R Z7310 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4510,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨Z1510,(R (R Z5847 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6721,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z885 u26 26),(R (R Z4998 u48 48) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1905 102),Z6095,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2826 63),(R (R Z6957 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3800,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1082,Z5253,Z1082,Z1082⟩,⟨(R u108 Z2166 108),Z6300,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3019 63),Z7160,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4146,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1361,(R (R Z5503 u48 48) u112 112),Z1361,Z1361⟩,⟨(R u49 Z2514 49),(R Z6543 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u110 Z3215 110),Z7360,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z671,(R (R Z4710 u48 48) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5910 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,Z6749,Z2658,Z2658⟩,⟨Z3395,Z7609,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z7730 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z732 15),(R (R Z4780 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5990,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3645,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z961,Z5062,Z961,Z961⟩,⟨Z1996,(R Z6144 u104 104),Z1996,Z1996⟩,⟨Z2886,Z7037,Z2886,Z2886⟩⟩,⟨⟨Z349,Z3847,Z349,Z349⟩,⟨Z1129,(R (R Z5308 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u108 Z2218 108),(R (R Z6371 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R (R Z7208 u24 24) u88 88) u104 104),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4266,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5692,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2539 113),(R Z6604 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3255 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,Z7768,(R u1 Z39 1)⟩,⟨(R u79 Z753 79),(R (R Z4879 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1799 100),Z6023,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,Z6845,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3703,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z999,(R (R Z5144 u48 48) u112 112),Z999,Z999⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z7079,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3876,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1257 u26 26),Z5367,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2317 u46 46),(R (R Z6400 u24 24) u88 88),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3128 63),Z7269,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u92 Z594 92),Z4450,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1490,Z5817,Z1490,Z1490⟩,⟨(R u113 Z2571 113),Z6669,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3292 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z792 79),Z4930,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,Z6066,Z1871,Z1871⟩,⟨Z2794,(R (R Z6918 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R Z273 u38 38),Z3765,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1053,Z5197,Z1053,Z1053⟩,⟨Z2133,Z6260,Z2133,Z2133⟩,⟨(R Z2991 u26 26),(R Z7126 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5414 u48 48) u112 112),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6525 u94 94),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3186,(R (R Z7314 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z622 15),Z4621,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1520,(R (R Z5853 u48 48) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2622 113),Z6728,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,(R (R Z7564 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z889 u26 26),Z5007,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1956 102),Z6104,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),Z6963,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨Z1086,Z5261,Z1086,Z1086⟩,⟨Z2171,Z6328,Z2171,Z2171⟩,⟨(R u63 Z3036 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4174 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 Z1369 92),Z5595,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2520 49),Z6557,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3233 63),Z7387,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R (R Z4718 u48 48) u112 112),Z688,Z688⟩,⟨(R Z1629 u28 28),Z5947,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2671 u36 36),Z6756,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3408,(R Z7688 u94 94),Z3408,Z3408⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R Z7696 u94 94),(R u1 Z6 1)⟩,⟨Z702,(R (R Z4747 u48 48) u112 112),Z702,Z702⟩,⟨Z1659,Z5960,Z1659,Z1659⟩,⟨(R u100 Z2681 100),(R (R Z6765 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z147,Z3618,Z147,Z147⟩,⟨(R u90 Z908 90),Z5036,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z6115 u24 24) u88 88),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u127 Z2850 127),(R Z6984 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3823,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1100 u24 24),Z5286,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2177 108),(R (R Z6350 u24 24) u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3056 127),(R Z7181 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4186,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5639 u48 48) u112 112),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2528 113),Z6568,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3241 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,Z7745,(R u65 Z27 65)⟩,⟨(R u15 Z741 15),(R (R Z4809 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5996,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2724,(R (R Z6804 u24 24) u88 88),Z2724,Z2724⟩⟩,⟨⟨Z194,Z3663,Z194,Z194⟩,⟨Z969,(R (R Z5084 u48 48) u112 112),Z969,Z969⟩,⟨Z2022,Z6164,Z2022,Z2022⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7054 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z364,Z3859,Z364,Z364⟩,⟨Z1167,Z5340,Z1167,Z1167⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z7238 u94 94),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z562,(R (R Z4300 u48 48) u112 112),Z562,Z562⟩,⟨(R u92 Z1439 92),Z5707,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u49 Z2544 49),Z6623,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3260 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R Z7802 u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z759 15),(R (R Z4894 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6035,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2776 u38 38),Z6881,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3721,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u92 Z1010 92),(R (R Z5174 u48 48) u112 112),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2107,Z6212,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3882,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1265 90),(R (R Z5393 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u110 Z2328 110),Z6444,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3152 127),Z7291,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u92 Z603 92),Z4466,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1497 u94 94),(R (R Z5828 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2576 113),Z6712,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3317,(R (R Z7538 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4949,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),(R Z6074 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2801,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u102 Z283 102),Z3787,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1070,Z5206,Z1070,Z1070⟩,⟨Z2145,Z6283,Z2145,Z2145⟩,⟨Z3002,Z7135,Z3002,Z3002⟩⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5447,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6535,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,(R Z7343 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4659 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5864 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6738,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R Z7586 u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3434,(R Z7703 u94 94),(R u1 Z10 1)⟩,⟨(R u110 Z710 110),Z4760,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5968,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2687 100),Z6776,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R Z164 u36 36),Z3633,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z940,Z5040,Z940,Z940⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6128 u94 94),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2860,(R Z6994 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z3829,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1121,(R (R Z5294 u48 48) u112 112),Z1121,Z1121⟩,⟨Z2189,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z7191 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4204,Z512,Z512⟩,⟨(R u92 Z1425 92),Z5656,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2532 113),Z6580,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),(R Z7434 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R Z7752 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z745 79),Z4838,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R Z6002 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2733 113),Z6816,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z980,Z5127,Z980,Z980⟩,⟨(R Z2028 u104 104),(R (R Z6177 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2914 49),Z7067,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3863,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1176 u88 88),Z5352,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6391 u24 24) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u92 Z3112 92),(R Z7245 u94 94),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R Z586 u28 28),Z4310,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1453,(R (R Z5739 u48 48) u112 112),Z1453,Z1453⟩,⟨(R u49 Z2548 49),(R Z6646 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,Z7841,(R u65 Z64 65)⟩,⟨(R u15 Z764 15),Z4905,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6044,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2781,Z6891,Z2781,Z2781⟩⟩,⟨⟨Z255,Z3735,Z255,Z255⟩,⟨(R Z1019 u88 88),(R (R Z5187 u48 48) u112 112),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2119,Z6232,Z2119,Z2119⟩,⟨Z2966,(R (R Z7093 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z429,(R (R Z3958 u48 48) u112 112),Z429,Z429⟩,⟨Z1273,(R (R Z5404 u48 48) u112 112),Z1273,Z1273⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z6500 u94 94),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u127 Z3164 127),Z7304,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),(R (R Z4500 u48 48) u112 112),(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z1504,Z5836,Z1504,Z1504⟩,⟨(R u49 Z2595 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R (R Z7545 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4984,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1899 102),Z6080,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3794,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1075,Z5236,Z1075,Z1075⟩,⟨(R u110 (R u108 Z2163 108) 110),(R (R Z6294 u24 24) u88 88),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u90 Z3010 90),Z7149,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4138,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1355,(R (R Z5490 u48 48) u112 112),Z1355,Z1355⟩,⟨(R u49 Z2509 49),Z6540,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u110 Z3209 110),(R Z7351 u94 94),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4694 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5871 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z6746,Z2647,Z2647⟩,⟨Z3392,Z7595,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R (R Z7715 u94 94) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z727 15),Z4767,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5976 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2693 100),(R (R Z6793 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u100 Z174 100),Z3641,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z949,(R (R Z5052 u48 48) u112 112),Z949,Z949⟩,⟨Z1983,Z6139,Z1983,Z1983⟩,⟨(R Z2881 u24 24),Z7000,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3842,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5299 u48 48) u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2212 u44 44),(R (R Z6366 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3082,(R (R Z7205 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4240 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u92 Z1429 92),Z5662,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2536 113),Z6596,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3252 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7758,(R u1 Z36 1)⟩,⟨(R u79 Z749 79),Z4858,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1796 100),Z6008,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),(R Z6836 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z218,Z3694,Z218,Z218⟩,⟨(R (R Z995 u24 24) u28 28),Z5136,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6184,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u49 Z2932 49),Z7074,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3873,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1181,Z5361,Z1181,Z1181⟩,⟨Z2295,(R (R Z6396 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u108 (R u92 Z3117 92) 108),Z7255,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4422,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1470,(R (R Z5749 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2568 113),Z6663,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3553,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z787 79),Z4920,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1860 100),Z6062,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2790,Z6907,Z2790,Z2790⟩⟩,⟨⟨(R Z270 u38 38),Z3741,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1048,Z5192,Z1048,Z1048⟩,⟨Z2128,Z6244,Z2128,Z2128⟩,⟨(R Z2987 u26 26),Z7099,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4036 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1287,Z5411,Z1287,Z1287⟩,⟨(R u110 Z2384 110),(R Z6511 u94 94),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3177,(R (R Z7311 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z618,(R (R Z4538 u48 48) u112 112),Z618,Z618⟩,⟨Z1514,(R (R Z5848 u48 48) u112 112),Z1514,Z1514⟩,⟨(R u49 Z2610 49),Z6722,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3601,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z886 u26 26),Z4999,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1906 102),Z6096,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2829,(R (R Z6958 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u102 Z292 102),Z3805,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1083,(R (R Z5254 u48 48) u112 112),Z1083,Z1083⟩,⟨(R u110 Z2168 110),Z6312,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u63 Z3023 63),Z7162,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4158,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1363 u28 28),(R (R Z5504 u48 48) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2515 49),(R Z6544 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u110 Z3217 110),Z7361,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z676,(R (R Z4712 u48 48) u112 112),Z676,Z676⟩,⟨Z1606,Z5918,Z1606,Z1606⟩,⟨Z2665,(R (R Z6750 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3397,Z7610,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R Z7732 u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z734 15),Z4782,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5991,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3647,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z964,(R (R Z5069 u48 48) u112 112),Z964,Z964⟩,⟨Z2001,Z6147,Z2001,Z2001⟩,⟨Z2896,(R (R Z7039 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z353,Z3848,Z353,Z353⟩,⟨Z1148,(R (R Z5309 u48 48) u112 112),Z1148,Z1148⟩,⟨(R u108 Z2219 108),(R (R Z6372 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7209 u24 24) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4270,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5694 u48 48) u112 112),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2540 113),Z6607,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3256 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,(R Z7781 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),Z4880,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1800 100),Z6024,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2757,Z6846,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1000,Z5145,Z1000,Z1000⟩,⟨Z2084,Z6203,Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3878,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R (R Z5369 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2318 u46 46),Z6416,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3137 63),Z7270,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4454 u48 48) u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1491,Z5818,Z1491,Z1491⟩,⟨(R u113 Z2572 113),Z6670,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3294 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z87,Z3561,Z87,Z87⟩,⟨(R Z810 u112 112),(R (R Z4933 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1885,Z6067,Z1885,Z1885⟩,⟨(R u102 Z2795 102),Z6922,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z275,Z3767,Z275,Z275⟩,⟨Z1057,Z5200,Z1057,Z1057⟩,⟨Z2134,Z6264,Z2134,Z2134⟩,⟨Z2992,(R Z7127 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1322 90),Z5415,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R u110 Z2397 110) u112 112),(R Z6527 u94 94),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨Z3188,(R (R Z7317 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4634 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1521 u26 26),(R (R Z5857 u48 48) u112 112),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2623 113),Z6731,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3363,(R (R Z7565 u24 24) u88 88),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z901 90),(R (R Z5008 u48 48) u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1957 102),Z6107,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2841 127),(R Z6964 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3814,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1093,Z5262,Z1093,Z1093⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6342,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R u63 Z3037 63),(R Z7177 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4176 u48 48) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1370 92),(R (R Z5604 u48 48) u112 112),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2524 49),Z6559,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3235 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z692,(R (R Z4720 u48 48) u112 112),Z692,Z692⟩,⟨(R Z1630 u24 24),Z5954,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2672 u36 36),(R Z6757 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3412,(R Z7689 u94 94),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33308 ok33308)
