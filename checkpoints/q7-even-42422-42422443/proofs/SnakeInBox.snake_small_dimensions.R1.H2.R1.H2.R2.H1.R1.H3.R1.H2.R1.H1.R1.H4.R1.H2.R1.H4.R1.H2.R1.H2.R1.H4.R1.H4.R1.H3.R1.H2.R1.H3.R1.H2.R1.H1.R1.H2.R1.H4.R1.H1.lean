import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s34808 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3326211) (lf 882796796362145812) (lf 548869)) (node (lf 270353) (lf 1116971880478769168) (lf 270353) (lf 270353)) (node (lf 12953526433) (lf 9150395804158429397038) (lf 12953526433) (lf 12953526433)) (node (lf 62129453998121) (lf 1135039055815114836) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597722763) (lf 3473719) (lf 1098986072627380266) (lf 9597722763)) (node (lf 33538124898317) (lf 837755299040804892) (lf 33538124898317) (lf 33538124898317)) (node (lf 981897982089117834) (lf 900818887158333492) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 891794096455729172) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 3342691) (lf 1062977068562481256) (lf 9731940489)) (node (lf 1089973376486105234) (lf 837768490630152232) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1108007568553853078) (lf 9298276005921082507318) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461493) (lf 115461875818578) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6107144219) (lf 136352529055840) (lf 6107144219) (lf 6107144219)) (node (lf 106115288719541) (lf 6862999537914772619308) (lf 106115288719541) (lf 106115288719541)) (node (lf 16913244378) (lf 109957605851208) (lf 16913244378) (lf 16913244378)) (node (lf 114852675792889672658419804) (lf 828737102253850632) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 1098959680723976212) (lf 1409359877)) (node (lf 12081004676) (lf 810733698323644444) (lf 12081004676) (lf 12081004676)) (node (lf 1630279) (lf 9150449847353957941294) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 13154902111) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 3522881) (lf 1044942877635706930) (lf 42333143965709)) (node (lf 15906218125) (lf 8043681221830785957916) (lf 15906218125) (lf 15906218125)) (node (lf 16040714443) (lf 981883680853753908) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 107763280371750) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161191059) (lf 3506545) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 102259682132008) (lf 134702591025331) (lf 134702591025331)) (node (lf 991329) (lf 963872580610719802) (lf 991329) (lf 991329)) (node (lf 16712130743) (lf 1044943972181205062) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025421) (lf 79169937801232) (lf 33537051025421) (lf 33537051025421)) (node (lf 102816351084699) (lf 837764095133827116) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 1117002666804510792) (lf 942187) (lf 942187)) (node (lf 1153060609204256988) (lf 8707854069482969071624) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 8707628905994274553894) (lf 9597689991)) (node (lf 126455515504774) (lf 774704904257503260) (lf 126455515504774) (lf 126455515504774)) (node (lf 7896134315035445444742) (lf 1116988373153251374) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722712141) (lf 1062924286098661384) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 774698310208405636) (lf 3408207) (lf 1062957276547874872) (lf 774698310208405636)) (node (lf 16174669997) (lf 85768350105628) (lf 16174669997) (lf 16174669997)) (node (lf 63227757748243) (lf 7896044233139708969014) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896947) (lf 1004403883919212594) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516339626117) (lf 3539325) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 963880277192015912) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 9150485886046581620800) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775456441) (lf 1062977062656868447) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572181645) (lf 9150368766067990708240) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 9298059827641410191404) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906709733) (lf 1135026961187029068) (lf 15906709733) (lf 15906709733)) (node (lf 2056415) (lf 882798994848563212) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2751602697) (lf 3391789) (lf 9003074048749571244070) (lf 2751602697)) (node (lf 90068884478223274941366282) (lf 8043591149838238384156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 7084387492795500675124) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007368016167084) (lf 1004418175020449804) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222791) (lf 3244381) (lf 1099005860212703292) (lf 11745222791)) (node (lf 63225610018867) (lf 864785690750451752) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045651) (lf 1116992771199696950) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 1062950674377728056) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 98961147322420) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 136347495596072) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 1080969471202066496) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 666607515668217864) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 7084387473004291375120) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 963864884700430380) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 1117005965339394126) (lf 16040927463) (lf 16040927463)) (node (lf 8657969217) (lf 1098955282677465100) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 6789203541226405904404) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 79171280338960) (lf 6509830161) (lf 6509830161)) (node (lf 581699) (lf 819750795330633774) (lf 581699) (lf 581699)) (node (lf 108807751456828358694338600) (lf 1117010363385905238) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 3391803) (lf 9003074050948594499626) (lf 11476787339)) (node (lf 1351139265865949226) (lf 7379562406379015110684) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 59929625469003) (lf 9298059832039456702516) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855513644349823500462) (lf 990873288258060308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715081) (lf 3178861) (lf 9003002015344788996178) (lf 10805715081)) (node (lf 31339638579221) (lf 98961684070440) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510272585) (lf 864793388674187322) (lf 6510272585) (lf 6510272585)) (node (lf 1117027414004498612) (lf 122610312052828) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537361555) (lf 7084252365015470014480) (lf 10537361555) (lf 10537361555)) (node (lf 105565532897460) (lf 810742497369554988) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553297944732) (lf 927851480844189768) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067245805) (lf 107761266819080) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122437) (lf 3424537) (lf 990899680093896724) (lf 1122437)) (node (lf 125356406571140) (lf 900805692213231644) (lf 125356406571140) (lf 125356406571140)) (node (lf 98530627489893313900199942) (lf 95663149383726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 860288693024784392) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000833945388945089052676) (lf 3227975) (lf 8707908135768241799218) (lf 81000833945388945089052676)) (node (lf 11142328850567594852390) (lf 963856087936237596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092016033906830) (lf 1135006070466052148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 1004418176765280294) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161240211) (lf 3277173) (lf 14161240211) (lf 14161240211)) (node (lf 12416622741) (lf 900825483422728232) (lf 12416622741) (lf 12416622741)) (node (lf 51133398278219) (lf 963872581281824826) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 1044946171204460618) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 1134986279256391696) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998078634) (lf 7379562415175108132908) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 1117005965339246668) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 6567707499954620760076) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208351879) (lf 3260711) (lf 882806693174902822) (lf 11208351879)) (node (lf 57728185999399) (lf 6641611578635998052380) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 9150548926545760272430) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 1004393985764278284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3195219) (lf 8707908139066776682552) (lf 1171471)) (node (lf 12953428113) (lf 8043744272225569259548) (lf 12953428113) (lf 12953428113)) (node (lf 102158438002440724053245970) (lf 7379562420672666271798) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 107764085678130) (lf 16846332147) (lf 16846332147))) (node (node (lf 98966046916740) (lf 3539327) (lf 98966046916740) (lf 98966046916740)) (node (lf 100617327796375) (lf 117653516156968) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 981890277923455040) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 5460866824533992112136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990879889489084556) (lf 7379508356586416799760) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311925) (lf 94564443062316) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443613413) (lf 1117024657037197388) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 882803392895139852) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79791760605864921497911300) (lf 3440943) (lf 828755793951522858) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 9297969746852769595420) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033081294923) (lf 9150422829054728552500) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399366828) (lf 1062972117002059788) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1187857) (lf 3375457) (lf 1098987173883838534) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 94564442800168) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241820693) (lf 100062001266742) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582389332) (lf 13154902076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1543675913) (lf 105558753960000) (lf 1543675913) (lf 1543675913)) (node (lf 66524279136297) (lf 119853210615848) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057741) (lf 981890278326222912) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 9002677715489687502856) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 864770298930003984) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 1080958476085887020) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 117654187327572) (lf 16040911047) (lf 16040911047)) (node (lf 17249050817) (lf 1044942875085570060) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 9002812830075578630164) (lf 1597573)) (node (lf 12953329809) (lf 963849491537641488) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 837765193840148526) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 1080983764853325914) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 3277117) (lf 107764085391410) (lf 13624500363)) (node (lf 11611234445) (lf 8043645193033766928412) (lf 11611234445) (lf 11611234445)) (node (lf 1495245658989871116) (lf 1080962874132234292) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 13577380161132323242088) (lf 1062972117538930708) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 3309933) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 864791188308672552) (lf 64324987412501) (lf 64324987412501)) (node (lf 991319) (lf 9298023806540972556346) (lf 991319) (lf 991319)) (node (lf 8121147479) (lf 129755526979692) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 702640713149677584) (lf 12550627475) (lf 12550627475)) (node (lf 136352328261812) (lf 7379517379178834346028) (lf 136352328261812) (lf 136352328261812)) (node (lf 778327) (lf 1080973869248577608) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 909834885995773960) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 9002902902068126203924) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1134992876326158364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 927837186387722286) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 107761267105800) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 3162443) (lf 1044936275599523896) (lf 95117487743115)) (node (lf 11745452175) (lf 1116978477548535836) (lf 11745452175) (lf 11745452175)) (node (lf 16174882961) (lf 9298140896832749518900) (lf 16174882961) (lf 16174882961)) (node (lf 17248952553) (lf 1098983323579875366) (lf 17248952553) (lf 17248952553))) (node (node (lf 1946329107) (lf 3449251) (lf 1946329107) (lf 1946329107)) (node (lf 1098979476296319124) (lf 963875879145439272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439179) (lf 1116994970223116346) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440393833) (lf 1004423677276291154) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663780156267462668) (lf 774698307187736592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 864785692898099244) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 6443139148) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 6272640659568023879692) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13356032135) (lf 3424553) (lf 1098969576328626214) (lf 13356032135)) (node (lf 1333122668064743462) (lf 783712102706954268) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 7047028745) (lf 9150666020136072118318) (lf 7047028745) (lf 7047028745)) (node (lf 110016382146554406048989228) (lf 1004403881369075724) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5301739535) (lf 3178841) (lf 115461874925628) (lf 5301739535)) (node (lf 105564794618000) (lf 1080949679992864796) (lf 105564794618000) (lf 105564794618000)) (node (lf 1089990970954113218) (lf 8855301946572114755638) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880243) (lf 107764958822456) (lf 16577880243) (lf 16577880243))) (node (node (lf 188435) (lf 109955995164712) (lf 188435) (lf 188435)) (node (lf 9076653869361651925158) (lf 138546787221544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817037) (lf 1135012667535753280) (lf 53332555817037) (lf 53332555817037)) (node (lf 1121531563521933496) (lf 630578718649188360) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270351) (lf 810727104206766096) (lf 270351) (lf 270351)) (node (lf 33538661785629) (lf 8043708252224643252268) (lf 33538661785629) (lf 33538661785629)) (node (lf 2007269) (lf 113256140800078) (lf 2007269) (lf 2007269)) (node (lf 8658067577) (lf 882806691430072332) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 109960357789828) (lf 3162419) (lf 909820588183748650) (lf 109960357789828)) (node (lf 102816082649227) (lf 819740900531290140) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291179273090748661770) (lf 7600923348458071916596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 765693306889125908) (lf 7584211023) (lf 7584211023))) (node (node (lf 1224988445433233416) (lf 3490145) (lf 1098989372907094090) (lf 1224988445433233416)) (node (lf 102816485367955) (lf 819750793317302312) (lf 102816485367955) (lf 102816485367955)) (node (lf 5839151175) (lf 963870382258569270) (lf 5839151175) (lf 5839151175)) (node (lf 112434676543674628493180980) (lf 129757338239036) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 172041) (lf 136347495530563) (lf 172041) (lf 172041)) (node (lf 66524816023605) (lf 138546787385384) (lf 66524816023605) (lf 66524816023605)) (node (lf 51132995575837) (lf 1080969471202164800) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846119099) (lf 9002758780282980319240) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 900799095412162576) (lf 1564823) (lf 1564823)) (node (lf 1581121) (lf 9298239971626505338924) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 119853210615892) (lf 15503777959) (lf 15503777959)) (node (lf 1157563659344281792) (lf 9002956940865608237068) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1204363) (lf 3440913) (lf 8560117993903508357140) (lf 1204363)) (node (lf 417827) (lf 1116971880478933008) (lf 417827) (lf 417827)) (node (lf 109964384813188) (lf 7600923345159537033262) (lf 109964384813188) (lf 109964384813188)) (node (lf 1080992019110461640) (lf 1117024657037197408) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42332338626571) (lf 3408193) (lf 891820490304831538) (lf 42332338626571)) (node (lf 130303739125901) (lf 9298023790048298139676) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339946054) (lf 927840485727911988) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200706664) (lf 860285396503117862) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570453523) (lf 3408241) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299797) (lf 100062001020968) (lf 64325524299797) (lf 64325524299797)) (node (lf 696393) (lf 102260219150394) (lf 696393) (lf 696393)) (node (lf 7986667575) (lf 134153572876383) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 810727101253877776) (lf 14698373275) (lf 14698373275)) (node (lf 33539064422427) (lf 7379535393577343860780) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 963880277863219272) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975724) (lf 1062957273326649352) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1105927) (lf 3359007) (lf 8707908119275567382548) (lf 1105927)) (node (lf 127005338427527) (lf 7379472334386467536924) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023109831) (lf 963865983540953134) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 1004418174752014344) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293082253) (lf 3293515) (lf 909834889216999480) (lf 95118293082253)) (node (lf 16040452239) (lf 9150512887853136592924) (lf 16040452239) (lf 16040452239)) (node (lf 16107815056) (lf 9150666023434607001652) (lf 16107815056) (lf 16107815056)) (node (lf 1990771) (lf 122608701227050) (lf 1990771) (lf 1990771))) (node (node (lf 5704687637) (lf 3375485) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 1116998268757737512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 900825483691229248) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121032761) (lf 1044956066809110620) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506572230797) (lf 7379481334988652527632) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 900814488574951468) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 981902372551442508) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 8560036924712169029644) (lf 2105567) (lf 2105567)))) (node (node (node (lf 22541129293831) (lf 3244331) (lf 1098986072358944806) (lf 22541129293831)) (node (lf 32438747504683) (lf 7084360458003596869660) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512009) (lf 819754094670823476) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091621) (lf 122608700981260) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745239183) (lf 3359067) (lf 134153572876348) (lf 11745239183)) (node (lf 131954281660560) (lf 9298239962830412316700) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 900819987475267638) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 1004413779926663224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 94563100811308) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 117653516222504) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 9298086860234290741312) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615731) (lf 8707493781512778776584) (lf 8389615731) (lf 8389615731))) (node (node (lf 778255) (lf 7084369458605781860368) (lf 778255) (lf 778255)) (node (lf 95507501207548606221221916) (lf 94564443127852) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7047274567) (lf 963883576398102606) (lf 7047274567) (lf 7047274567)) (node (lf 8658034801) (lf 9002839847275296391180) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2885787659) (lf 3326259) (lf 909834888277475370) (lf 2885787659)) (node (lf 1053937981860438154) (lf 7379535384781250838556) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410416439435) (lf 864790090944610356) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 122605479100436) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956877) (lf 3195235) (lf 1098993770953605202) (lf 9731956877)) (node (lf 133603213598867) (lf 95663149137960) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 1116992771199860790) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 122608835657798) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 466953) (lf 13087014996) (lf 466953) (lf 466953)) (node (lf 4362543145) (lf 7379481350381815316524) (lf 4362543145) (lf 4362543145)) (node (lf 105180088500219139439820828) (lf 9298239982621621616704) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 68727329366109) (lf 8707628889501600137224) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270365) (lf 9298059812248247402512) (lf 270365) (lf 270365)) (node (lf 11806492703664705601592) (lf 7600869301964008489006) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 62129454243881) (lf 131948912312404) (lf 62129454243881) (lf 62129454243881)) (node (lf 3219847) (lf 9003056020057410568204) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 6789167512429386874900) (lf 155655)) (node (lf 532513) (lf 1134986279256686608) (lf 532513) (lf 532513)) (node (lf 17248559289) (lf 9297969756748374245422) (lf 17248559289) (lf 17248559289)) (node (lf 66527500509225) (lf 1135043453861691476) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403029131) (lf 3506487) (lf 8707854088174666743850) (lf 10403029131)) (node (lf 59927477723179) (lf 8855274910680699322396) (lf 59927477723179) (lf 59927477723179)) (node (lf 1053955576127045770) (lf 7896107282434980642868) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 909808494965243924) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 3178857) (lf 1099005865581510760) (lf 10805715085)) (node (lf 1089973376620322962) (lf 864790088797028392) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798001593970114710) (lf 7379562422871689527354) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982863588) (lf 115461875032146) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3959644179) (lf 702640709391581200) (lf 3959644179) (lf 3959644179)) (node (lf 136901614297269) (lf 7084360466799689891884) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832844956) (lf 1135017065582264392) (lf 14832844956) (lf 14832844956)) (node (lf 114852675792889672658419772) (lf 882806691161636872) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 891820488291565588) (lf 1409392645)) (node (lf 15302295724) (lf 819740897712603164) (lf 15302295724) (lf 15302295724)) (node (lf 47834058006599) (lf 9298023799943902789678) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 1004379691844468744) (lf 7315742795) (lf 7315742795))) (node (node (lf 42334217707533) (lf 3547567) (lf 1062957276145221682) (lf 42334217707533)) (node (lf 1433647) (lf 900805693824106524) (lf 1433647) (lf 1433647)) (node (lf 13893197967) (lf 98962489638964) (lf 13893197967) (lf 13893197967)) (node (lf 16175194345) (lf 122608701194278) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 3539313) (lf 12013723795) (lf 12013723795)) (node (lf 12148170901) (lf 102260219002920) (lf 12148170901) (lf 12148170901)) (node (lf 991305) (lf 102261024522298) (lf 991305) (lf 991305)) (node (lf 16577880279) (lf 1062958370959122502) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 79170474672144) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109995) (lf 8855274919476792344620) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 1135017065582428232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056887) (lf 8707908112678497615880) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 801731997163995174) (lf 10134560903)) (node (lf 126456052375686) (lf 8855211860285916020764) (lf 126456052375686) (lf 126456052375686)) (node (lf 8486430125394151096454) (lf 1135002771931168814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722712109) (lf 1098983321566609416) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 774704907479523466) (lf 3490127) (lf 1098986073566904376) (lf 774704907479523466)) (node (lf 12953444497) (lf 1080949679992766492) (lf 12953444497) (lf 12953444497)) (node (lf 63228026183699) (lf 837769592691966006) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332403) (lf 122607492366386) (lf 8255332403) (lf 8255332403))) (node (node (lf 810733704834072708) (lf 3359103) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669491) (lf 109957605818408) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 9298059838636526469184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283625) (lf 1062977070374420584) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 720662262378037388) (lf 9297942718657935556624) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860061) (lf 927836086473424940) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 131948912312396) (lf 16443580645) (lf 16443580645)) (node (lf 2056383) (lf 8560054939110678544396) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4899086345) (lf 3506477) (lf 801734196187250730) (lf 4899086345)) (node (lf 90068884532266470469812234) (lf 810733701276532764) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15638012041) (lf 837768491838160948) (lf 15638012041) (lf 15638012041)) (node (lf 1080994218402152620) (lf 1004423672578670604) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892706439) (lf 3277149) (lf 1099008059235991612) (lf 13892706439)) (node (lf 92484965266054652776169490) (lf 900814488306286632) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51132995624981) (lf 927841585239539766) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867061) (lf 1062972119954849848) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642887) (lf 98961684070435) (lf 14429642887) (lf 14429642887)) (node (lf 4362543159) (lf 138546787287080) (lf 4362543159) (lf 4362543159)) (node (lf 53332555767885) (lf 1116998268757901376) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599019) (lf 882786899952041992) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 837748701165731856) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 9150548925446248644652) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 1135020364117311566) (lf 16577798375) (lf 16577798375)) (node (lf 8657838145) (lf 891820487754694668) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 801722101559345172) (lf 1106053)) (node (lf 6510092321) (lf 1080943082922999824) (lf 6510092321) (lf 6510092321)) (node (lf 614467) (lf 819750796135940142) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 1135024762163822678) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624270987) (lf 3506491) (lf 828760191998033970) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 864776895462899740) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132458688525) (lf 927840484519936052) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 1004423673115541524) (lf 1974385) (lf 1974385))) (node (node (lf 1187977) (lf 3195245) (lf 8707908158857985982556) (lf 1187977)) (node (lf 64325255864371) (lf 98962489376808) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120967255) (lf 864793389479493690) (lf 8120967255) (lf 8120967255)) (node (lf 1135041812513980596) (lf 127556503724136) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537361547) (lf 7379400270195359711248) (lf 10537361547) (lf 10537361547)) (node (lf 1116998273120780468) (lf 9150395803058917769260) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16913244316) (lf 963880277192114248) (lf 16913244316) (lf 16913244316)) (node (lf 139105067245789) (lf 990866690986704904) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221568645) (lf 3473689) (lf 1044942875622440980) (lf 13221568645)) (node (lf 1368103) (lf 85767007567900) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 963865983540887598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 1004403881100640264) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017446539126980612) (lf 3260743) (lf 107764488044600) (lf 81000834017446539126980612)) (node (lf 11142328850567594852366) (lf 981870486714155036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174932169) (lf 963869282746941492) (lf 16174932169) (lf 16174932169)) (node (lf 17248952557) (lf 1004423674323501094) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161436819) (lf 3309941) (lf 14161436819) (lf 14161436819)) (node (lf 16443187381) (lf 105558217064488) (lf 16443187381) (lf 16443187381)) (node (lf 104576584825608357357961290) (lf 9150548933142830039098) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577650871) (lf 1044957722653294666) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127537679366701088780) (lf 7379472327789397770256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004372998078618) (lf 864785691555921964) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 1135020364117164108) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 6789068428839538032652) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 107763280085030) (lf 13355835527)) (node (lf 57727112241161) (lf 6715398554930970476572) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028807) (lf 1080959575597514798) (lf 7047028807) (lf 7047028807)) (node (lf 62129722466349) (lf 1004396184787566604) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140973579) (lf 3227987) (lf 9003074058645175894072) (lf 1140973579)) (node (lf 16174817453) (lf 963856088607408156) (lf 16174817453) (lf 16174817453)) (node (lf 102158438020455122562727954) (lf 864791189114060854) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 122608701292594) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 783712101566103580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418983) (lf 6443073576) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 105559559340096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153058410315284712) (lf 6124949611188743929864) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990878240020267148) (lf 810727102864588816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738221912093) (lf 1116987273641558060) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676933) (lf 1135039055815114828) (lf 15906676933) (lf 15906676933)) (node (lf 1958111) (lf 8560090967907697573900) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79174032212100) (lf 3457327) (lf 882806693443338282) (lf 79174032212100)) (node (lf 102815948431499) (lf 6863008536317934354460) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435877294091) (lf 9297996781644673400884) (lf 43435877294091) (lf 43435877294091)) (node (lf 1957999) (lf 1098983321835044876) (lf 1957999) (lf 1957999))) (node (node (lf 18143082815497) (lf 3408225) (lf 990902981850005578) (lf 18143082815497)) (node (lf 102816619602099) (lf 1080958476085461032) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852433429) (lf 1080963973643927606) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582389300) (lf 13154115644) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3825393673) (lf 5637767203) (lf 3825393673) (lf 3825393673)) (node (lf 8120639543) (lf 1135026961187029032) (lf 8120639543) (lf 8120639543)) (node (lf 53332555702301) (lf 8855419045659984740416) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 882796795556839432) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 864770299735310352) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 1116987273641721900) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1080981565829988436) (lf 16040911015) (lf 16040911015)) (node (lf 17249018097) (lf 1062957273595084812) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 828743699323617300) (lf 1138823)) (node (lf 105563922071696) (lf 9150548910053085855760) (lf 105563922071696) (lf 105563922071696)) (node (lf 1663171) (lf 837765194645454894) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 1117012562409160794) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7453250302387237781643) (lf 3326269) (lf 1044932977064640562) (lf 7453250302387237781643)) (node (lf 15906218155) (lf 864776896805077020) (lf 15906218155) (lf 15906218155)) (node (lf 12249124504285601153036) (lf 1116991671688069172) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171752) (lf 1098983322371915796) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570207763) (lf 3342701) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 900819985864507432) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510256201) (lf 900822185156345914) (lf 6510256201) (lf 6510256201)) (node (lf 8121147447) (lf 129755526299743) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 9150287701274697891856) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 819749696624312364) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 1117002666804412488) (lf 778319) (lf 778319)) (node (lf 141304224653533) (lf 945863683014803464) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1220741) (lf 3473693) (lf 8117513229723985657876) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 6641602571436743295004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113812943986823) (lf 927837187193028654) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 122608700948488) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 3195211) (lf 1062950674377441336) (lf 95118293049483)) (node (lf 16040452267) (lf 1134992876326453276) (lf 16040452267) (lf 16040452267)) (node (lf 16107815112) (lf 1080962874132398132) (lf 16107815112) (lf 16107815112)) (node (lf 17248952553) (lf 1099000915765919782) (lf 17248952553) (lf 17248952553))) (node (node (lf 1946329093) (lf 3539321) (lf 1946329093) (lf 1946329093)) (node (lf 1499191) (lf 981890277923356712) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 1135009369001033786) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121131113) (lf 1044950569250971730) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127663781805736230924) (lf 9150359758868735950864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 8855301941074556616748) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 131948912214092) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 6789149493632830849036) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7305658333200028598407) (lf 3522857) (lf 945863685028069414) (lf 7305658333200028598407)) (node (lf 10920940896786378440712) (lf 783712103512260636) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490512069) (lf 7084369478396991160372) (lf 13490512069) (lf 13490512069)) (node (lf 110016824868412175078228012) (lf 122604942229516) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5301985295) (lf 3211609) (lf 120959433146428) (lf 5301985295)) (node (lf 131954281660588) (lf 1116978477548699676) (lf 131954281660588) (lf 131954281660588)) (node (lf 981902380672499858) (lf 9150449851752004452406) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315731) (lf 107764488331320) (lf 16846315731) (lf 16846315731))) (node (node (lf 188423) (lf 6442778659) (lf 188423) (lf 188423)) (node (lf 9076653869361651925142) (lf 113255335444520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 927847081992372288) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315186360) (lf 882782501905465352) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 778273) (lf 8855247882485865283600) (lf 778273) (lf 778273)) (node (lf 68723570810925) (lf 927836087681400876) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876165) (lf 1080977167783460942) (lf 1876165) (lf 1876165)) (node (lf 8658067569) (lf 8117396131735627300876) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 109960827576454) (lf 3227955) (lf 1044928579018129450) (lf 109960827576454)) (node (lf 129205167055019) (lf 9150404801462079504412) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233316286277107722) (lf 864790090139303988) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 1004396185324437524) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224996691971784716) (lf 3514795) (lf 990907379896516690) (lf 1224996691971784716)) (node (lf 133603213615283) (lf 837765192095219752) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116164807) (lf 9150548930943806783542) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187076642734132) (lf 134155384815676) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 466965) (lf 117660831105108) (lf 466965) (lf 466965)) (node (lf 3825639465) (lf 1117024657037197352) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 1116998268757999680) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 6789167505832317108232) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826967) (lf 900799095949033488) (lf 1826967) (lf 1826967)) (node (lf 35738222010401) (lf 9298276000423524368428) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076870068535266164902) (lf 1080983764853276756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 8560280119092047478796) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 873778601320824964) (lf 3457297) (lf 8707691946493453205524) (lf 873778601320824964)) (node (lf 12148121733) (lf 1134986279256850448) (lf 12148121733) (lf 12148121733)) (node (lf 1026930679425286276) (lf 864786791604420654) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117020816129425608) (lf 1135039055815114848) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 15944059559941) (lf 3440961) (lf 909834888814346290) (lf 15944059559941)) (node (lf 1417357) (lf 900805692481929244) (lf 1417357) (lf 1417357)) (node (lf 12322920488879339945998) (lf 8855364995867386429492) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 860288695038050342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 3441009) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1116992771199516712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 991317) (lf 102261024456762) (lf 991317) (lf 991317)) (node (lf 16712130803) (lf 134155385471092) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 819734300642836496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 837764093791649836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 9150548940839411433544) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153060609606975708) (lf 1098986070345678856) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 9003056024455457079316) (lf 2617319431)) (node (lf 127005875298439) (lf 774704902915325980) (lf 127005875298439) (lf 127005875298439)) (node (lf 118211393151111) (lf 981880382318870574) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 1004423672310235144) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049477) (lf 3342667) (lf 945863686236028984) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 9298086840443081441308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955221397648) (lf 9298239976024551850036) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986913395) (lf 891806191083634730) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 1135012667535654952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 900825484228100160) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943288) (lf 1044957723861254236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521223348365) (lf 783705505637187600) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504349) (lf 900814489111822380) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 117654187327564) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 8707610877302113878028) (lf 2105535) (lf 2105535)))) (node (node (node (lf 40133315338247) (lf 3260715) (lf 8560280133385698639910) (lf 40133315338247)) (node (lf 58827831894059) (lf 7379508363183486566428) (lf 58827831894059) (lf 58827831894059)) (node (lf 128106595147913) (lf 8855256909476329340980) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091565) (lf 891789698409218060) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892722831) (lf 3391835) (lf 1044956066809086012) (lf 13892722831)) (node (lf 131954281644176) (lf 9298275991627431346204) (lf 131954281644176) (lf 131954281644176)) (node (lf 6241820755) (lf 9150485880549023481910) (lf 6241820755) (lf 6241820755)) (node (lf 2007157) (lf 1004418177973239864) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 1135001672419401772) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 119852807913512) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 963875879145603136) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 6272559592575707807752) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614215221262) (lf 819734302656217104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 95509714830349899919687724) (lf 1080958476085788716) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7047274535) (lf 9150548944137946316878) (lf 7047274535) (lf 7047274535)) (node (lf 8658034785) (lf 107761535254540) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 5033271307) (lf 3522869) (lf 945863685296504874) (lf 5033271307)) (node (lf 1053944578930204810) (lf 837755297698627612) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129206509461643) (lf 8855301945472603127860) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 107764958527508) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956873) (lf 3228003) (lf 1044956072983199836) (lf 9731956873)) (node (lf 837769598330101906) (lf 95663954444328) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1108007568553951430) (lf 1135007169977778230) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 111063829307466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428900450144256008) (lf 136352529055828) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 66524816023593) (lf 783720898799976492) (lf 66524816023593) (lf 66524816023593)) (node (lf 105181121531399715726983196) (lf 9298276011418640646208) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329366077) (lf 882803392626704392) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2214830097) (lf 79170474967056) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 810743596075876398) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129454227497) (lf 136347495694420) (lf 62129454227497) (lf 62129454227497)) (node (lf 3285391) (lf 9003074034455920082956) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 882798995385434132) (lf 155659)) (node (lf 794657) (lf 927820694518611984) (lf 794657) (lf 794657)) (node (lf 17248559265) (lf 6863008546213539004462) (lf 17248559265) (lf 17248559265)) (node (lf 108807751488355205487820872) (lf 981902372954128470) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476770955) (lf 3522871) (lf 8707908131370195288106) (lf 11476770955)) (node (lf 59926403964941) (lf 9150422815860589019164) (lf 59926403964941) (lf 59926403964941)) (node (lf 1053962173196812426) (lf 900818887963639860) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 1004413777510744084) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 3211625) (lf 1099008064604766316) (lf 10805715085)) (node (lf 1482805) (lf 900818886352863272) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 864793388137316410) (lf 6510272597) (lf 6510272597)) (node (lf 9298276040563618513076) (lf 122609640964178) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107127827) (lf 6641530507245635469328) (lf 6107127827) (lf 6107127827)) (node (lf 136902151184567) (lf 810742496027377708) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553297944732) (lf 927851480038883400) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672658288700) (lf 8560117987306438590472) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3293461) (lf 909834886801080340) (lf 9463472261)) (node (lf 15302230148) (lf 837755296490520604) (lf 15302230148) (lf 15302230148)) (node (lf 47834057990151) (lf 900815588623450158) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 1004384089891045384) (lf 7315742763) (lf 7315742763))) (node (node (lf 42334217805837) (lf 3162439) (lf 1098986073164251186) (lf 42334217805837)) (node (lf 25841409253391) (lf 9298059818845317169180) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714439) (lf 1080962874132299828) (lf 16040714439) (lf 16040714439)) (node (lf 1974511) (lf 1004411579695415334) (lf 1974511) (lf 1974511))) (node (node (lf 14161207443) (lf 3178869) (lf 14161207443) (lf 14161207443)) (node (lf 16443154611) (lf 102261024309288) (lf 16443154611) (lf 16443154611)) (node (lf 12691900407449786155080) (lf 1080966172667183162) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 79171279978512) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109979) (lf 9150422824656682041388) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 113255335444556) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 9003056017858387312648) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 882803394639970342) (lf 11208302727)) (node (lf 1035927981531652230) (lf 9150359765465805717532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 963865984212058158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930661) (lf 1004384090159480844) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 774704907278172292) (lf 3539279) (lf 8707854095871248138296) (lf 774704907278172292)) (node (lf 16174817455) (lf 1116978477548601372) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020456222141603906) (lf 9150422830154240180278) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 107764085415986) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771907383428) (lf 3383707) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 1117002666804314152) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 927847081589702720) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283577) (lf 1099005867393450088) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8117288054694580748428) (lf 6715425569931664982032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977645) (lf 94563637755948) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241477) (lf 136347495694412) (lf 15638241477) (lf 15638241477)) (node (lf 2023663) (lf 9002776796880513089548) (lf 2023663) (lf 2023663)))) (node (node (node (lf 40134926016521) (lf 3359023) (lf 882803394908405802) (lf 40134926016521)) (node (lf 102816082665643) (lf 8855247889082935050268) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044945627757707400) (lf 837768492375031860) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135039063399415980) (lf 1044912086343999500) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 13892968591) (lf 3293533) (lf 1044943978355294278) (lf 13892968591)) (node (lf 92487031319406406334308386) (lf 94563100622888) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135158293) (lf 963870381587464246) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 1098983324787834936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905047) (lf 98961684193332) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 117654187327528) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 1135012667535818816) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 8117233999950018412552) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826977) (lf 9297996761853464100880) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 981879283209945132) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 9150666037728258162766) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 909834886264209420) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 882803393432010772) (lf 1138821)) (node (lf 10805813393) (lf 1116971880478834704) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 9297978763947629002798) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 9150666042126304673878) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 3522875) (lf 882806693980209202) (lf 11476885643)) (node (lf 1351139265865949196) (lf 7600923335263932383260) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 59928551710733) (lf 98961684267060) (lf 59928551710733) (lf 59928551710733)) (node (lf 70926084186217) (lf 1044916484390510612) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1319057) (lf 3244397) (lf 9003074085033454960744) (lf 1319057)) (node (lf 33538661834773) (lf 1116991671687872552) (lf 33538661834773) (lf 33538661834773)) (node (lf 794711) (lf 8855301948771138011194) (lf 794711) (lf 794711)) (node (lf 1135043461982748852) (lf 127556503011423) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12550643867) (lf 702640711807500304) (lf 12550643867) (lf 12550643867)) (node (lf 136351858475188) (lf 9297969755648862617644) (lf 136351858475188) (lf 136351858475188)) (node (lf 794719) (lf 981894675970031688) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 1062924286098374664) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 1062957274131955732) (lf 10000375941)) (node (lf 30239724216359) (lf 85767544438812) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 95663954690094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 122604673794056) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017453136196747268) (lf 3293511) (lf 909828284765143096) (lf 81000834017453136196747268)) (node (lf 11142328850567594819598) (lf 85768350040092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893181585) (lf 9150548929844295155764) (lf 13893181585) (lf 13893181585)) (node (lf 17248952557) (lf 1062954526560845862) (lf 17248952557) (lf 17248952557))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 927847081589604392) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357961242) (lf 9298140900131284402234) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9150697582724241866934) (lf 1062972121162809418) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280084) (lf 774698305845559312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126004372998013082) (lf 7600923344060025405484) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 117653516222540) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 882786900220477452) (lf 974959) (lf 974959)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 990883183661121574) (lf 11208417415)) (node (lf 57728185999369) (lf 6862972507520915324956) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899528713) (lf 1116988373153349678) (lf 4899528713) (lf 4899528713)) (node (lf 68726792233005) (lf 1004400582834143244) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140973575) (lf 3277139) (lf 108864805060668) (lf 1140973575)) (node (lf 16174653585) (lf 981870487116922908) (lf 16174653585) (lf 16174653585)) (node (lf 120410953375891) (lf 864791189650931766) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 1004423675128807474) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966516703364) (lf 105557411561507) (lf 98966516703364) (lf 98966516703364)) (node (lf 135801968320663) (lf 131948912148520) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1080969471202000960) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 6272523563778688778248) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990879889489035404) (lf 7600869285471334072336) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723839311917) (lf 1135001672419475500) (lf 68723839311917) (lf 68723839311917)) (node (lf 1941733) (lf 1135043453861691468) (lf 1941733) (lf 1941733)) (node (lf 1958079) (lf 8707664920497642422284) (lf 1958079) (lf 1958079)))) (node (node (node (lf 900799099506311300) (lf 3506479) (lf 8707691958588081111082) (lf 900799099506311300)) (node (lf 129205167038635) (lf 7084369465202851627036) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385855918146) (lf 7379562419573154644020) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211051) (lf 1099000914021089292) (lf 7584211051) (lf 7584211051))) (node (node (lf 10035172900632860393480) (lf 3440993) (lf 1044946177378549834) (lf 10035172900632860393480)) (node (lf 100617462112403) (lf 1116987273641295912) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045589) (lf 1116992771199762486) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582258228) (lf 14966882364) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 2214764553) (lf 5637767235) (lf 2214764553) (lf 2214764553)) (node (lf 35737953542185) (lf 131948912312360) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057693) (lf 9150566950839874437184) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 8117315064743311228936) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 9150449830861283524624) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 1135001672419639340) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1117010363385823316) (lf 16577781959) (lf 16577781959)) (node (lf 17249018049) (lf 1098986070614114316) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 882806691966943252) (lf 1204359)) (node (lf 319523) (lf 981863890047156240) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063176) (lf 1135026961187078234) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3350935) (lf 1062947375842558002) (lf 1155085)) (node (lf 11611234445) (lf 8855301932278463594524) (lf 11611234445) (lf 11611234445)) (node (lf 1495254456089550860) (lf 1135006070465986612) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 1657395039200723052) (lf 1099000914557960212) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (node (lf 64325524332597) (lf 100060658843688) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120967253) (lf 900822185693216826) (lf 8120967253) (lf 8120967253)) (node (lf 7986896951) (lf 129757338959980) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627467) (lf 9297861653864642740240) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 9150404810258172526636) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 1135017065582329928) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 990899679288590344) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 9002956945263654748180) (lf 13221666949)) (node (lf 100617059360903) (lf 6862963500321660567580) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 8855364992568851546158) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 1004411577682149384) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720901) (lf 3244363) (lf 1098979471933276216) (lf 86321394720901)) (node (lf 11745419407) (lf 927827290783072284) (lf 11745419407) (lf 11745419407)) (node (lf 13826064528) (lf 1116991671688233012) (lf 13826064528) (lf 13826064528)) (node (lf 1974505) (lf 107764958707754) (lf 1974505) (lf 1974505))) (node (node (lf 3557007381) (lf 3187075) (lf 3557007381) (lf 3557007381)) (node (lf 31339772796967) (lf 105559559241768) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 9150666026733141884986) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077753) (lf 1044957723190165586) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 6641611572038928285712) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026781) (lf 9150449846254446313516) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 136347495596108) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 747674507984289804) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122313) (lf 3162411) (lf 990899681301856294) (lf 1122313)) (node (lf 1333122668064743432) (lf 8855220867485170778140) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 110514274869385) (lf 819754093328646196) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091627) (lf 107764958461964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956875) (lf 3277145) (lf 127556503011388) (lf 9731956875)) (node (lf 131953073684624) (lf 1134992876326617116) (lf 131953073684624) (lf 131953073684624)) (node (lf 1089988771729391762) (lf 9298023804341949300790) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315699) (lf 122608701341752) (lf 16846315699) (lf 16846315699))) (node (node (lf 450583) (lf 6442999848) (lf 450583) (lf 450583)) (node (lf 9076653869361651826838) (lf 113256140750888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 927847082797678656) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410180968632) (lf 8117197971152999383048) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 221199) (lf 9150395787665754980368) (lf 221199) (lf 221199)) (node (lf 68723570810909) (lf 963864884029325356) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 1117005965339295822) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 8560117989505461846028) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 109960827576452) (lf 3277107) (lf 1098971775351881770) (lf 109960827576452)) (node (lf 837765199746654346) (lf 9297978754052024352796) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99740291233317385788735498) (lf 7896071253637961613364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 1004400583371014164) (lf 7449927727) (lf 7449927727))) (node (node (lf 1224996691971784712) (lf 3539297) (lf 1044950575425060946) (lf 1224996691971784712)) (node (lf 102816619585683) (lf 864786790262095912) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 981884780768084022) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 108864806051910) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 270345) (lf 6443139107) (lf 270345) (lf 270345)) (node (lf 66524279119913) (lf 1135039055815114792) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 1135012667535917120) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 765686707470549000) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627507527822) (lf 900799096754339856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 70922862567481) (lf 7084360467899201519662) (lf 70922862567481) (lf 70922862567481)) (node (lf 1908841) (lf 1117012562409111636) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 8707854071681992327180) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1089541) (lf 3490065) (lf 9002839851673342902292) (lf 1089541)) (node (lf 15369412781) (lf 9298275985030361579536) (lf 15369412781) (lf 15369412781)) (node (lf 1026930679425286276) (lf 7896071250339426730030) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117024664621465800) (lf 1135043453861691488) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 42332338626565) (lf 3473729) (lf 945863685833375794) (lf 42332338626565)) (node (lf 1941677) (lf 900805693018800156) (lf 1941677) (lf 1941677)) (node (lf 12322920488879339913230) (lf 9150512901047276126260) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 105014501015590) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 3457393) (lf 10403094675) (lf 10403094675)) (node (lf 12416622771) (lf 1135007169977434152) (lf 12416622771) (lf 12416622771)) (node (lf 8120967241) (lf 1116994970222952506) (lf 8120967241) (lf 8120967241)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 837748699420753936) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 7600896322462261133356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 981894676372734024) (lf 942181) (lf 942181)) (node (lf 1153060609606910172) (lf 8560199052099731406856) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 9003074038853966594068) (lf 4764803079)) (node (lf 100067236438150) (lf 7600833263271384809500) (lf 100067236438150) (lf 100067236438150)) (node (lf 127008023044231) (lf 95663954755630) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 1044909887320743944) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 3391821) (lf 990899682509815864) (lf 6346382602072256233604)) (node (lf 12953444525) (lf 963856087936303132) (lf 12953444525) (lf 12953444525)) (node (lf 16107765904) (lf 9298276004821570879540) (lf 16107765904) (lf 16107765904)) (node (lf 7852679251) (lf 1004423674591936554) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730988573316399126) (lf 927851479636181032) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410684874907) (lf 7896107289032050409536) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 1062972122370768988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506840682645) (lf 783705506442493968) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860085) (lf 7896107278036934131756) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 1117010363385823308) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 9002758782482003574796) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2751537159) (lf 3309867) (lf 8707908129171172032550) (lf 2751537159)) (node (lf 90067113590792198824411146) (lf 810733699934355484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638012101) (lf 9150404814656219037748) (lf 15638012101) (lf 15638012101)) (node (lf 139104127590573) (lf 1004411577950584844) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 3490139) (lf 1062970465587003452) (lf 11745222795)) (node (lf 1466419) (lf 783720896249823272) (lf 1466419) (lf 1466419)) (node (lf 7852433491) (lf 100061195894838) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867123) (lf 1004423675531460664) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 837765192699297838) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 6443139112) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605901) (lf 981890277923520576) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615675) (lf 6567707497755597504520) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319067) (lf 9150404794865009737744) (lf 1319067) (lf 1319067)) (node (lf 95509714816837451367415836) (lf 1116987273641623596) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986798631) (lf 981897974907617358) (lf 7986798631) (lf 7986798631)) (node (lf 8658034753) (lf 1044912086343712780) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2885902347) (lf 3359031) (lf 1044942877098836010) (lf 2885902347)) (node (lf 1053944579064422538) (lf 7600896313666168111132) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314768011) (lf 9150449850652492824628) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 107762072412180) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187983) (lf 3260771) (lf 1062970471492714588) (lf 1187983)) (node (lf 1089973376620331187) (lf 1135002771930857512) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 999917328870719638) (lf 9150666024534118629430) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028021) (lf 111063828521034) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269787) (lf 117660831187030) (lf 1269787) (lf 1269787)) (node (lf 8120705081) (lf 783720899605282860) (lf 8120705081) (lf 8120705081)) (node (lf 105181121531399715726917660) (lf 109956800544840) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727329235005) (lf 8707664918298619166728) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346525) (lf 963849490866470928) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705601568) (lf 810743596881182766) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642313) (lf 138546787385428) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293443) (lf 6567788569145960087572) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 9002776801278559600660) (lf 286739)) (node (lf 4362346513) (lf 963849490866536464) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119008) (lf 7084369475098456277038) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807456308923179341512744) (lf 1080981565830070358) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 3359035) (lf 9003056036550084984874) (lf 13624254603)) (node (lf 59927477723149) (lf 9297996768450533867548) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634058124478159274122) (lf 9150485879449511854132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1004418175557320724) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187981) (lf 3309929) (lf 9003074068540780544074) (lf 1187981)) (node (lf 33538930286643) (lf 98961147199528) (lf 33538930286643) (lf 33538930286643)) (node (lf 712789) (lf 7600923351756606799930) (lf 712789) (lf 712789)) (node (lf 1135043461982863540) (lf 120959433171036) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6107389979) (lf 6862891436130552741904) (lf 6107389979) (lf 6107389979)) (node (lf 136902151184565) (lf 810742496564248620) (lf 136902151184565) (lf 136902151184565)) (node (lf 138553297944732) (lf 7896134315027861192776) (lf 138553297944732) (lf 138553297944732)) (node (lf 114852675792889672121417788) (lf 8707691939896383438856) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 945863683820109844) (lf 10000343173)) (node (lf 15302295684) (lf 864776894657396764) (lf 15302295684) (lf 15302295684)) (node (lf 98531217821735768226848834) (lf 900815589428756526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7181262891) (lf 1004393985495842824) (lf 7181262891) (lf 7181262891))) (node (node (lf 80999653353768227677749252) (lf 3211591) (lf 8707854092572713254962) (lf 80999653353768227677749252)) (node (lf 61026049810471) (lf 85767544733724) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893165199) (lf 1116991671688134708) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 1004413778718703654) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 3195253) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573461) (lf 1135009369000722472) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 1135009369000935482) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 1004423676739420234) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 1116971880478474256) (lf 51131384569877) (lf 51131384569877)) (node (lf 855786745484361882) (lf 9297996777246626889772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 113256140750924) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 9003074032256896827400) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 828753594928267302) (lf 13355786375)) (node (lf 31338833174537) (lf 9297933718055750565916) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466157489704943750) (lf 8855401021365870575662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930637) (lf 860278797688422412) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 774704907479523460) (lf 3162451) (lf 9003002001051137835064) (lf 774704907479523460)) (node (lf 16174669969) (lf 1134992876326518812) (lf 16174669969) (lf 16174669969)) (node (lf 102157552558725185994768402) (lf 9297996782744185028662) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 107764958773298) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966516703378) (lf 3506559) (lf 98966516703378) (lf 98966516703378)) (node (lf 135802102669479) (lf 5637767208) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 105558754033728) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 1099008066416705644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990879889489084564) (lf 7084360451406527102992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738221977629) (lf 963864884029259820) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908965) (lf 138546787385420) (lf 1908965) (lf 1908965)) (node (lf 2023647) (lf 801717703512834060) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4899282953) (lf 3408175) (lf 8707664936990316838954) (lf 4899282953)) (node (lf 96218878664843) (lf 9150395794262824747036) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663051) (lf 837768493180338228) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 1044957718492545036) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 1062958376864809030) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 94563637493800) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852499029) (lf 981884780365381686) (lf 7852499029) (lf 7852499029)) (node (lf 68727329169461) (lf 1099000916973879352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 105558753935395) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655849) (lf 1135024762163740712) (lf 3825655849) (lf 3825655849)) (node (lf 53332555767837) (lf 963875879816708160) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 8707529810309797806088) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 7379562399781945344016) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 9298140892434703007788) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 981902372551442516) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 990899679557025804) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 8560090972305744085012) (lf 1204357)) (node (lf 12953329821) (lf 1134986279256752144) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 7084387489496965791790) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 9298276023513268551766) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3178813) (lf 9002839868166017318962) (lf 13624369291)) (node (lf 1417387) (lf 864776895999770652) (lf 1417387) (lf 1417387)) (node (lf 59929625468941) (lf 98962489573428) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242088) (lf 1044957719029415956) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1204243) (lf 3260781) (lf 1204243) (lf 1204243)) (node (lf 64325524299827) (lf 837769590141796392) (lf 64325524299827) (lf 64325524299827)) (node (lf 712777) (lf 9150449853951027707962) (lf 712777) (lf 712777)) (node (lf 2023543) (lf 127558315704424) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 702640712344371216) (lf 14698127515) (lf 14698127515)) (node (lf 136352328261814) (lf 7084369473998944649260) (lf 136352328261814) (lf 136352328261814)) (node (lf 778331) (lf 109957605916744) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 891820487486259208) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1155205) (lf 3375389) (lf 1098986071150985236) (lf 1155205)) (node (lf 56628540203047) (lf 85768349745180) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 1116988373153185838) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 107764958429192) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 3342663) (lf 990893079265771576) (lf 86321394720907)) (node (lf 11745452199) (lf 1080949679992700956) (lf 11745452199) (lf 11745452199)) (node (lf 16174932113) (lf 9150566944242804670516) (lf 16174932113) (lf 16174932113)) (node (lf 1974509) (lf 1062972118746890278) (lf 1974509) (lf 1974509))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 16443154581) (lf 105558753935400) (lf 16443154581) (lf 16443154581)) (node (lf 104576584825608357357895706) (lf 1080966172667281466) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 1099000918181838922) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 774698306382430224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 864785692092792876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 119852807913548) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 9002677717688710758412) (lf 909407) (lf 909407)))) (node (node (node (lf 13355901063) (lf 3375401) (lf 1062940778772791334) (lf 13355901063)) (node (lf 1333096278779019272) (lf 7084333436405832597532) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 57729259986953) (lf 1135002771931267118) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630630956) (lf 828739303625916428) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3154255887) (lf 3342675) (lf 111063828348988) (lf 3154255887)) (node (lf 16174817425) (lf 9298140883638609985564) (lf 16174817425) (lf 16174817425)) (node (lf 133605092909203) (lf 864791190456238134) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 122607895019576) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 105557613084712) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 136347495530536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 1116998268757835840) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284664) (lf 6789032397843495747592) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270363) (lf 810727103401459728) (lf 270363) (lf 270363)) (node (lf 68723839311901) (lf 927836086876094508) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 963883575726997582) (lf 16443547845) (lf 16443547845)) (node (lf 9445859000902036996286) (lf 828739301277106188) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 900799099506311300) (lf 3522863) (lf 107763548520490) (lf 900799099506311300)) (node (lf 129204227498123) (lf 819740899725983772) (lf 129204227498123) (lf 129204227498123)) (node (lf 99739700883462732043010058) (lf 864790089602433076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 860278798225293332) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035172900632860393480) (lf 3473761) (lf 1062960575888064586) (lf 10035172900632860393480)) (node (lf 133602945179827) (lf 1135001672419213352) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 1135007169977679926) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 122610311200828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3825377289) (lf 6443073571) (lf 3825377289) (lf 3825377289)) (node (lf 4362543157) (lf 136347495694376) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556749) (lf 9298140903429819285568) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 8707610875103090622472) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 9298023783451228373008) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 9150666019036560490540) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1135024762163740756) (lf 16577781927) (lf 16577781927)) (node (lf 17248952513) (lf 9002902897670079692812) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 8117396136133673811988) (lf 1597575)) (node (lf 352291) (lf 1080943082923098128) (lf 352291) (lf 352291)) (node (lf 125357748953282) (lf 864786791067549742) (lf 125357748953282) (lf 125357748953282)) (node (lf 1117024664621465828) (lf 9298276025712291807322) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 15944059559947) (lf 3375425) (lf 1098976173398392882) (lf 15944059559947)) (node (lf 15906218155) (lf 9150449837458353291292) (lf 15906218155) (lf 15906218155)) (node (lf 1695823) (lf 927840484922605620) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 860280998456541222) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422773267) (lf 3375473) (lf 3422773267) (lf 3422773267)) (node (lf 64325255864341) (lf 100061195714600) (lf 64325255864341) (lf 64325255864341)) (node (lf 794709) (lf 9298059835337991585850) (lf 794709) (lf 794709)) (node (lf 7986798647) (lf 134153573490804) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 774698303698042896) (lf 14698111115) (lf 14698111115)) (node (lf 67624059232307) (lf 7084387488397454164012) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 8043744296414825070664) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 1044942874817134600) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1613957) (lf 3522845) (lf 8707854076080038838292) (lf 1613957)) (node (lf 127005875364007) (lf 7084324429206577840156) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 9150512897748741242926) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 1004413776705437704) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743109) (lf 3260747) (lf 891820490707484728) (lf 95117487743109)) (node (lf 16040452263) (lf 927827291588378652) (lf 16040452263) (lf 16040452263)) (node (lf 131955221397648) (lf 1135006070466150452) (lf 131955221397648) (lf 131955221397648)) (node (lf 2105585) (lf 107763548807210) (lf 2105585) (lf 2105585))) (node (node (lf 5704491029) (lf 3219847) (lf 5704491029) (lf 5704491029)) (node (lf 65424633258023) (lf 1080969471201902632) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 9298276008120105762874) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121131065) (lf 1099000918718709842) (lf 8121131065) (lf 8121131065))) (node (node (lf 121506572230805) (lf 6715398548333900709904) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 9298023798844391161900) (lf 68723839311931) (lf 68723839311931)) (node (lf 1089999768121016514) (lf 138546787287116) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105583) (lf 882796795825274892) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1140924423) (lf 3195179) (lf 1062957275339915302) (lf 1140924423)) (node (lf 1400875) (lf 6862999529118679597084) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 819754093865517108) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639725) (lf 107761535541260) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956871) (lf 3293529) (lf 129755526299708) (lf 9731956871)) (node (lf 1080969475363537040) (lf 9150666010240467468316) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1089990970752647314) (lf 900819986669961270) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16309182643) (lf 909828286174543928) (lf 16309182643) (lf 16309182643))) (node (node (lf 712727) (lf 94563100622883) (lf 712727) (lf 712727)) (node (lf 9076653868811560468630) (lf 1135020364117164072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 9150512907644345892928) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056315) (lf 8559919828922833928200) (lf 2056315) (lf 2056315))) (node (node (lf 188431) (lf 9297969740255699828752) (lf 188431) (lf 188431)) (node (lf 68723570745373) (lf 981879282807242796) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986815079) (lf 1135020364117213262) (lf 7986815079) (lf 7986815079)) (node (lf 8658067521) (lf 8707691942095406694412) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1138699) (lf 3309875) (lf 891820489767960618) (lf 1138699)) (node (lf 1053944579064430763) (lf 7084387479601361141788) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129207314800843) (lf 8043645206227906461748) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 1004403881905946644) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971768328) (lf 3162467) (lf 1062964973934575698) (lf 1224996691971768328)) (node (lf 133602945163411) (lf 927837185984806952) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116164759) (lf 1080963973644025910) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641320629) (lf 108864805265478) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 466977) (lf 6443139139) (lf 466977) (lf 466977)) (node (lf 8120639541) (lf 1135043453861691432) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715726983244) (lf 9150666030031676768320) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70926889558077) (lf 882798994580127752) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1318945) (lf 9150485859658302554128) (lf 1318945) (lf 1318945)) (node (lf 11806208975238779568160) (lf 810743595539005486) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 1135026961187029076) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195139) (lf 8707908114877520871436) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 872488965) (lf 3522833) (lf 107762072125460) (lf 872488965)) (node (lf 15369412741) (lf 783712100156768284) (lf 15369412741) (lf 15369412741)) (node (lf 125357547602052) (lf 864786792409727022) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621449416) (lf 9298276037806919712880) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 24740957921293) (lf 3506497) (lf 990899682107162674) (lf 24740957921293)) (node (lf 15906218125) (lf 7896107269240841109532) (lf 15906218125) (lf 15906218125)) (node (lf 13893198023) (lf 963869282075836468) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 107764958674982) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 864793387331960872) (lf 101716973740181) (lf 101716973740181)) (node (lf 794697) (lf 1135009369000869946) (lf 794697) (lf 794697)) (node (lf 16712130775) (lf 1004413780866187334) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 864770297587630096) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124557991190806554) (lf 837764094328520748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942183) (lf 1080973869248675912) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 8560280116893024223240) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 765703200144965670) (lf 4765048839)) (node (lf 126456052433063) (lf 774704903452196892) (lf 126456052433063) (lf 126456052433063)) (node (lf 8486466157489772093634) (lf 1080959575597416494) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 1044957718224109576) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 702640716170477700) (lf 3359055) (lf 1044942878038360120) (lf 702640716170477700)) (node (lf 11745468561) (lf 981870486714220572) (lf 11745468561) (lf 11745468561)) (node (lf 1728595) (lf 7084387493895012302902) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1044928579018416170) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626131) (lf 3506557) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 109956800512040) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 900825485033406528) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554745) (lf 1099000919389798492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506840682637) (lf 8855220860888101011472) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 900814489917128748) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 119853210615884) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 6789167508031340363788) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4899020807) (lf 3326251) (lf 9003056034351061729318) (lf 4899020807)) (node (lf 90068884532267570048622626) (lf 810733700471226396) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13490495625) (lf 9297978767246163886132) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399416036) (lf 1004413776973873164) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706443) (lf 3178845) (lf 1062977062656868412) (lf 13892706443)) (node (lf 32439284441139) (lf 819749693805658152) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704933397) (lf 100062001201206) (lf 5704933397) (lf 5704933397)) (node (lf 68727329415253) (lf 1044940129259290680) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642899) (lf 837768491234181172) (lf 14429642899) (lf 14429642899)) (node (lf 3825655861) (lf 131948912214056) (lf 3825655861) (lf 3825655861)) (node (lf 51133398229021) (lf 105559559405632) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 6789068426640514777096) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 9297978747454954586128) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 1135001672419541036) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 1080977167783559246) (lf 6912794663) (lf 6912794663)) (node (lf 8657969249) (lf 1062926485121630220) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 5033517067) (lf 3424567) (lf 1062957275608350762) (lf 5033517067)) (node (lf 1417261) (lf 837755298235498524) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212802) (lf 9298023803242437673012) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 122608701046804) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 3309923) (lf 1098999268511744092) (lf 9731940489)) (node (lf 1089971177462849682) (lf 819754091852234792) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1108007568553951382) (lf 9298239977124063477814) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205941) (lf 122609104093258) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3959660571) (lf 119853210615843) (lf 3959660571) (lf 3959660571)) (node (lf 8120639529) (lf 6715425585324827770924) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 963880277192048712) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 9002812823478508863496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6509830173) (lf 79171280273424) (lf 6509830173) (lf 6509830173)) (node (lf 11806492703664705568800) (lf 8855247898978539700270) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 1117024657037197396) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 747678906030800916) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p34808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18450649f780c227da92ad25315a6158c55852538ace15c46e2523da47a2ed41da8ba4a4a300bc15082248b632dbc0308a18802f16c400b824287570fac1d5524f80520114035524d8c4a01e42d182611202217e44a885e99a7334c1bc83631635334e59c836719a5107e01b841ea497048426b5249804e0514923c01500d509c6181801b04e206541d65245808a090a921c5950b2e1342920c5ef0bd61f3a91fc26507510b9e10c82e6a47b0efc1e58d0ea477105409084d4a4731d9c1d54d1d9a9e2ac41da8d1ca46f189410b82832331468e3f391a2880f1fa42035235882a1352919c5cd044a195c2db5231804e01c2917c5e7047d45a606783e50ce61f7c8e0869710cb45a443245dd819e0ab219bc5dd0d820cdc2d18233100624021d6c3eb075948b61f58767075948ae0c681c8a45318e4048827a84bb085c03c825ca44f1a1434085b6a44b085c03c8262a4471194252844693e327c454d809f1771488650c809f15a5487e2918d98a43b1444286850f1b413f9e0bc81711f553f967f38fe51fd5400e1428079091a452a7f2c4891fc93dce7b98171200544ae895921d18a60df462e521d86c60dac63e41438066050a90dc7bd0f661d4a90cc7d30f09452e20586272296484a90bc48b21f948561f586c90d9a0ea2909c21700fe098a908c5d3006e089a907c5d10e0920964738824a41b1acc35187cea41700bc110520986fe1bba903c02f0451481601b82248ee716b42d78772900f17c440348598f861efc3de823706ae07bc15d481b8fd21e720acc2090fbe163433983e7019e0e4c47488ef128a247c41c88651286206c48e9203055a03cc07a86950d2e095c2ed803b00f2007c31285bb04c6217442c88e7125e1ff447d88470012168c11981590e2a076c3d8817d0eae0eb2901c67307ce033c15552018ce6192434a51ff8fae0fea8fec58d0fbe166a3d0c0b901661e84024801aa3f70cbc8f3425f842e1afc1ca82e510e6097a8fcc29b1fb547de2df877b0ca547d64388820a3e7473c3f287cea3e310442cc8597088d47be3a087490f9d47b603f8260a2bf1afc27581110de2457c1744871926a21c28f5d1eb0c92192c6e351eb9792191c5f651e98652479e0198226a3cb16dc37a865e86730f9419c51ad87c246b28f1c051056e09028f0c33f100d0bde00d913105ee0d4a8efc5c723bb0a548d951db810e12028ecc18f031612028ebc5970cd2006c0c481f4a3630f843ef91b12382225c8eac94510c906ae2c6859b0356474e47591d1927a20c28d5c7132355473e3b187610b6d031e31886888187030c00680c6a39b0fa420351cb8b861d1c30b51c983aa03ca8e3c7650afe1e728e2c1810a5d470e3398696a38319cc11682aca37f021c24251bd8afe1e7a8ddc5c10c5a198a8dcc58d041646b42cd889f11e323cc47851b78b8e46d614d91b3805e08928d8c3e506c246b28d7c7ed0ec21bd43cc51ad84160ffa8d5c3e5045a19cc15681d7067546a6016811d0035469e3af8187073546961f5876f234719e43e751a18b2a0fac3b887ce839b1b5c09582fe8397072c0ee81cca333168c8cc8652a33f0de41b38ccaa33b177c01f842ca337041c06047558ece1f3a3a8c7550f6a1d428ccc909126a23da8cbc6230ca1463e012918ea32b00a48c9c10b00d54646080806aa31f0404060490d925e24328c6c77b0de1462e395816506a54626009800d00dd461e272811302794616395816509fd22c645889351019460e39e87430f9d106e018841aa3031d942a3414d8b8e088a0a3c14d001e051a03ac085017901ce03a800b00e545de2099176a2ff179c8bec34522f701341215179823a050a8bbc6390122120a8bad0210656404a8a4c29b229145ce3b783a8a2e302141578278823b047408d81f4a2bf21c449a8924908718248af8842a2df173411251138b321a1c25447a1836a06ec05981f50236444a3cfc79f0f661e82889c0bf003606d40dd9112a24f0c9c893484d92061822401c803109945b642588ad91ce22b28b5c7b10d2e250c8b4c945122d459e49a88b0914b174411347f58fea22928b2c11f0291458e20785d3083d4586452915f926a240a42ac93510a945762e5841ea2b7229c45948cd8c4a188c83c47fb8ff62332482c5d908551fe63fc8904a2b304840a251578032051243ac7fb10e9229e3fc88a68833103c20c5155865208828a9c5c704494546207841ca29f115c30c514d881e107a8a5c4710fff1ffc42e5149853a3faa8a3c7d30d2d211649b8844a28717148a151458b8e174c2e69100a287103c22e841aa283103c2e7841e91731ad430c47ff8ffe22e289fc935108521ce439913d925e216289dc5db0c1144e6102858d00c2166c89bc0f7226b23bc899c91f103519a60af81630035199633485a70cc944c60b0815d003544be06780f4900f014412143fd87c20ff2402c6730fbe163c06782090b3623a44778807100a236440d891d0a5e03cc2468694a25b0c7c386c11f05fd03b604f80ec8e0f1c342d48706a2570ddc1b7835f19a544a61dc8d08a24f047c892c6cd05fd448e0ef81e70391448685e848b217136f66e2850d1b79447e0c5818f0909447685c848d2181446e3dd87b9036e06f40fa511983c207a40e451178f761ecc0c683aaa22b1eec3dc8049222701340fa51118062107a887c20b07f5) (ReplayFast.packedGroup 6 0x207444f4ca78ac6329a96cc7e307f94b5e0148226a3a74a2c8e981aea5ab23c4436529f8fc64a7a969c0d109354b462e1861aa59f247434b52cd82fe06ba965c08701894b260d791d30b354b1e3b28548a58b228449152c3814a192c14652c180524a5a416c82d113d4afe2898ca6a57b07541ce52bba52201ba95cc6710d2d4ade2cd92b591e22482959c8bf10294ac60858072a55f0b3415f8cb918024ab630091c2a55719dc156485390a6248a954c0f5247e1a5a419d13310654a9e3ad852ca54b1e1c48a88eaa5474a2c89a80f4a543034464e529f87fa4a7644f88f10b354a6e42f8840a53300cc94bc5c7044d4a560c78caea527018404f80f6a26f082405191370b354a46020804303e94a3e3fe883ea507170430b51c9a39206ba933c505194d498e89b928aa4bf076c47f524d81e61a5491fc81f1245485e01280bd2403004c03551ff88621402479c75b11e547b606880f4a3cb00a411051c5923a1a52446c88d11e946e612b839ca35704ac36b8300a347002c00a814aa2bf1e142df878682b30fac0ac47a1805a1e828a5c21724990bde1f682f6a25f17248f248058aa2201219bc215066d443e10c915e835707fc0d5425f861e097a669c3692355252693b925e928f1f4c900494587c246e2076c1fb01d9250e1f59282927b0fbc933493b891a485a49bc763234524d603f914a8bbb0f9c2ee492f87de48fa494d26319a5247e1f091fe920b189c8f648f38b1e4712473c40912090b8e10c82e287ff0f841ff42ab87ce0aaa131c21704c5098610b826088eb102c23a48dd840e44ba2cdc58d0b35109e2048426885b1024216433b87ca0cea119c215046508c610a8230855b0f9c1564471881611c219ec3e506790aa61f382a885d3086417442e584320b92451c3e1221d0fee1f083fa87f30f841fc43f787c20fda264c40d099110a6204842888571024215442f881210ba262c40d0989131e20684c68a5f163c297449b8b26126a295c58f0a5520ee451883a9143228c450488d91462232442c8a3110921ee451887a90df228c43748539146214a40fc8a3103d076e47981da906b23cc41a48c391e6230a44ac8f311b92076479881c905b23cc4164009912a0022449c8951125204e44a8812901722544054879912a21e23fec8e70ff9239647388e491af239c46b481191ce204248ec91f123921ae48f886a922b24f449d48db927a236a45ec93d1179222649e888890c324f443048fd928a23f2400c945100123664a288d8917f251445f4887928a221a43ec94510f9240648a892891c7245447148d5922a2352448c9151121238649788e0916b24bc45a480f925e203a469c93711a523de49a88f68fe724d43f948c7926a231a3d8c9490f6123fe4a387b091fb250c3d845a391fa168a47dc8fb0b4523e647c85a291ef23dc2d148419202168a41fc8ff0b45076e41f81da907b20f40ed483b9082076a41cc83b03b5200641c81da8013200400447fd8ffa00223fbc7f700111fce3f98008906307fc2c6859b11d624f4418817f035a24ec3ae878511d22514443831107354a3601a914c873f0f8c1cf439b87c60e6a1cec3e3073914b62c7852c8933164c24c449d8b261272237c40b08dd11ce205847288db102c23644cb881a132a8aec40f22b949a61f59268883b103c20e51818b2a4602203c3e9080d44462079110883f103c20f523987d648e2925c415249547862f891e0a51708248fe51ad8fc646b2909c6272425476620991d8a3b7104c8ed51bf882646fa8d3c3e3234d4676204919c8837103c20d517387d645ca8aac03322a90aee1f782ba8953166425445438b2a150a20bc40f082d121e20984868903104c240447f882611fa1a8c3ed06a10d561f6835486af0fb41ab44d1882a13421d7c3eb075d0ea61f583a8874f0fac1d344d9882a1362269c41509a5111620884448a07165c28145018b2e140227fc59709fd0d3e1f6834e86a70fb41a944478822111a221c411088510fe208843e8883104422044838826120a242c4130909135e20a84d689f7165c27d44fd8b2e13f22a5c5950a95151e2ca85468a8b16542a245498b2a152288fc413223d038620880e0a4a317349285243882a490a8fdc5d123f546162cb9184a3170fb48c551438062450a944c035228124c64768829926220a2943c8070486179c23251e38be2478a939d27320b14a162e186170b5e1c12428c93110a121fe498887ea50709941d35281831a070a93fc23d047e002c2d28226a0a7414c82c4089811209e293ec0a3227149ee412892aa4f3195432c85b68b570114028846481c301442f8844681bb038406e801a802300442d58224a4ef13742759026999333241bc8363162549d63b2857f0f35332666483671651135620a84d4a4e713ac8005053a0a613948005245805249142d28224a4e3179c8a9800b048549be0bf81aca4db139487950f589ca43d2935c5c10c3520de4518836a4d31d9c1d4526784e60ea220ec02b083919e633d86790b6d498e1bf837d06d62c427b2c0b903953d569318f55034e06a47a44f559eca068c7aa52658bce185a931cf611ea206947c552618b9a0a7411252058ba6481292fd02f09be43e226ac6d709a948f691e8a97150a0ecc522525d831602cc0e1525b8fce196c3cc52598b2e1c9c21a850089ab04ac26a525796c2)) (q (ReplayFast.packedGroup 6 0x46a29d3cf8702e2406a8f5d3a723d62fa29d4c36b02aa1c4c19d53a7a3d6386c3268dc2a1934e9c864873722194e9e39987392195487e288851b1bd1487690e921f1c11366e28f8d9aa57317fc95c53a582ca140a9d1c75b2549366e28685211b354e860c481c2a1d73f9449d90eaa73f14846de4125825204940fa539d8c96191c5f9407188be00ac0384931926205ea9cdc51f0a2e364a97bc45f25ed4e66231861ca72f15a42b58563158d4e5610183c90fae0dbc1fd53938fae1d6c2ae9322a7230fac0c681f4a71f06341d6536d82b64db29c6c32326794e261ce938907f94e2e1ce938991122262998c62f04f14b6610592d8a38b063491c4a678aea191c3e981ff26624714952461f83f61f4c0508a668c3b18742d2861ea39307ec40e883523914d460fd87df0ace4d429c3d331270b44d40794c01831a30029c1c2650759220e0ad871903b6220c19c5381907220a40bd4233807608ca9bfc1ff26614df63ad878682b34cbc0ac5367a6ce06b29bdc2df234d4de616f839aa6e7056c9b9487b90f625029bbc11f05f54dd60b28500a6e716441f1871905be221619c88850f614dc606880cf186d4a963ea92a4a6df06340e3536d8e320ce29b5c83b11894c4e989817aa6d3056c38c925ea5674acc07a483381ea20cc0d64837906e06ba9b3c83511154af632492bca38b23bc3d591c4a6cb20dc3c248318ada20c29b1c7f911f14d86412885ca6bf098c01d935d8ffa21729adc7c30f394d66018915ca6af1dbc13683aca6870fac9a1534b804e4a4400d532ba52201aa98cc0d304ae4d0297bc02b08314afe2d385b30e114abe2e88222a52b0884111800d0b4e09e2933c76304f532f62e18708997322542974cb5a5b646b2653c201193b018407a4c9387fa06bc41a889e990f17443844a678c8e4cda249c49314ce12c464392bf196931f62e3861a980309949164b8b82fe32f2533ccb5040a299a586c6732382219434a4a67992632e465a87df0926499c63e8c0114ce083408392950b36251447488ef23aa24745868b8b0c961a543498671193a12b46534b0d961a124a950c1890316006a600d26718fa1f7c249856b0b36251494f88e911de0f2c8ea891d17162c3615f8c01161a19cc95791c30492321c15684ad01a63272933c7df092608449338a67020e0b0c1648c01171619cc3258695124223c42cd92958a9a154494a52678fbe15ac2cd88ef123a0b0c1648c01171619cc3258694997b0f0c9954cad831e0722653cc870c022c32634c1f506920aea62ec22b06a9230646d88c093ab180403292a8892731744ea8cb50412124c35b86af194e2e2c64980a3195a31a460082c518fa2c343f1859b226e23bc0329133190e03cc25592a098d3082406780f3102a44cc8ea88ef0b361e943ea82ab197a095c12c8c69195f06349164cad8ad2154465e91c7195d329e24989d5196a082462e82cb058231f45868c010fc6033c649934b0b36251447488ef23aa44cc07a8065048e321c2ee84ab25ed124e65a9319097212f416a80e50d0e324c5c58cb9194e192c4ea80a3251623ac45e849308ce12a4218926719594cfe33980cf118a22fc40f886f122e4cfa9aac673019e23a447791d52266247499fd203267e03ca98cccb519721f7c98c82bd161a31f46498379194e2512402c1870ebe20129a9c7b50f7a1e72489c81312254c666008cb519721f7c4ea8209161a4cbc98c928aa6a34cbc945534f8ece1e729a6c12102914d2e2b48551197a32bc3f3865b238d4d2639187cea68f11a49a2c67709354d0e3b583ab0da31b443e753418cee0aaa99fc2850d294cf60198228a6771dbc1d65295a52a072299cc37907fd4cde067867324994cd60bf83b5035d4bbe1e792ee98bb27545338c93014207ec65a856b266e32e435b86a518ba31f43f1929f0796166c5c588ef05824cd262ec1fb07d20b141658c01161a2e2c06780f3102a44cc8ea88ef2662166c65e87a50556177412b8259045a31a462e8767245a0ea40ee81ed080e0d0c3e75337814215ac3ef913916194cd66009133266919d61e18674a66b033c07953338f8a0aea998c56d0faa166a997c8ef123a44cc47491d5019e19cc8e185dd049603d2996c17f26571d741ce53298c5e09da993c5cf22a14c963eb932387fa4c863c3931f922a226298ec20701464bfa98dc12f02f54c666538c92a62f082c94f490b8ff2242a98ac03108314c4e4148818a623075497f530fa3aa2052986c75f08d214ba985c2690c754c268988354a60f034c24e53058ada474e0ff809f2516474c47781d5226603ca38bc58b0a9119d63ae817f07c615b43ea81ff0b1a23a4475888723a224541ce839b035a06bc3c3878522be01e431286bf02220284328890910aa21c447b826105ce1c5c33a88fca5a719c496953038b520bfa980c02d017d4bfe1fe92db01e54bf69628694906f20dc4a052fb830e1d7c1ce52f9835e20cc07952f78cee327297ac04504814a96952859aa5e7179c12052f18b96105a977c7d707f94bb62e68222a5d7063c2a452e983021584970c75b0a5d474e0ff91d2a57b1f4c970928a928f1d744a3867304b2245c8ea8887257a0aaa973c1990ee21522972c13703591a663e285008d271a643d28692a5c707f496f52e191d623bc48a891d25b94b7e3f083fca5bb1e1c3d58694a5b7) (q (ReplayFast.packedGroup 6 0x165c2ca949ca947047c0a1533d8b9a0a7499e54a18d96490aa4fc1c30b05527609084d2a937173414e8222a93300a493054978b9a4cf2a4ac5950b3218b423f5311808e1102649c575014207ec3e983cf2622324aa49cac70aa62afaa48c77103320eb2991c7d70eb64c8aa47c7eb0ea51d563f38754a3eb47d4174540d8e7209243044a13a81a284a377c5bd0ddd523649586f0a91700fc118548985d221cca3654878bca110aa07d40f0989521625f854d2909461e18c81a3230d52162a18529091636baa41c62f0cc552061579330a8ff1abc331547d8c5a120aa3dc5211b6151e637486470c0951de31c8484a8eb0abc12040ab80f6123405554738b02063c2c5447180f6188c23854718bb2113c01e842aa8df0c648c681a3125620948c3546d8c4a0a14912546b867e090aa34c7670f3108ce2ed8232a8cf17642278608898f503c2634471891a11c2a32c33f05fd518e3238d90a8c31ef43da945f8e021e629d2c72b274951762d385a5093e110c0098482a8b709ac0ca83a6a8b314c4925545780320302a2ac1fd1925514e08380c2a8a31724385544f800a0ba2a26c3b7170524ce45089329a5b34b46998555150d21e617488791081512e174944990e2223a535ca6b045a2892a23c7dd07fd51161e78ba6a84314c424053eb8b4e3b962d987029d630a7c0604e9987863422749c7f3104139ae22b86149c874f24721830528424ddc9f58eb104fa085472a8f011cf63ba4a22840d0d7a463475a89250c4a23dc2ed91b71e15390e18e944126ee0fbc1f48e931cd63b9414d816f1d32390aa20c3eb07da5102a22c2951d2d510e18e93c8a6ef0fac1f6832326ed5086a108e54a7d74fac2de8f0b236e3952a20c6cd064a0bf29f5c2dd27d60c9478b543d80260302a1ac00f003202fa8c6c4e50d7a4632036c04700d950ce08380bea84b0fbc1f482d8a847174c8da5421a4a23c42a0cc5d90c0d501e9f1940590ba20449f351b181a646c29e2c6cb246929d61ca8eb484fb29d4a01827c9deb01e403d8eb528423bea13ed40714ea4f1471783eb07de0fb411f85ad047a004c13e927f060a17542d28039284a50f4a0c827f1e1650cca028ef51da23b1c75a8409089e47a4a1a82191cf63c5c77481110d7e0e5494d82e91df6508c43b543f915a20fa94dc6272536484aa1ed3c51c5e0d643dd83ed0f920fa40b789291cf647ec3a6541987da0fbca0c54398ba20cbc1145419a83250e2a1dc5ad0ccd50e61f683ef047a50de0058224a86750cc7854cc7852e331aa1ac3ed07de0cac93f5433a78a0fb41f785bd1e2e38bc93f91fb065639ec0b78ed0907321fc41c54318b5a197aa17c5d5047d50b62e487950e0550ae3dd87c90ea54f469e88afea85320340535427801600540a453cd87da0fa49e65423915a508c241542587d60fb41f7823d002a0c0c2d7823e848b0bf417d85af002a09129f5c3eb07da3c5c9f58ec6a847125c215542187d60fbca0fc639012209f2a0ec7f9085a506e2888608a80f29d41f683ef280e50662d2823ea6c74d8c30454178c4a23da9cfcdbd273e36eaa0ac3ed07d224a2a09c305071136f627785111b7950462d68482a80f501c53a54098b7a0c44a04540f8ff622aaa06c5110a422842509ca130a1a2862a05c8a70fed502635f86eea80f0fb41f7914d001608f2a02c3ed07de17c40288244a8070fb41f7922ea803184c3a553ff8c5a46fa9fec013017d4fee35a84b2a7f3127c8bb53f789e237b29fac5d9084d4fce29891bea7e301fc3138472a7df01ec05653ed876a0f3c69353df8d52199220ec45f08391bbe39984eb0ddd44462e79110a7b3117420b53298d961c0a904c5c5082d3ac61f583ed1d5b04ac36b83029d3f18b432f4e9d8ba2089274dc77b17e53a6607f82d09d2f0fac1f793de9cdf09dc13a85a7001a089253aca75240a3a7a723c10705a1331e1f583ef265129d69ec821d236a29d2173c6bf02220d9c1738871124a482253accc71cde391c9ec821b0f860fac3dd81e303d649841478ead1d3a070c74b81a327da29d474d832b063a3ac43cc8e990ef60e5454353ed9d3a3ab49ec87c307d61eec1f48a77072a3a641928eb10f321dec54c4a759d3a4f643e183eb0f7629d41b08a25072a0edc74c93ed146129d674e93d90f860fac3dd83ed14d60e541db8e9914ea4fb61928798998f4f6410d87c307d61eec1f683e9065e0ca41918eb11d363a6474e9261051e3ab43cc8e970ef60e546638b2706c234429f5c6cd05f90a862e682a1240d4fa61da8c6aa7cf01e405653e5851e08a29f1c3950c4a48929f0ca5914ae0edc53453df810a09d29eec44f0bb200f421653db8d8a046426453d9a4223a7a9e6d3cd07154f5e08582d0a7ab1ad416953d396120d8463953d186ce0d8c58153cf87da0fa41c453cd8f760fb43e483e907121d329e5c02911494f261f583ed05fa0bec2d493c7801e089a9e2c3ed07de4f0e022823ca78319cc34a53bf8792247a47ec3e30eba23f29dec87d112d4bfe3f0820725fd4eee26785028da31b5436847878eba1e1a9a2c0a103f606ba06bc0d32689035606a80d700354ee696d83fea76f05fc9dac75d07354ece3948356a7631f542a9859a82b71c640ad833aa65b0f5c12c932ca75f15b45b14e0f8a42143470753ada262006c1768352a75719c434a51a9810a) (ReplayFast.packedGroup 6 0x174425f81f303da1f1c01480451de239cc9e582251dda0d4c765812d060a005c11e86c50036099c8da94991d723964a678f148b0b1e642c24e518ba6107a71ac5f50542394471a4ea58656089a71ac1711c6939467288ea51e6f042c9274f2f86564b5a728c4591ca13bc619593ca9ddf011401291909dbb05c476c4edb867e0bfc00a946a9db317d41504ecd8656484275ec50d193d3a460e081469ce7174419292d69c6b165c2cc8e3501c2389a736c11f005a0522731c08504f1394e6968e589ca3165c2cc93109c9b202c4574e4b8b2e391629094a89a5b16643578e16854337d469682a1222239fa150cdf51a5a0a849288e90854318f4a6682a09c2f041c25c4df5854234b40e08df49a5b11546968e449adf08249314d2d8066458c72c4b6b842e16eca0b42a18f821ee4150879d1ce60a8422a8b6b1a5a398c734877f1ca534b614d8033287234b47a394d11e7d34b669687790efa3bc2696cf3d0ef63bba5b5ce7300660a8422a8dbd0f721f1c696943922aa1d345b58e631e7a3cfc76e873517e635bc8da85a722e23af41418eee9adf3b740f987c706aa3aac68083351d9a047c191930327192dae3dc87c7006634b4a1c91550e9a36f47258b6b294a35bc70b8f371c3a153c7014e178a5236f470b8e3f1e5d385e39a84e11c0535be76d8e3f0a523b625b5c1e522aa1ee48e680332872165470b8d6f294a3cdc5b58ee709c237da5b5c59506f62daa725c1e503da16547368e5103921cd470e8e170aaa2b6a696c0330f8207940f6859505360a3c73183ad1c9607247298d2d072a3934745c11f06460c042d482269ce73a2c1508e91267a3a543bc87c10f721e5c22a8e45005e47c47458e9108aa39140f281ed038e39e491b82831ce6041c03a52378b2a48dc523533d88aa391401785d1044a47c622a829b1c890a8622a82a124a2391276ac1190d8a21e2150c5cd00660a8414b822485430a8476a933d03da1f041d68dbd0f721f1c197832306521d343cd93591c96394c7368e4d23e2394276ad3591cc50a860f687c1075a36f43dc87c71d723c2472c8eed05420cbc19183291e361d343cd8ecb1daa47c63be83950e6a34da22ac455292a47c422a94bf1cfd47c66de93f70b761154a6285950b3252fca5294d51d72527c7828217050a189420688f92296229c151848108fe004c2d691f11df2112c278919d04823a8aa6bc63f0c095356a6294a50f8207b478286bd0d8a3c6c76583ad1e1d534e3bc86e8a9a31dfc77953f788aa52fc78a523797da15545f34ee382320ba2419c1fb10653a6e0ce85829d0b042c0139247029117e62fc88f688ab3a149fb84551dc65294a428dbd0b761f043dc87c71dfe527c782840b091a47ec78d86bd246e455476a874d0e6a1e6474d8eeca99f0e54a445237851e3bb491b8eb88463176c01d824b046148de3bd9236a90b00cc8b14ee39dc6484478a53e5a7ca0eb2771c329065e1ee43e3874d1dc607cc3dc81e50f8e0c8c8e683531251115613f93f71d0a521422a54cb958a027c50654858f821ee42ca80332872532a9fbcf271d093cde79b87351db53cc6317827a9e4f00cc9304f25821612d2742ce8508a93c7e0e185849d0b07940f68095038637d62ca858288ab02540f281ed1d0a115474581c51e3d379e6f38df49e3f3a546de87b90f8e1d2c39984e71e62379e6fd8555158911567428f27290a11546f3848b294a1ee43e385950e963c7c29484db1be93c7e79b84e71b69379e7938e85290a1154a5285970b2a3c7c79b84db1bcd3c7e3998dbc88ab36f47978f1f0e66115278fc7b90f8e1d2a22acf2f294a3c942708dbd294a3c949fb8d9308a2112c71b84551e3d4fde2cb845327ee3c7a9b5d36b0935527e2cb85990bb6176475180e11df152167938e851b7a1ee43e3874b1dfe3c6c39984e71e6214a479ad4a51e093cc62ca8df49bcf14a46f8850b1bcd3c9e7428f271e6253247844f31a94a3cc479e848d1e7e36f43dc87c70e9613743998db49d0b3a149448f091dfe122ca5080950f8207940f685951e0a14a4a428dbf0ace07245554e878c5e1982742d4a1012a07940f685951d163a140e28e870a523cd426d8abe9e6b3a2c0d48e789e1f1b3408f8327060138fe2ca859923b536f66de8f0f0b9e4a2471f4ded9e6a37b27a1d11103ca07b42ca9289293d2af655e850d15813cee79d836706f2333279dcb2f06c62c5a795c03f0bbe10aa747c5971ccf362c2868d8e9b7b3c3c6de85950b323a3c73391db1e56533c7a18489299a3ceaa67cdbd1d1e4d647334e8fa97e3cac2468f432992172c71fce8f083a05c471f4ddb8a42376a7a2c03122ba533279ac50d1bf536f679a85971b7a36b279acf451e6a13ac7474f359e8a529426e8f34a43f148490f54cd8f821ee42ca94cb8f32160222ac5970b321152a1dc5a5287511560238455088153262e5928ca98f16cc26c54c58b2a16640488639090d530e3668300a983114c8a854bf8b2a1664240847f001a169c8a64dbd8f721f1c3a58dbca4f749ec37854bd8d9a1c2a9a0c0d3268152ee1aa82fca97300cca1c54b783fe52c6a58859aa96b1f843388207259f4b3c1ff54b38fbe4a2ca58d2b50d2d52be3f083f8a59f4b3c44e54ad801616948a854ab808a009c8c954a98a2232aaa53c5970b2a043c08981111cc2393436b84d8a94b)))) (q (q (ReplayFast.packedGroup 6 0x35eaabbc5550ace3632abad3751b3555ce00c8300aae317a421f55678b4a559aab7c30d211d487685a90130622422a6cdcd9b243955b637c925aaa431054a90556b87620f1c1e48a86923f552448f556983f22a4a911d2230bd21192ab3c5a70d111c4e3898cf0aacb15d42b08dbeaac70f1c1e48adaaac30f1c1e48ad8aabf18c4241555d810602040fa555b8016003407355598c6609e2aabc56b168d555617592392aa7079c1a95551a73637ec28c8da0aa530594a948356aa9f148428d8d5eaa9b19243258c94aa9704dc5844075805e01d2a49c2f32925056e116815aaa93230c44f55478bc21862aa2c5af0b661a22aa1c36f09255126a2483dc946b28d451983b5170128d61e383b1146955061a9835102c20902a7ed54129fa2faaaa0c51b29fa2f6276ac2191da954fe21884faaa7b18a4330553b831a54e617583aaaa6f18cc73155358f7e1edc3cc55338bc2185a9b3d3b7078605fc9b355318c52198a730c6831cc154be1ea8a36aa5b0cac3cc552b805a051220ac415082213eaa94c4150dae16daa93c1b901895496223875f809e0d5a0c3c75f030e14b2a91c51f17b154863348500aa0f0294038530d8a02541c27d48c1a61a23049a3551f827228b2a8ec6e7092506c605281b0aa370f3c52055198ba6174488252eb8afe4baaa8bc0a11471545600c801501cd544e175918aaa2305941ab550faa22543c5325511826a04dc652550f82722b0aa86c7b70f8a1d2aa43d50d290e28caa86c135026e2e1aa85c7b70f8a0e1c3a65509870a1d32a6ac20504022692726c03d27ba3934034548ba9aa522a7a3c1351e8d541e0af84d6aa0b055499352cd83fe0efc96645438a92150c0c9923491471f8c94e88a2aa07155c6b4550190fe0cea0d8c135036153fe2868deaa9fb145c2908bdc96ff0dbc1b18b7ea9f744747e850c78efe1dec8634f9d9f463e742468f56a9f3177c21754d98332064426b513582ca0d52077d13501dd522e2ef948a97c753645f154f783fa0f3c48f54f591b6226241bc181106e4df2a79cf99089a439a0d9c13502f506c60d881cf0365517e3df87b728bd20c63ea88309c1b38642868e0ca9e346ac1ab4a29960a04d451454ef96be145c5b654ed9b6619246db54eb8c923542a74d4df1bfe145c70c54e79ae6145c6b154e583320ebaa71c05104815386324864b16a1537e290851b1bf15376389815524bd536e022804306ad5366290851117c12f8e5f5850d17c5535642588ad2339534e246849aa9a30dac1bf8adea99f108423254cd95be0dac57654c5889e439a371cb8717be1b8c5ee54a9803202f2a52c12509b1521e09c8a3e88b7116c0239486a93f118c0395493831a0eaa854c39521512e9ea4983c907622e9aa49cb97077a2edaa3ac08501813a4e749813c8dcb1b9c3728bf2a8df00940604b75841a070a5a6caeb169a19345ba5439808e110aa0bc6bf02220ba2002c13d000a02b2a03c01304f12b263eb8ac89dab103476a529b88164a6a949c287280d0b9e18b82e691071644441514b83f64a4a2dac28522950bde2da82f6a71b1c8c9c653f78b7e534a8c6c31923194f8e2df946ea747154c9d149478782251a418c3bd1061443e188910ea48717849214e098a36382271dc2091c751d561f58754a30f008c8c353db85064f8a9cdc52127354d1e0699346a61b061c986530587ae4c1294fc209253d47061f391c084c30a141305171865245c29e9c3cb25c508ce1258232a7771c8c9dd53b787864eda977c1fd25dd24f63b7893c920b085c48248a38fc6228a9e6c02922a537d60978df484c301e43128260a72714c4242538d8b6a19a400d84370a014dd63959374a67b17842f187cea66b179ca3a53278e260ce2988c2652921041600c800f020a06fc05f5303831e151a944c04f088107160f381df0389498e3188486a48718a42e085b6a46f17a4221404b809607d28f8d1911b4614646fe51918a3e145c6ca5171a3f647a42e393cca2c71b441805111882217c48e74f4782722b127a2cf45026e04d46394f4594b204e45474f3f87620ed45314e098a2e141c704431b85be0c6a76cc639012215fc2424e618cfe16da71dc0cf270a4a2a4a2c7e3128938e632487d30d2912760688671093938d604785390909389e042827a9b731f943a54cb98aa24a2a564c55d0eb64df49c9893f039e32e2554c20f239901c60fe9334802f01c400b85f50b9e3d0c1508171083a38ea038ce351db2005c2cb81e503da16542a6807109e24a240e28aa9159236ec2af8e049593165c2ca8db89553165c2ca8aa91592154456540719db2005ca508e270bea398422a8e39008a01c271cc1711c713b6688880169d7313c49ed4eb38a0e36626dcc56b0aaa36e200bced9002e3abe0b88e32802f3ae476c812f1c4e044c00b47058d9a1c12755d49315813aa62e88ea78656088a752c28f07593a8e2e88ea49c9317448da4e3fa7a6315a713c5f51c7e3a8c1508f3f1c4d38fe75191631c9238fc75591111e8938fe8b18e49006238fc75393591d5e12243dc87c70bea45342d485cf24861d2c7598f471d5213746da51638bea458c22a4e3f8bea38fc72484551d46458e22f8e2782e2389a79fc02b1e7e38d422587b90f8e17d4993874b1b263d1e3998eb29e7f394479ecf3d09d63c6a79ec4df1ca23ae6a508f04802f) (ReplayFast.packedGroup 6 0x4c3421a91ceac7f00cc110563d88f212a2b1dc611239d58e63f28796ac6f1c7c28056358ce6033c4ea51518b8a4542b0ed61d167d55c621f95712c6717b43e7562981a658a2b18d33d0c2958be91482baa6674ccc1ab562d877a0f24684562b840e0ff2b14c6730d2a219415652fd8cee035c97e82ac9dcb17247728660ac4f1b2c2685129a252589c5c383b1173d589e1e283b318c944a65d7912918e558963388b72ac4719c41fc56218b4a16b4330561f83d2071aa26cb81289a2e32b0ecb610bfa2d7a41bc1fb07ae027c41b558b83c207a405c8b752b16050406a561b806a1062a78c63508fd4e260b29375230a4daca7848898dfa1e7a433c60f0c16473a0e7c3b304b21f8433981cf055607440ea9388839f219c8ea8889112e0e740e792dea5fb230c4364017802e36f21fcc7e125fa0fe2b0cc5c10b5a18ac8f78616ac2f0a4ca4154b78fbe52dab0ac4690ce21f4c323855d0eb61a3c4908895118614bc0ea849aac27044c088909c944b0edc5125611a8e62dd42c555e1894245daad6ca2716760f0c58f5585ab5a5612548c5670a9e2a42aebc6010d2546362df918ca7c7008c9f155958d3a5782ac4c1c12bad55f63ed9588aadb0804aca55198fb255f2a51c323294554163b0956ca9c70daca8254938b9a5462983c677260d4eee3b59492a5d71d9497551358e5644d29b5c5f129c5488e0af93ba98d3164c9b54879843221e2586c3e71619103e1f78c6886d3103c911436586ca58441b48d4eac230d841bd8ce086d30da46655237894a48daae9c69b2ba5583eb078dc8abbb57741bf83791a9d583e2908dc289eb13d426c521f805245ba6f6ce09243e37b2b06c4fb0a624c32a91d5231775582e5ec850d17a92e8e1298851113528ee5d58ba3147554a6a94918490a7214c12a5609877e2b4ab02c5e10d11580e2189374a9ff53fc6fc55fb9abe2a3c2aa8d5ca2bb492c2bf9158805700ac8ae482d905a0fdaafcc55f0ad637c2ae4c08f0a7a066a008c10b0021567e456892a80231a94008552d83fa572a008c7bf0f6e0044afc87c50022574cae4955080230044afd945f0f7e1edc3cc86fd2a661e742a682c9020e54b4b018929057e3944acf863129f6539c4a295bcac07517c3df87b70f321bf4a99840f2c0658140b08e512445581e06991c0ac0b0594b0145eb8bd608fab01c7c5064a0d4a348c6910e2553fe28b94feac030d9c6674cd186ce3342affc15502ae33c295bc7df256e1a52afecaf501ae2cb2afdc29d002157e63cc86fd2aa1579e594837d1689572eaf38712ab8f572cae355f785d649a2af4c50716c92e2e7048b610a422d72008d5e92a5a578c0088b8aabeb17847abc5c70c313d2e7ab82491e9557ce595836316290d965a78b2b06ca2c5282ec54d0f392bb6570837d15d92e2e5c582d29edf41747d182491edd4176126824720b957c62e39532aa5b1efc3db952cabdf2cac4a28b4aabdb3e04823824b216157062f484a50d11147691e8a790a3a56bead795c08d234b143484b73abce4b7a59bcb7306fa2cdaaf5c6030c0237faaf4c5cd2a61579e96295b8a213137c2749108a06713ac27384dd20652ece5218bb2abcb2ebc51f83b5173d578e1088406abc3172ca98528f807e4a3aaefc50d169157765a7837d1655567e23284ad2b3d576e86184e5217557667b18f9b09ca3e4aaebc02d22b1575635e86f0aba71784ae8c5c10c31573e28b8d3aab9b1efc3db879928be1be433c54b18fbe52c2ae5c51f0a462dbaae4c6fd1b71571e5a28b3f0a2a2d0aae2c7b70f8a56c2ac8c6d72b215706ae08a9294f329e45448ba9077e340aab4c2032ad1570e3df87b70f39570668583bf17612e662aa8dae94f329e41e583b5173129e651c83b314f156a61be95a8ab7b56f46e255bf8c9656e2aa7c5211795539eaa794e6aad30814ab455bd8a3636c2addc517154d2e8e1da83cb17352a0e1df8d0489a704942694a439746290c1d98a82a68309649a055a786fa569a389c7e107fd1c463888712ab731f8434a52b5a56a1a4aadbce092a9e358aad7d5af15020ecc52046918fc21a42adac171202556ce37e874cab631bf43a74ba387960ed45d155af87960ed45d0440f8822103c23255adab5a0edc1e78a80ab5b34cc1da8ad4ab5709949c7452d8eb606042b0852cab530d8c5394b8b8f7e1edc3cc945f0df2489a446d37f111a2e2aad3c36319f11c5e0c98716ab4b56941db83cf1509569656d83b51a6d568e2b4859a93df26244f752c98c62128423f50eb84124b227f2c57513fd24ee7f290eb1276123c87752e5877a3412964c0a10ad64b224f0c57325c926264c3898907862782ad0c6470f0d567e2f48688ab3b0eec1de8a98ab131f74ac4559b81a2033c619488190d62202accc025017d565e1ea8d32930f0edc1e78986ab2b080c0fc8988ab2719742db4781922a1e02077c0ef0b35564609584d6aaa70bacaa983aaa9f300fca7c49d9ab220df41b589d8ab2327b41b189dcab1f563c1e483cf1309563e4ca83c713ad55469cd95510a46146c6c74c498a1a3122622c5210a2231129fec00b27f956360ef83549dc71afc771558b827e070aac4c7d11ae9561e175945aab0b2a4c68583c31ae9560e1db8a7a9c1b383429085111c0d56062f48446aaff191c952557d8fb61f746b8557ba1aa11447c4557987aa)) (q (ReplayFast.packedGroup 6 0x1e2ca788485214a127c00985bf0d7a4264a4485df097a23dc0749231101a3dec00f80a6abb7598ca2c54d79ca210b485054798a6e53c245cc6b50c3910b62f380078b8e22e2001c4f10bb2102439984dd0d7a51e40038003085a22ac3fa88a71202240c47c94d70dd151e635e85d90b7e13c439984c91192231c3fc892528f1568636595438a62135a2e2c5c30b8a4292a71c56712894b6e96d80f09073055441c94e2a5c70ed497141af82fe0f0c0d754898fca1a84b4a54558b4e16cc38553d98b8a4f629f0d3e12ad6567453b54438b821a9c32f54418b8e0c1411354078b66135a845c2df21154d262cb9348a7af1b4418153d58b52197a9cec2b50481074627c844681ef47141d5876b0e1503c607881d101ed4e2e1f2815510754dde0f383aaa6271f5c0c0856128a94bfe06892fea5670344959849ca56b0ed4971817f271545c63b3881a9e2f58849414f118fa65682785c7ed04224732780c7ed2d513bd62d285af0e153ba611f823d0b5a501a768c3d325793b1e3f68aa89d6b4ad49454eb1a1c60a1483a4e978fda5a8273dc6af0cc939560c792eb0afe471c0e38eb10391391e395816523fe5542721d155039538be11680cf0ce6177498780f49c430e0489a4d778f7e1f2c3db933d2395331e1c38c058dfa1d425f7c3850e421d4a579c37300c2080409a931322952bc6aed901495bb16b42d983012a812b261be954294eb3fdc39a8ffa949b29345e683b7173529361e683b31a3d25761bc8d768d8711a456446c18c96193470043f5a73a2fbc3268e1e87e716b42d3861687bf16b42d38614866b461440342e5a6ea4dac89a42e38e420d4a12ec2ed069d045e95081c2822b2574763825d1c4209f41f583df07da0fbc1f48a4d1da20cd45358e5515ba0a741478a751dd23c4475a8cbf060e4f6c1f983f5054e0a9442d887505c60b9408b81150d861b0492f4add87d22574763827d149a3b4419a83eb07da3c045878b11180a2b7a535c29b1c8d29364ae8ec707de0fa48b88e7b02224f3c182832b1e2e1afc52682d1020e257476391711cf604449e7830506563c5c35f8a4d1dd209743e187bb03c607ac72a81c3034629ac1ca8eb5198e3c443cc877b050e3a5c5e64a6b84fa0fac1f68a6a949b2574763829d051e0a6c53a8f111d6a522472a495d9c86510c768425d95e20974a218ec684bb0fbc1f4825d1c5e4f5c5788ee922e239ec1f581e303d60fbc14d8a75149a395212ecaf122e239ec088827d042a0fac1f783e90076008456e895d15e6092c78591b71caa3bd43fe885d27aa09fc147825d1d692b7613e83ef07d229d416986b51e16092c57a8add180b0ecc7744af184fa0fb41f78ed1180a390c763833514ea2bc4780c27d048e092471793cd1e1529d61478a751dd1390e72193771cf605bc71794991e223c047744c059da20fac1f683ef07d23014607836115e502b601181a301593c061f583ed1d5a51049bb8f011e2e4f8c73d4efb8786341274bc3eb24523a5c77d848d1ca929360e181a314995aeeac98798ad73189432956b7954e36dc2b68db0ad6b00cc8a94f099ca23c22b59c21700f21fcab58c03708314a3e10a928ead5f042c16a564f8fae1924b2783f88997044c27286bd0995522e84c909d089a522ab56c20f038d39b68e2818d245639b40e356ab8e3e13eab54c38723991a161f786850f9d065e10680b90391064e0cb8192acf70094b3d494192821e0ab53c32507555a968c5959123095a8e09a8ca2ad430e14554569fad2216dc23b8548a6071b243659302ad3b06643b883aa9283250445083fc92671c7c8ff473b92661cea9b2c57326ca278220bc5cf082d5a6e2e18702ad0b104c2e49684ad33597436586c703e213faa31cd9528c635f20c9c19300353a262738e88ad2f139c26e8f070a623c0a990cc33057e2f4a1fdd32107f55a5643387cead2707a42a556918ed21db42db5157801a455ab47c6471e255a362f187230b6d5a2e15f936aad1300cc1125687805e02f2744c4eb1d115a1631685b68d3f1a7c3e756838646459203fc5930b1e01fc3138474ad0316442c68d2917c20f0470556798b5a198a236c46d2cf215dab3fc7eb0e3e1d2ab3ec01502893ac6043802d1d6111be2c9858f08dd15de2c7858d0aed13162c785910d7a1312b3dc087003515de3bc857688db164c2c7862308d94fd62c9859127e911be03d846eacf3459c46f407d90aa01f413181830fe54cc614b933088e7188c2395677803e01a2b3ac77b0b7e193a97ec0d325f9228e10588a280df00a4022806eace71bd437d8e60ace30fb439087ceacdf1f84b1a5477812251dab33c0512ccd59b6307860b0b6d59ae38f874ca8af003ca2b5077a0ee41f42278f76aa2f028ca8b566980c626624e4c0611391599e2f88442accb1c9c280551d8da20bf2a45c4f129151b86370951cacc71b4c36787ceacc31c8c3e786d30a05597e2f38242acbb1b2436387ceacb707ec1eb809f035d59662e8870aacaf0f341fe5655827e050406e52ab81a64aaab29c5c10c29594638e871b0b6d593e3d58782ab27195cac9564d8fda0e1c55452798fd649e438d86f50e994ee610393b8ac971c840b2913509fe0d5c1c191aaac9315344a256478c26523ab22c0ab116211c2b21c20700c24ee69dc80f4ac771834b1d56418eca1d843de8db90df6) (q (ReplayFast.packedGroup 6 0x426c08682a50972127c84c84a1092e07841538413098304340bc908d08020b62209c22b05460aec26090a1051e454a153ce51091a426c08682a50972127c84c803d092e01bc2249045054e08f412195db0baa2174456842a854f3944246909b021a0a9425c849f2132411401e81df054e104c221c1df04820b642f7840106a5104e728848d2136127c84c803d0812128424b801f00de112420981151d960abcaed906510ba085c03c88ad0ffa51c4214810f2142006c23c84f1213a13642d496630d9e49943a48352854f3944246909b021a12e424f9099092e01bc22484ef231610a420088af05b2217caed42a580aa01bc2248e51022a3b2c247909f091a426c34586b50d4a12ac35b90a10b7601f484c808b208a0384943872b230a1f3c29894f08117176c1258607120644fc119833302f205c4846900d08020ca41c4407d9ca21ad40378055299d01be728848d2136131c2dd806f001a02448328217050a18943fb807d01164264204844b021a12d425e84970d160a947bd947111521fd4453890d120623e432786070c0a1b7412690a51d464232152c07d021a46240374183aa2e26aa045c49f021a12d203ece51091a426c037808b011e004c08a8ecb091e427c0fa807d2132127c91b8803088613e42d6847f0a6e1f3c35b84b280fb3944261904510163dec246909b00de023c04581151d9607d40a7809120ca00642638ec5091e427c210807d0e664294ad0909d09e2060a03ec409049600ec00f8625050a085c2dd946702ea240c42a87f500fa0984a3882a5054e31a2261ce51098e202c7bd8451091a426c037808f0116045476581f5003200342dd848f213e48c484c84c3049a4234751917d214a16bc00195432139130e728880b1ef6123484d9231213200f426384510fee16ec261885d10ae22b4a0e44c39ca2131c246909b00de0244832880b1ef648c484c803d081208ac228801f011e022c08a8ecb03ea1fdc31282170032004c03b85bb29ae576ca079471167a08f42d788af114e11e40b284d90012130c47c480b9ca2123484d806f011e0454765800d02164aea401c49f25111fde2ed85d9208a48c484c406f898e3944037904525623dec12585db0b761144401941b100639449588f7b098e11440379045049600ec00f848d2136123c84f87f720ca189414282151d8a240c42a913f04c208cc152817902ea220c4a8807c900739449588f7b098e114403790450496123484d85db0b76200c85287330c12240c3fa93dd213205e40b8945d211a47a480648039ca24ac47bd84c708a201bc822824b091a426c247909f0fee419414288030306127c25a84b3059a2b8a401c5310d961204268849f2c1a1c7caa841839ca242742068451049600ec00f8079042a16ec7628ec92132522c9ee8e4d054a22bc3fa80eb10be200c004890328da08cc0c1883928cd1fde9fd863922ee4fe471a84972132507c15184c125623dea2dac029051e3a72260d47122da08c2037ce51091a426c91890990456123c84f93fb098e0454765806f0b5a490471a84830d6e125c25184bd01d2043408581f5222a3dec227803d28e21304457885d1016576cb3b823d049a0d14846406f898e3944246909b2462426411587f710ba13047bd810b00dd130645685d9081216ec2478e51213e123484d801f007a51c49ee849725fa45dc24090650a62085c03c85b5213a13043fe47f784561234728909b091e427c9fd95db048208fc97a8039002a3deca6b87f720ca18e471a941e8fef3944246909b246242642639471114e007c22785d9081216ec247909f042e01e431287f711f21ae46c3961309ae130e84e93a50982130c6cb56138d72104c2988477213a16dc35e85d12149361e2408531213a4e942608d86a9af1234728909b092e4bf48bb94d6abb7394415182af29af098483244c79ca24284263842d2089503e2468e512136004c048824120ca0a8c13053fb8c6a14dc2425231893e599a406c60f2ca1131e7289231201a123c84f848d21364fec84c85df007e503c24b880d20ca18e404894772726149cb09909d09e2137c263842ea83f0eaca0f480d9ca2428435a8e51091e427c918900d00464fec84c940f092e01e4246909b29ae0a1440654d7807e177c20482150fee229c21592b1089a3dea406d6130a624ac440684bc9d37598c26b480d9ef6125c01f85df004603a474d80a7101a1fd4226842aa81f3944918900d281e12dc08581711ef5503e72886b521414fee72890a1091a426c24f93faa463394485094d724614b4604584a3090105160198144a463394482281151d96123c84f848d213648c429385310a6e427496888b92306429435e84dd27f6125c24f90990bbe00fc278940f085d4b4635084a1096548c610a8e51091e427c246909b28ee1604832862524624b4435887910966429424b849f0b7e42642ef803f2bb64274a2c96958b5e16a430a55dba132102435e9694a5a348c4728848d213651dc8328625091e427c2c092c9042a045476595db213a103496887cf0f1653c48528497093e16fc35e90990bbe00fcb4ac8f909e2229c21752d18c7a1ef42f192d10f3148c62478e51213e160431e87e524621ef439e8798a4633944246909b091e427c7658115259216043f295db213a1034a3b90650c4a01e41428583033a085420987cf0c6a) (ReplayFast.packedGroup 6 0xe045545489882a52229b3c1f90ada05cc9b3554f8f7a1ed4aa783aaae1b082c33892ceae171c742f9561f83c2587ab84c7e327715c1e1e48ab2ae0b15b44a25703882a1dac3b7966ca51f177c94750f389ba43ca26dc4e709b643e2b80c55b0ae6159c70a56ff878631fab7ec1ff03fa07ec4f540ef83fe15ac05080ee8a8b152c2a287650b155beeb7d83c9078e2b1ab7dcca9079e297a967c7e1259d5be62e0865eadef3e2422790d4adeb158c4a254018fd65002b79c7ed239956ce3f295b2ade3077c8e6530f91ba4c3c2ee56ef8e420d52b76c7bd0f355bae87d8fe9091643b2878d10521e212347f656e984061c4a8b0d16128cd5b9e0f784a8adcb231c49295d483630f440d856e386e60dfc24956e18fde2aa2937c3c324dd5b7e0ee83aca6270e9c1d481dd13031ecc8e647818f0223aa4bec4df21e525e626d902692e70f3c98948f3879e4c5a20ac8f30829036e25984bd01b612a220ac97912e625f420a851b13015b763eb93b8adb71f8434b56d984025b5e0308e2ea77b4ef419c49738a0e25cc4bc50d189be4342b6ac0a11c7523ce28b897288d311a447956d38e421d3ab68c1fd030206b2b67c1ed0f9d5b3635782daad971c841a84873872a0ba44399212ad9306341d356c7801222ec23a548b8d5e197a9f4d48b27d14dde1758351069e1ef49bb56c58f7a1ecc3a755b18fca56c2b61c58b12755636ac691ccad83080c1bc8712ad7f52e40e556bd8f7a1e62b54c55111815a86067820901e54e1610493850b3559de33992b6ac2719c432592b6a5531f64954560da26623bc2cd52a981a219c42ff92a8abb70d1c121556b84124adaaa7c1dd239954a610784068ceb4dfc4188674835f02840d744158e3e1052a8bc921103a03c23c3c3c30f0d54460508d6ea9af079c0ef81c692f7078415d49738a421434a6b897b0e3e25caa6bc50d082a25ca889c0e52225533e0c4813f038d531e32392b6a9170f3c9f053e9a7c255ac9f4545d8ae62ab2a27c3832a2550863b284d68a771f3c29d8e9aa83f1e4c3c687cea83b1bfc3a8541b893e51f2a0cc5871275503e1db8786a81b160c49d54058aa215ac2b18abea54b15b40ff92a4a57715a42b18b6295eb2bd49838b2c96230dbc1af8b10a46318a431587cea33b15945a8519586ee2c0a8bec4350e5654a28b6cb0b0a2a2c2284fc5151d89426650089fb0a2a27fa822c7b30db13cbe3908f2b8fca1d4a762c52116c1398eaa78bc89c9b145c7034d9782be1d226c3c6cb09ad31a63e287b70ea52fbe37a86fb0b6d2dae3f68bee967b407c27590d892a30f54688490d969614845a748f98e3e1cac1c6484d8fd251a241cd0bb09ba430a405d02f09ce40a2401c5ed0e3e111a3fbc5a105d11d2638f84fe8e2f40ac27591028dbb1c5c2c344cf9a9614546a34411882210d40af84ff099e16da327c165088d181e14a8e628b8b0a8c9b544f5872a513c13144c78fca1e643de8db88987192c2b592b6853318bc14c8e268887110c0318067132d110e571806113550a9e3959510854b14c4ac840c7a80a51b2037c32b064a462a022ce51054a3dec0148e51022a01141528f7b1d9601bc948919280df39440378449054a3dec06390a10b76116484c82a7213a000c85284f10bb2123c84f848d213614e40478e3528ee12042d685a720ca125c21388af0fea217c481826105464bd4822940d1e5e4232153ce51008a0454765848f213e123484d853125a2049415394071c690a9e7288115008a0a947bd8ecb25224652152c0c7008a01bc72881151d96123c84f848d21360154152909d0a624b440928465093e120423f808f0b6613d40fa42a59ca20a9420684bf1ca2031c85085bb00de1124246909b0d7a0a9c84c93f9093e41943998335208a176c1258b6b10990cd619a80e0854f015472880c7299e01ba152c171201a47ec85240c79ca201bc2318f7b02f205c4846807d2019022e25080c680fb171c8f440459ca2123484d810d091e427c152808b208a014484c80451ef601f425c84a100264fec0378465054e130c221877b2121130e1528e5101164114022805100de1194086848f213e42647bd807d0972125c00a803903be1124246909b10aa1fd4aed842905b248bc27784f108020d4c84e86cf0a621362221ce51091a426c247909f054a004c9fd808b208a014484c80451ef601f408684b909420a9c2df86db0bce002c08a8ecb124a171c93282270e5e47bc18283310dd61ae435e961324964272153c1151d9642942e2918324c9022e728810d00de1124246909b054e426422c8457093e3dec85084b90b761a2c04542a784560a940098e51021a123c84f81e103be01bc224848d213610842ef805308c642842dd84430fea240ca06908d0802424414382a7094212ac260c2d905b60a3c15d42a789721204241955f0d161adc2988621054e4272221d19d1e5613c424b942121390a9672882a51ef60434209c02900d50a9e2ec85bb022a3b2c00184f1214a4674b2e88a90fea2434481864f283218143ba82490e5e4234195920e854b3944086848f213e01bc224848d21360a9425c8497093e426401e82a7001a003c20990450886576c42e88ad085213bc278909d0a62531c9c94443888608f2209ce51091a426c08684b90942078411584c1057605e4147908d08020b6a153ce51091a))))) (q (q (q (ReplayFast.packedGroup 6 0x37d476086cd060a1f1c0f98e2b002e08ac1aa82ff001e0bf42e882290f8207b47524e2b860e47ec73b8305258238aa6fac307060a38b4187830d1bea39d48fd8e769beb3a5473c8df49ceb0a842e1874705ba07cc3e3814d071a0e441ab82cb24c938b61838e7506223b3c7798ef11c5939e603e8ee69ceb0c1c7678e7900fa0a82183d3e523f639d418483071cf139d618291db0b8e089c00793e50f8207b4111828f075a530c8fd8ec3062639d2a1ec30502994f9618291db27ca0c5c18a92991cf14f968ed830525323a541898ef2a3b70a8418b831323b6005c77951db85420c4c18b8ef305420c24189830504560d6476185d10f8e07cc1aa87c103da1b3417f82fd001e4f9278ac5ab04853bfe085949e9cd3179c30c4e5f80fa37d272ec6a9250538b60b88e2c9ca70a749024e37801659f2712c5971bda1d1c7158e7702f23892715c1711c4705cc7154e1781a219c4324924c9b831d3c6f64daf86da2d725ebcbdf0aa62f5a5f3c5650a9e2f9a5cccac91a9e0ddc6374aab90122aac6df406980d22e642cb8d2d8a1a145c6d64b998b2e36ec2838db09557371c2ac8db0901320242b2854f1b8120266db85531b5d11ae2aa856d1b81115622a856717311156555854f154d106e2d985a90cc501a622a8e371dfe01a422e841b0b3212ca22ac41b0b3212cc244848b08aa394c78a445588ba01a671b84550916385c7298e171c6e1154245841b00d2166425984531a5a3972034ce171c6e1154245841b0b3201a4259845f1a5a388a034ce171c6e11542458dbd0836397c00b82a10042092c10a844f007a102c2cc84b901d201a440487f528e211ac3f98d2d294d397e3dc85970f8e39663a58dec9c2f385c71bd4951cb1115677f841b0b3212cc70b845f1c6e34b472f817108a9385e20d85991c2e39a2796c5cb0cc5106e2ca8599083611fca1e86af1cd23cb4a1191daa87b1abc2448e511e29106e357841a8f97002ca1e441b8f961f0472c863b1cd2106c78a91db89123bfa20dc0310b4e106c258829128e939a68ed8e6909163cb28edc48f0912397a72cc5950b32476ca5f8f15091e3962bbec56912895dee2a891fc8d071f143db86830cfe5de6bb9874eade30e04aa7955306a61eccb7846ad8fda5bc4171469f8d5a1a7abbbc3872bc548060069200aeeb009499557738dfe1bdc2db4c418a2e14846205771aede427e84f851716c15dbe5b7851b16b95db69b593749bb714346ed576b823e0c9c0a457698d7e16fc3bd86250de2249442a887109e95d9e9ee824d22c15d96a488302a87f50fc0af84fcaec7170c3a38704a70f027c9c357618ad24c5a9c5c7d30c8e4f0299fc7df0d2d244624284a8918b033c95141af83f615d40d7481f8412033c3ef858d0ce6231445f933f10de207c474891724060ab407a80f30b364f0434b801f091e18942dd86531212244442a913f102251b411993e702fe4e2ab6ac56b2da9596e8e8965aaebf19cc967575d8b861c2aa28d4510e9659b4badc5c10cc1582eb0585170a0e2f82025c04f00955d66308860d0b6d20de2b08836a39302848e4553983321dc4a9c57578ad247f2baac0910c7209e2b9dd53b05d644c4b9d57538ce2192c5b957118c265c4294ec7e3253a46b2071c0e300355d461e59316ab27564c13694610b6d5d3e05d80b30cd15d3636594d924714a8e10492a2a87f13ec9ba872305fd10aea1f842aae97179c2f2805300355d263b28798a6fb1f4c323937c898707fc26157478f8a1edc3a654c78ad2531aba2c5e70b861d0c8c1965d0c6e16daba1c3252c674f1ca614bef8bd258ca20ac41517dd564e20a9592901b1054406567b882a59eab5dc4152d755a7e20a969ead231054b48568d882a5a320c9c4150325045e20a8116a5431054950558b882a562ab1dc4152c75590620a964090cf10544335279882a49e2b28c4152ca1595620a9654a61310549845673882a59cab36c4152cd9573620a95cc9cc310547305243882a490a06ac41501a94eb620a93aca35310548d45227882a489a9a5c415269519e620a867884e310541385233882a48ca3d0c4150f4147ce20a91f2a25f105489751d7882a475a8e7c415239d44c620a91308cd31054334401b882a006a2dbc4150b6d5d061de937a9c8b3914249573f8ada52ca43cc1110d7e21e2b9ec6130e3e523ab67c1eb2d9d5c4e10383feac571f5cb1556db86f65c4a879c4e721e511a62ae8468a81f1f5ca0753e98ce65b6a6bbc3f127d11f363e68d76ad33165cb4c566f840e59ba0e8c5ed03a15206014822484bb057412e42938526520206ec41501b953761f294dc93c307e44f0529b842e4a6a441c3e511050bde39282f6abf315c4afc510989d64422acec3b12b395cee3de8356ae73428c0228fc8ae6f15fc0cb47a5840e205489991d5113a17743d283fea11707fc8fe4cad8eca206a1cec3b11959096e1cd825b073932b61ad908a866f083c656425b84b60cdab9ac0d127715cce33895caae63082c95b572f840e1c4ab96c37b0bfe4b3aa96c6712a595cae0f782baae53081cb12562b876e58aab21c3792c855c9e33895b8ae4b19c41058b72ae471d943cd57218ad64c5ab8fc351069e1ed4b78571d840201840bd571b8d6a185ab8cc68105755c5e85d84df20295c563ee93b8ae2717fcb865711a8021d443908388ae1f) (ReplayFast.packedGroup 6 0x345abcec3c507a20f4c54c46598caa19648e7979caf8b378c06b8c4eaf8736c44a28d46aeeb08044c8499b86fe0dac4cd4f499e925dd2be0c4f308454e3631d85b6a447023413d4411a71a10449114b318a1a2cc2bdfc76f0ed65d62bdec5c10cc55eee71291caaf73311462657b7964a1d745b857b58b8e46ca3e8c7db0fa2386abd9cf67274d5ec63e287b70e9d5e2e2f2966489e30fac21184f12f155ebe3e481f10a015ea63de97a8af5b59443a557ab9d361982bd4c63b2de153963b894e4af4f396491a57a58fda38aa907ce4b241d3b9e3f68ee6af47005c22257a18032039abcfcf1f04795e76b788422875f1ecc1d7579b9a5a36c236ec6dd00355e6639083832b655e5e3f28e2aaabb0884111800b2ab95e56515888d16415e4e1b1899aaf230d8c58e4fe38f42090a227cfe31fd2113c7a9578f868e108abc6c34503e950fe0e6943e9abb35746a385511abd5e2e3b585b6a6934d2439385b681df075407757898b6609ea6add7851ab614346af5787886a17cabc2c5170a0e359abc1c02f28e95e06667836b1ae55d9e25580e09fcf1cd4bb34f6782f205cc7b34f499fce05cc7a4577f824a48d2bbacfe71e9d5d163998fd4ae0737ec701856d15892b4e56d856515a55bde27584e921fd408e8158f63089e408ab78c7290e4a16dab49c635084545068a08750acfb169c71347458e7e1d1421156718c5e16da3e0c7c11a7d181e30385a72365598e8e794a4aa3b05e4a8e553d802254f2b30ca95077e3432aedd5db0e721cdc870565d893e4762b19d0d50896433293dd27b0279531688094c51f3158c66c79577153958663f597732c0f59443a6498b814a028c4c555e9adee4332aedd0b50e6642c2adace9b1d1e199aab8d4a50f7a56ca05ec08301793a1e2e68e86aabb169412155478bde576aa93d3e50cc154760b98f60aa1356d47c054bf845609f4368834b1d3616daa53c0832a4d397e39581651cbe4eb2a52c6fd29431f943cc549f84864a8489881f4a92b1ef43d9874ca68752549a18a88a92b0f341e58aa4a91306fc0dc81f4a83f507c1e683cb158d507e6b283d7151d09c636b812b04e10be617c85b6a7cb59442ca53d78f1e392a9c8c4a909714d2e72585b6a6870f5c6a1533d801e47ba995ce5f01814bf604380c08207047c00d40f9820603e40fa5291a52204dc09c8984a523273c09a898e825b07a40f7812ca483530c17e815d0c2948c604781f4904b024c00d481184da18ea002c023104a204400241678246059a30ad6ef06aa178c30a520d860a0bfa8f9c66909f947be36882fea3b7307c6aa9607199d121e2a08486a3531a8caa344878c6a121a29fc53f2d9d46963b2819aa3070facb818422a2f306540c8801aa2c70574096436186c208b43d2513ba92256427a1c4770eda5a4c2544f3d85d65bc279ac0dd05753c9615797549e3f013402481f49e370b241c74f09860a4842782c5bd22753be689a84d49de700a474e4eed80320522270d029204e13848174ee78e4254220fec1fd06de06ca4eac0d10ce2275276ec20f25013b3e38f8752809711642804017802e012a765c01726553b0e00b97749d83005cba24bef802e2fba34fc0170d3d3abe00b94889d4b005ca8e4e9b802e48c229dc0170a753a5600b8e9a9d1f005ca0f4e7f802e4f5a342c0170d09134e00b84d29cf3005cb304e77802e458a73ac0172c61397e00b955c9cb3005cb314e4b802e5972719c0172ae138b600b96189c57005cb384e25802e4cf2711c01724191d5600b87548da3005c3684dc1802e4e4269ec0172351049600b8124926f005c9a5440f802e103a3e7c01726851f1e00b92908f73005c49b47a1802e49022ccc0170f41165e00b91ee8b2b005c8f94509802e460a278c0172349116e00b9178823b005c08e4423802e1f3a0fac01703e90c1e00b966329490a861508b5d0a1a2d62150c5172bd107ce11692fc83cb145c6554017802e07942cc845f1e4901a62d785a90c31005e00b87b90b2e1f1c72c80171a7a07942cb859908b63be42318e8f00d2147c6f440698b3214242118dd0802f079477885971bda005c0348f090b2a0a8200bc30729423c140f280170f72165c3e385991c96124c3a9845b1df213c4655851f08c607ca6dec5a90c2d34f678d8f3d09ba3cd473f4c839d7a328a4fcc5171d651f062868d3c83e7005c2cb8c830a1a32120f2c1f303ca1ee42cb87c71b810a8637e858083e747ec0f98e251b7907ce0f285f505423b7471141ed8536482a0f2c1f305423abc72f87c10f72174c7668e530f3246d40f280691e1207b42ca8f1e930f171c354829d07e6198a2c2c9e7130e27e20f9c1f30656171c72f80691e121f043dc81e503da16548da81c31c5600dc93085849c57397c71981711cfd07ce2e38e5f00d23c243e087b903ca07b42ca814d044e002c007802f29360a3c0e183ad03e61d1c2c241f383e60e2e97982c124c907ce0f281ed038601a478487c10f7216542c281f30f8e530c1ab838b0596185c6fac5af0e110c1e0348f431e11005e6fa8305002e484476540178f8207b418383ad002e0c149088f1b060a1744b194307802e0c1418385d1051e088a183c30524223c6a00bc3052422005c18c8eec802f0c1400b8e5f242239fa00bc307060a005c7738ecf063239dc94c82a08453006413d4017860e)) (q (ReplayFast.packedGroup 6 0x50863b094208007112c001553d8ad6608a51ad53d14690b36bce82ccaa7b0f14bf3537d858e54f2235c56b08d515762ae937cab5b58ecb204e8b80663a2a3b5c76b2b5901d614a80748fa31f643e84f43852a5e0a303c2950c0d19fe33f8f429d0f0a5c74346ad870a1ab20e8c3212ec5013e02781d0b07b14c42d38485003216a426b47a184561e82b98c5ef08454da62c89368ad8f102cb63536583f24d9207bc18d01ed000e2de8002ac9f0f34b2754b78ce25cc295cc7d9257145f68be9374818f0a1406353898ad652da716c72b271118a63148e2cb0770e3c9008029249e4a3ca3d58398ade2b52c1bd39730462b024f6c37f13d95fde5228bb495db5fdc57642f983220be2405d6f71015465e8cb8b4ab06b60cc63c8373166960ce1b78379161560c66ba8d4b0ade357ac17cd510ada2a2ac15d13106a560a6c159828aaf355e454b44e389c643e2c16c5ad002609025b0cb6106fa2cbac15c37906fe35cac14cb3506fa2dbab54cd6507aa2a3a63bc7db1af52fd65fa8c6118ee31e4b548c70b04f113485b58259cb213fabc0c72309f5569ead39780af2b0d8c67442f985f20eb2bbcc12703e956b617983a8a32f5e545a840ab8156244c8cb480d8c161fac4069778a67b4aec6fe4b27a67a089a512cb2714493cfead68f3f18f20eec6854f3f9e7e0f1c63355ad95263cfc5404b27ab5a0f3c1da8b26944b28c45128a26b04715c42ba8dfc85e30bc41d3582187920f1c56a43fb8fae0feac0fcdfd1a460edc6af581d8f3e5d242c1581b96162dc41ea8a2eadff143c56542f984da0be41d5559dadfe31824a8d59d12a1606633484fea71b19e49c658158aca3542433c8672f8d49b687f926d09c14e5e9cb98149913296c63683cf1911605e0928e94b02b5adc2b285671565604e2b4856b15311e063ea87810b356046b088f64b01f15a42b18d64b01b15a42b18dd6b0171c7c795410985ba4eda07dc10901f607d2c04c0af22454d269a48422aa5f4bac5f24a33971a28cc5c1544d974e5132166c2cd2a5e2edac03c7e70f39291e5238bb0a86f08fca1b823caf5b5944bd68789084560160478480816b3c7c12040af815e02d400d4bbda6ea2ef293ccdc104f52ef693c8bbcb007548c28b8519177d60061e18b96afff392c65e551b86da0dec2494a45948a0f3c5f95445876a5112519c3cf14654ea63b28422a4f35ffc2878be0910308b444093a8978349e4ab84a47aa362fb251cc13f0282006a258cbc1079e28e2166c3c9078e291a163c4b1059a0b1cc008bbf0a322f62c00c4b1059a0b1c28b9522afff147c5de57fd8a2e2eba571c51f15c55fee57497f98a2e2b9a5decbbf0a1a2ef2bfbc37f06f22ed256fcae106c62b7a440c881255549e693c871d2b655fd6115823f0f4309f43d0475fa6d617943af8444aedb5db415357f38ab22f925e3cbc70a1a2f229cac7d70f064c7c9ca57f1a1aa3e24125904aabf741241258f8295232a44afd53afa75e28b2bf7c1e7012644c252cd79d14b20f3453457ed877e2962bf5c3b3079629eabedc5692fb55fa626a8948afcf0ecc1e58a56afcb0eb40c891ef07515f8e26b93a4afc315b454e57df96865f7628b8b3e99ab2cec1b38cd4a80b2cd41b18b1896632cc459a4b6796ce14345b8455b845a4aaa22ac4551b7e36c42ad8aac88ab501422a5557aaae28ac2b18a2caaaf159caab57db8aea28ba163c6af058d39e673c96650b6d5e1e2db87272f0d5f661f581f4af9710543cc4acf8a9e2b3ab33c5d12ee6088aa62c7b528f70d541ab831d07215066a3d8db4a07f092c81f532d860a1c1a947d131071d3efe7df82831f9d433e2d285af0e053f0e1bf8379152d3a9e1bf83791a8138ce31b8276950f5f245438a7707822a6268ac2831f81340e1728dec8f834dd46f642cf88124a3a163c6b52cce0b1c39087eb04fe0b3c11185d10e950b3e39083830ea50b1e083827f058e088c2e886b52cce1d441678388895f413c21fcfc31fb50b1e719832b063a09fc8aa9667070e0d6421f86b5021648143f584b1095e1d2cb3f87bd0e3a0b1c08694a5047e3a9c1d48d03167a2d043e0904f04060fdc44b8887219e15340e58d15184a36549968a9ca19f5f2c4a2864d1b453a9e13f920522ee39bc94083ab26865f340cc94189c6710fc35a966709620b3c13f92050ea247ec37e961119925afc9a190aa887f1ad4085827f240a599c3f584b1095e433cbeb843f1c661c7c2e88ea70ea5433e08682cf058e042c13f92052cce12c42578e6f252a433c195957b1c665314143844ea19f09fc9028751065e1bf4abd92810a32507a719c7eb0e961f247194b41968614345a04e338fd61d2cb3f8e329f771cac0b28fba9fef47645ba4fbb86aa0c741534fb19fee3d641258fba9e9b0a1c14184411e9a092c7d84fc3891a433a220c28705063f0a21fc43f088250de2d29436a09f413c7c6824b21bd41b6bec8287050241b2becd0b3050a41a2bebc44f20ee0a14a6257d58b065d242c557d3844608842d3800d0905599e25895509c671ef47195289acce10fc94493b2afa30a9cb339374a95b08fca56823caf9f15ac4a257cd9b02360c54d856d2f97360498b8d38950f0ecc1e68a86949b09fc5268d0507823542be4c3cb07ae0efc6884d1780a64a82681cd171a860f0468157c78fce1e6268bc3cd0766) (q (ReplayFast.packedGroup 6 0x4476290851b19453d7e7af98bb29d13e1616184ad05ca111a7afd8bb318e5b8cc638f851ebd406e3258db09ebf406cc5d970b2c7e4814110920b044600347a485a70b9a3d7c16d84ad090644746e285171b693d7eaf1952924163d24c5d92210a2e3d1c92b8f5eb1930fccbde501bb18e406c7c2c5ff029a58fc7c2501bb1765c2cc64851720364814110920b04460b6c00685a70b9a12b424194fb1b69406e80d963f0442482c111800d1e923b742d385cd04f63dcc14293a6a037632428b98bb028e088c2e68e031e8e192480d58c9b176387432482232c7e17349d358c7b1765dc258dc377163545b68b68492b18b09cc16858c38a2e2cbaaacc2b32ab1630625682da98a70dcc1bc836718a562fe38f960ab17b3c7c9794adda5e6005456e517b900e45ecb1b58b38e861cf4c5958bba55e62ea80ccf0b05a12b8e5718ae89f0b3e140b890188d2314645ae43fb8d221eac1fd58bb829a1d42c5cd185100e13ec27e85ef22f5593e8d6931fa63e593ac5bcf2b316b1c7c15058b38b2a392cbae58b187d20fbc168570ba55e5c2ac57c6490d2562b6172823d26d608fc0b19664b14b1fb4c5258ab8bca1862c54d7df0a32147c5ae408981b20222c53c127075962963f582dab0771c7cc11578182460c02b9dc49f17792d36a708b4cae170534999c7512aa14a3e35a8750a4b70eec1ea8d369f774ac40859781071e496c16883ef23ca0c74a4085a7240a455477880292932480448282db249e60ec94780dd09563eeca30933322ee463c13d969d2e76161c109970aaf03496c8f2831d22aa3bc41c19781314703fc0125781a932479401491532f5a529492294810b4e4814958810b2f5a543416883ef2402241416d80dd2cfe12ac15d848304f65a741d581dd28e65c2e49d970aa4b73bc4bc0810b24b50b4e0d182d2ae032b046af83b51a45546638983ff2a323862567d7010aca2b3a972d2e51aa1319e63383b7196d62161d883c91a3d5c2ebcd84d312915aa6c428d0f078635eaa00d6fb2d5231ca552caa51a860f54544525ba49e496c1c783911f7637b292dc07308be00a403580410086011c927890500e60a3c778949906b258dc77f950d2f5a0aecb8582d90d6e496ca009711095638ac38d8329043a4e34bd3846712924a4e0f9979b1ab65df46f742d380464a4a168c2d1058e0b4abc0c3ed071e042c3e483ef00e6500416c47c18f820e3a994c6fd2f5a52924bec3c91bf925e64be84e912f125f64be90289b0716cc9944a9b9b0634e41e78a9aa7db347c6a883b515653a669f697811d323592552c3c9078e2a92c50cd8f128a34eac4fcd0b077a35d29f6d3ed2f01627650385111419626e06e9718b133141c705589782aa3392c4ac027037a06dc7654d6d8e3e00443f295ad084507ce5ae8ce9187a07cc6e848c19aae30846b688c11a1d624e2838acab1231d2c72c9758b11f2ebc4a28bd8b11b2f6c5e78baf2e1a2f62c45ce4d0d22356ac44d8892f355c1eb838c6f14ba0f3c64a49fd93fe14344fe579d8cae5e72498c205126247f2b83d7071aa20f545455707878e5c1ac44cd2d0a0e36ea6f7cdfd0a1a37bac43c7df0fa637f2c42d5a5152d5ea6052828aaec7079cbb14025804a48040605779a71e0c0ab30c7c52f515346249837f09260dac57f4bb38602551473b4b95a9a20d9c5ca412382465de2521ca432cc22ecac41d7690cc962061638e8f0cc934061b38d00a4db19ec2f944e3823a0522270d26d09c213b4271587f8e421d2ac3ec50d18712c461b98b10a9ff3eb4816848d2049393672694feb0f7145c5b1587786e661dac3cc6471bf9550e9c985b32a8514fe29f9816b0ef0de46375875a24a1b34becc12702465f6417e5873ad26121258dd6e306be2c6a31ac66b2b9518c631886350b2e0fcac38c7e50e9961be6398379161161b66408135153961ae014929730d34b5c2e88750a7531fa49d45867aa8a392ab49c6312d25472e8e587e90f123892c32c4cd0e914656106928096735b8c56491951671618ebcb8388b0c31e2cbd64fe39c563f8a615cc2b0a1a30b2c2fc51f179161761eb83cb18fd079628381e4abbf577c5a5585b90525c72c2cce2b071150c61f687211d3539e62d294308d331a6473c5857a2423f42c2ad855217d581e32e9606b0ab112c85b58538ad62a92b7cd8432df161463d59324a8735944ad844b189622ea2a08c49f282250e2c27c7e50f35152649d85490b0d61369868dec8dbb5a74a3b45498326152404986dcaf3b1974bce584baabe120c240876d0e893a3e0088e8eb09348d44a458478afe072a314c6292f7933b61bf836719d95e46bc88cd4a7e314d426b4b8f84d24fc259bc72127592b7e5c78ade96432c8459583b716a1257659b837f12b961161b38cf8b08716b42d38618b083146428f8db0b07f0de46bd58239ab60de41504b8f86f20d9c5c74e4d8a0e3932bf3c5670aca2a92af2d5af0a2e5792bd6c7bd0f661d2aad0c50109f6057cad04005834600126dec5af1b7957ce1db8b24a33f467caf9579d8fca5eb2bc0ca7f158e0edc54755e783c6070a994c5a90cc11c0e38193292f013a9e75395e6af072abc2ff8ab0aed317243c78e9b0cc559e62d29678a7e308dc2db53d5ade24c22923c5b327a9241600792468fff24143ff93f0aec7077c0e151838fd6460ab20c30f2ed1) (ReplayFast.packedGroup 6 0x3dcc80c82731ebe5ad48a9800d263e0fcc048941d04f64ddc426941f2f66192ca70851b2831507e290836719f9507613990190b8e185c2f285e31ebe5ad41989153001e36f46f6984d226a5d9298fd047125141b6b788350a08f44d46f6501984e63f562e3926484e75ed47b99153001a5ad42e38f5f28ea0244c58904704e61cf437b83252032489c4bd8f312cce5d6413d85e523225a749868fd51c99406680c82d484e7411c8a9800f2d6a171cc588f5f2d8a5ec4198897b20da1fb4785874f1c560b54b2882731cfd41b616d80f91ee65ad47af9475012258440e5851702f205cca0f8f6092f71bcc3f68f0b239a25ec16a504781f2454c00596b5266a1bb27ebccc90a263cea7eac6492f653e1eaa0922e9ee763247af85c11ee603e4c588f870c1a5b14bd8952722a65ad400783311faa3f5c33246ed82f205cc3768f489faf5ec4c1d85949fab18bc3f691cd28625b7c73f4fbf8ba246ca7d9c24b208d3e1e2e1873d0e861bf4bd54f738c3a610ca1c975a9e6318cc31b85089a7b3be47564691a6ea45ea341d0ab050e4302179cfd51e9e092c7d94293a0da3efc7eb40f9b1623d7c98f8f8705265ecc179950905060a1c7b98f49010a00bc8da86071d3a169c15883311c4e0e846f6866901f207d4b43820f05b50bcea0e8d3c85273e1c98f98b11ebe49448b785cd1e920034b0486911d0e18bc1498f312ab21a0c19882f32aa25e1c6f656098ea21bf474386909f0f4c7cbda8f492c123e1aa75d4eb1a99582698f97b51e92171ca418690ab8b07a415d531fa40a024428b85211ebe52e40199153044a45bc3a890ab21820a0c143906b1fa2021498f94e90c92380a98fc79f28c24c7c6f6551782460c0aa70d60f0c923732a3ad5b10fca1bf4b5e46f385b653841684175a9224e3c2c1409182ee3d7c0ba86f3012260a4a3a837f02f205cc1b397b31c3233e43248f3d1c3a34c4a9496091ec151d6191837f06ce4e9c67c4d3daa1246cc1438f488123024437997b32a120a0c1438f731e9200bc08394748123481437981750122545c8604091806608942d48f5f29724814379817531621e7ca2f946122ba20e46f698b9303213fc00981df03de101c16882bb012234f4a7d9418aa2f53a43248eb28de705d40bb8f5f0de660a48b78033001a49441bf817902e60d9c7a48cf91e7a3cc437646f382ea62c4928916f0b9a00340198f490de61a4474393310c5e0acc34152a980c2080495446f3a4a245bc0198f49001a173490286f302ea3d7caa88ded08ca10d43488f310c5e16dc1798330a9c303f415d53a7a31637b28b6d5511bda11948c588068de7454c01997b50de645b499ecf492f6605e40b982871ec145b68a980332f6a1bcc7a48f87af660a1ca844eb39bfa146c70e49239c3a144470546f382ea6322341c7890f1e4d246f641759ebe05d43a886fd23d61a0a376cf5b05023d82348d16d1ee51a0e0ba87511ebe1a0ca5c97b28d071d4437e866482eb1a440bb8f5f0de6610c8f8975b07f619240ba8f6706f205e41b386ed29721a0a0bac6910de647c41fd864930865d6c2fa817712461c7c9d394b907f619243a787ed02e90fee6cf85191bf105d67c390cb00ce05d46cf8d8f1a7e139c1e683fa9247248c7c380671d66363a379c69102ee3d7c379837902f20d9c33286ed0d0652e47b3806f19f6192467b46838e3e5b14bd8874f0d061fb46b88ccf0c92462c1758d0b07823e32376c36706f2248c7b394b92d8a5ec46ad87ed1c561bb298fd5893031248e7268649313237f2379c6f30d2211748f590c08d233d7cad8871d0d2218642e094608de71994348c1771ebe56c438f87210d220d9c376cce90a0e33c2348cf5f2b621ef4a528f5f2b621c7c38d861102ee1a44bac862f1ee646cc8b68f488d2318f437e85f52476532441c8f831c9a05d40308a092bc612b4c4586711ba11676379859d0dd91a0e6ba97a519f505debb88f5f0d0605dc491875105421c7c3a987ed0dfa61ec28b817902e63cec3488b2e924705dca77970b1ebe248cc5a95b09247184434194e10cca5a247b341778d063d7c0bc817302ee1d4437e82a116e21c7c3a987ed280a2cd4348d44f23160f347878f6082ef1a442fa868302f205dc5b68f5f1696192c99e869312462284a8b95c52bc658ec98f551796da2d2c3258b710cca1f4cb2b8107166a3d643f68aa9014a28ba99ecb6d0c96269405195170d254c7ebcb9404906f19243e988368d073d7c34187510db61bf415094ef0e3e1d4c3f6931f30f6593cc61531fa9de2dc459a8203263e1c4a341c683267a5c2e28f97dca67b1a0c348c69116851a0e2fa8f5f08ae5c2c07484b90d065d14a778517168e192c75a856926795d1607485f516da2d2ca6a80a30c961a4c4908923103a2284079972f01922cd425487ed155246ec0618fd6ae173d7cb8594ef0a2e08147af8b470c961a4c49088f123fa5d5c99ec2a10e3e56c499e570b96da26945a5864b0d26248c45096e9166a1fb45549777145e199408380a51fad45b614095089fb35d147ec4f5f9ebe62ec8b68f5f2e16631c290851b09564814110920b044600342d385cd090653ec6d858c79ebe0b1cc5d970b318e4814110920b044600342d385cd0956120ca7d8a0100c23e0a8b6cb392dc62e2c8b68b1b058a0b927afd8bb29fa62ec7af92218926)))) (q (q (ReplayFast.packedGroup 6 0x2a0656a83bd150152a63de87c50f924d22a30d7d905fd51761c08fbaa8b713c44039112a27744ec7564cab8a0e32aa54dca9b2f99355e1bc837f1aad469611f87a10ece08ac13e823f047a5e7c3d08013002a46929c3cf99091e3d4a87ad10321ea40aa8cecac1013e2822114c637074608a473f4f6d849209347b6454bad22152a84bcb4b233a2d1a541d7eb15062a2a810cbab128a2f22523d021148d41c639b87391ff140868108d7507ae2a4a810c3cd07962b52805c209270d3cc69cb945d1b8d1f3e312862320e10c2e16886a505750c2618483170616402a184d0210612425a0bbc7cf1e6205daa0fc4770b0550768e78798a687516c1d381e92e9505de3e7817693e3003ca544183830627c2536c36714d92e5600797a68a9315245a749ed8d9a5b2a4c5cb95299912c69a184b08307262c0c1445593da11529e8c01501ce048a1afcb1906be2c2a99ed1bf1f1d431e25181f4a18b2cd41e48b709f4b431c865877d218925063eb8940997f0de41b38cbe933b26a44cf83b713392936b4e858093432934515809f13413dc67d282491ee14cee3f591831ced4a3ebc9899e9913127c49d4aa5954a32224c1c99f13060f3c4d45153ab5229b41b58a96a17b07bcbf750b99fb641bc14290d6a1334e3ca4894f0a03348b4a489804a0133f6c86b848f21a53f5e01996829f7f0c3c18c90089f1f3e3c8604d37877e34da7dcc3d707822a126a8d4190a2e56f2267c4cf1a9d340e1e983c51aa103e635a80f900de0b047dc98ad1a06366a7dcc7eb18d2486c71597f49a0703e435a806f08ca2cc6160936a81f303e468187eb0d6a1d4c03782cb307503e668186b500de0b2c160897b0fd61ad43a9871f058e03e45988465095662dcaef842116ce5df43eb89a515f62d54b899549260d340e7dc806f05960b0468189289f731ad44bd97709f1f42f424490b89f0b430485e848f1fa13d86b658b109ebf2a9c6a383b51a31358ebc585b72d1a60925b0cb6106f20dfc6b149ed86f227b27a5c37f1d0d3ace75980be9e6309b42db4ee9b04e3e0a58dcb1b29a1166609f85989d67021c137863a9ccf00bc94b49f993f2399a74ed6ff15452c466298b1127a13a1ead296a899b700cc8b74aeb95d6336c5774cd599aa0de4bc84e5f9cbe0294051898e9cbf2a9c04f89fa89ef13dcbbf435b962e2cbc1ad8b08968b11447c74b418ce2531a56fc23505a124f621b80528d13108c712868881231a1c88980e52c5d01be72f8b4101223d7c7438b450ea21bf4b0598032ff60b6c168920500de0c94a5c8fbf08ca2b7cb088435100e5afcbb995ed127a5792743cb4101222d143f698bf0ea5397e5a08091168a62fca474cdb8c8e2b925a0c0913006117404898032d6a2d0404898b10bea3d7c5a2860d2c16115c348963726ea077c0f796f305b60b4456f84ad311a336c80a84eb2185336ebb98f312e312d1604894fc96830244a7e861330052c5671285b696275bc41aa4ab1a90654c415d4a4d814a028c4c149a7aa52514a027c351009e0d3a278c68709e11a0e1b3837f19b515261b58b1489e3039415d4455934e0df44cf427396260dac5a24177a67616da048c2732aa23d7c22a8277316248140bb827301220b1c2328e870b561abc403936b058a13c4a0f977089e3544c0379205052600bc0618e5f037e1e7ca7390ab079a0ecc5268eb32dea349a22ac2732aa22d040bb827301220b1c22a8b8b14264e7c05182f385e63d2c12682471f7111560488177240a12ac35b86a50d5e11945a082731ebe44d421b84552ee20a4c2788929155248148e681e10d0600cc8ab822522b2169cc0c84830f7a51842a486fe8d07203419884f31d5a4684ac844f1a9723d8222ac2732ee202440bb920508ca4fe421a91350d6e1abc5a082731ebe115455489290d060bca22ac6af240a0b1c22a892929f60bcc84c809f1562148455644558d6e1a9435798b1240a0b1473784f1109a162c49d92e72832115437f96f71072405c0908e948dff0dfc1b38ce089e339bc35b86a50ba20c9437f84f09683024401782c70d4a1adc7a180c301822aa40408b4084ef0abc77482d11e7a09dcc1682749d0f5d9c2324b4185760b42406c94919d91bfe737954f05a11bb603089fe84e702447af86ff04e652e41928177291e1c7cc11954f058a39bc37646ff81221fac7af98b1240a4a3c37b86ff1d3a3efc33c800b101a523c90d871f1fc60a844bdd5fb217d20363f5873d101a3a6c798829284e71d440bbc6b5012103e65a0851f0a1e2d92048cf5f02ee024407c8f8504e637b4037901884e73e1413980f902ee3d7c4bd8b6b00de0de46ad497bb162024407c827318d2486c9028f851d3a002c7eb8fbf1ebe1bf48a9897b1d0e4cf27ebcfe3250e1fb47eb5153a9723e161398751283a411ca0e8f5f22a60cc490282730ea203e40bb83492aa237b4b01925908ca16aca0f8f8509711bb67b092510dd9507e1bc94e69ec305e40b997b31eb60a0c7b05153a83a09cc3a88f5f22a644d490283231b360d441a784650f6a077c02791cd318150761398177012203e43a89018a63f13fc6f6516d880e0774916515384e61d447af9205064645b2774c2af1dd1406628b8cec9ee7108c5f7872c84e703e47af82731b7a3dcc2e192650c2e178c1928351125237b4b4d978b03be101a7b9c17701f2) (ReplayFast.packedGroup 6 0x41041258f789e2b3c547ee55c9a0fe01e47f555a59f323e442468f52a87f4dd4a1f532b818606fc995552b87d25f6252cd85d14b1526ec18980f1a8e5724c185325879a4c928f7d79123dd3ffe7ff831120853ff618783191ff93b96772949aa5530f145b951cbacf2090a875c6af1e2f0a743324ee58d5e3b9414e838705b53c567a8824b1f69020604080e693e327c4a954ee59dca0a74b664ee59dca5a3414e86af05aa0fa478a838d0b9212e4a419769068e13c278acee52d1a0a743578f170b920b541c086f921d63c54b3895a4a1d70a74b3c4ee5853a1abc772968c9e2f0fa48e58f16992f32949548c969bb316342c885931bb103be07790ea932b15b42b58a02931b26444c6856913291a1620a96510d09581e37b9758867b055419e53adac0e58b211dc23b27595ece89184feaa4b4614a9250c5a18a2c2a694d7b318f115662838d2888d711ac2ac5731847e17ac3b99730af9731bc4518c8eae6f5cdc6518cb70ade323ab9bd737191a159464a57378ac615a4654498980c226229f2c65727c958061bc9600ad1b1abc20d412d857604b479a4e999d32145cac25641aac6024ab03c51718cd37de2a885691bed50d632b87932c0d19661f686589c2f1f4c70b455fa7fa50d2235c46b0abd42668bb9098a03345dc80c5503831e5cdaa08c45928212cde1c18b36a55b0a0cb204ba78fbe4ab2386c70d174d279639389e4a7530fa49d453c9853e514a8cac0b923294e560af9864890f023c24347a98a9a24ea12dc7a904b505663ef8158a4831b34920536981726042208c5a908214be60fd92f8885710242154b27a7922c9a32cc7e70cb121e61888878a1eb0f949b44eab8fca5f2a6aec3c927292b3ea818d5c8ab33aac5678558845355641144dd59ba214846ea505385de5bc41aa92272e552bc657890f50492414a7d5c1e703de5a320d3c6d50352069c7d554bf87a20f545ef5013a5420722541c09f14c529de1e88a35077229da386c3c507720f4c68842fd85fe629c17e46d5a02642bc0d28fce823f047c38686d505f528ee5418a3aa43f42f41a9441b853a336c20d516d96de0dac58c4f73814226ba572c0a115c9106e14e98c922da526cb3c841b0cca1734902921f239e0b6c1f487e907023dca27cc4f903e948ce25c911305a908a61148422a2db526c14e96790cca106c19885cd2466003c16d94832a6259e433283e90fd245b42038e7f03c252fc16a57d987de0b5a7b9c465097212942188f72a97f52fc558412785fe0bf4093922caf9b28d463097ed1705345e88c91231a2e0722be0c5af0e4a5502bdccc9518de0edc63154a98f6a52a2bd9c209138d5eae22b84a8af4f0de461055118ad6544290ec26529b10c26184921caacb0bfc17c82fc93df1f64347445b8066116a2afd5650abd279621a84fa931327bc4c489e5076a26526bbcd7709255bfe3f083ff2c86226c0eb985a8127062c0494e9d801a121254fd6ff1d3a143454f5391897a114c9c857a5801e51aea3285af28d55e8661180d71ab15e4ea488484af230fac17d567b9b2217fc6c95435a86a59ea722d01f02e23e2270ad78b2c6e594a624c7d31619157e6e3855f1c292a167228a81950a14845404c45af7231146244e758f121e3c73a576580164a5ab81c1410cd25aa2b2ad6552ac5565e3d592b6a4b7083c08b4a85a4b62b6c1de8a8495032a041dd959695a75c0c56985670ae63872b89d7132ec91a563ec8694a3470034113414ba346116cbd0814aa49739649255787ad5238dabb9c0b30176006a2ccc22b04fa1662122c33f04892fd65fa8c6eaecf604cc17559d97f60ec46084d0998e634241dd8a8eaaf350044a894d909c1050ea51814302360d5aab1c1e903c2070a9f0c4a708c90e961a08343074a5b3c0fa4d77aac655e24a8d59d27c235dc4a856ff8a3e5bfaacecd772b3a4f82bb2cab3077a29eabadc43926e94d0e1d381e726855d1633988feae270f541dd8d1eae17251429088c09c3f1f443ea87df1c3d038e06f80e2969331bc54583bb1a09142e2858b48adef0b241c856ed8f6a5bb2b79d3b3071d5b7e1f482bd30cd2bde339867115ed431e71a90c6ad7f19cc1fc56b787da0ad41a296a9837a06dc0fa569b854e549c8c24eed801a3bb2925d24b0a665f04879568d812619a2412c433094e127c4125689ab4a0b62941ce2525051b5636a938eaa07540c2b1854f1a910e960fa83a52f015a1e5618a8f131e5ca455a5683aeda366ab33c4f105b1595e79a82d8a1e7396491d4a2b945615cc2b88b50945728c42b78a2a89b7136c8794585944a019c0308584ac9f0c7c0a345539952154c650562f8ce2375ab16d62d1aca0ec46934cb18a9e15946584d3385760b62633cc67313e0f241d88d32a58b4b1438953afa75e2d724f9cb3f00c227caad4cd5f2b520ec46578d22aa9f1ed4aa7497d92fa357ab14cc73128a328ab04d1851bd9319e6338c78abe72dc4af98b34a9b35244ac894d8a1e743cc87f54d987520e9c36994d8aa07540c6a555ed8bfe1a4a60fcc1f2c523552af2c5ff238557262b19814832f063c0cb455995aa156456655bdb06e5adaad4cd5f078e2b02752c7671d49569627884b8aa9f1ef43e29348aa4f5644a4891aa825304a4ae454f1814203c2a68cc9514ba0f0c63152c5a58a1a4aa66d591262246aa2c4d4910b11)) (q (ReplayFast.packedGroup 6 0x14cac8831d03c6185c2f185038a0637b20f1c29d28e9014e35a805324ca179c14e966280a7072cbb195630d6a014c92d92a1022e2dd40f1961706620a74b2b96f30c2d595eaf584bcac2f1e443c586fd1c4a185aad7c6b5253201f414e95af28ea1872b09c28f2cad57aeb1d94a4ab5f1ad48fd929900fa56bc14e857f08ae51d430b8dbd0bc66132ad7c29d0f3d2c563c8878b1c962c52a95c1e903125d2aa70c2c729c153aea7d8d50a9c306fc0dc8ec301f14d2e78a94fb2e2e5e6a6facdf50ba24d2aa69c79f0f3a37d42e891cea98b40b48148489204951ee79a82d4a8c3041c0e55437a44e0b5a0e4d1d9020e072213ac27b04ea16b431983ef0b294f9e9f389132d71505e2bf87650fd21e6a9ebd66d2f593dce7b98bc4986f19c43398c36a75f48d426d531f9762352c0528a92a4fb042c037527b83d20634b0b43a5874a518276dc5a90b4a3b6a8b0c7d50ad249f234dc7e70b861e2432a869b27ae2c52885c459097943ae779806ea1731a9cbde50738a66605a25ac2c700e512ce25a84b2a083191caf650378d7e044493d4ff3870a0b927d8d5cb113e207446194d301e529068b093dc947f290428b8a3e9f170b248aa4f75b08235f27b0c3510d9a16da344d6930d113d36bf48b609e3758eca5042638c4a098a78acf6116713be6bd895329d4b08141018d4a9cdf352c1b78c8e8bef17dc3754a2b94564eba68fc07300dd12d616384b49a2b041c25e4b859df244ea5a6c311282d09de157827725292a1e1f7829725da41dc1638a8695632a1c14e86af2a552abe02080e6950f0a7454385c921d61e3c3c48aaf1dca56548a684230016551c35782d5097203945584aeb88721402557c6af09792a1e14e86af097a5b341c3841a94870d1c11f4a37af1e55ea46dd4eb0c9a2e12257cb4d15d5121e243820d095e041c5ba92812ec6062c543838105a228dc008831d240a410454b88db04ee488ca3d85a72bd5236e5ba88db1486354251bc487020e28da543c487020e2dd40c797632ac608341c78403146e00443cc98170f7a4c7a521cd15087d28de5ba9473039512be18e848701720b241c78b752ec6558c15f82c7043a0a3c25780111ca2236cbc4936b0952119425948dbacba47642568d9a8a3b236c48c44afa6d2121e78d84af07020b4418e8a871e36121c00884af020e03641c095690f3e15341639205021a2abc68f851d095a39bc21f95af146e584c5214e6fa2ee3e2cbc686f28a3b0b1c2598e6f0a3a10fa737c49f2ae9347e1c08aaf240a28ec85c8277054e4e7a557d23924d21d9c0f38277298a1e62543cf1b29f912be243879f071e1fa4bea44879e360c74902848707020b0ca1b810729fa5dc42578a87209e3d34baa8e6f29c224ea543c2c723d614841fa44afa86e0b1c543904f1e9a39bcb4e846b0b0e12bc81b9782950f50dc16391eb155e2a1c68f83d70a42373268fcf15050a3dd4737969d08d6161c5cb4a87895e5a747378d1f150e41ca257c46b0b0e3fcc5cb82872215121e78d9205063a0b1c1c787f105a2041c07e810d2aa212b424382a717c62e2c9cf84af22ee3d3485c4a87850a3c52257cfb1095e24ec1598a872cf2161a243c2d1058e1fc41c78345074207d42438ea49e370c7415f8f1b2fb35db46f650458f6a4112be6c205040631e2bc7ca3b148648f42fe96ea81ab08340e4813f02820352bc4d66106ad5386b4e85869d4b162c49d8d509a0f148c6da4ab38fca54d475294a0952f53f453b960a948b29146bd83d7152d1b0636094ec955f2acc3248aae970b192c6bc4b8397122e0c5c2977d171902361a0808d03e929f61fa94e082cf50fc0b34a778e3e36e251ec43f178928de51e8a3714fa0ecc5464a37877e0f2c6834a35946a29dc51b97cca06f3fd40d19036aebb60045db54d1ae265342b6dc1a31fd55b3e11990568e5b56940b894fe8d9f13cc2f686cf0e5932f66de8cbcacf7323cb9b931718dd29368e28a4c81ab0354b54565d831e062488f965d0b665f8ab0ed0f1087e0c64a7f52e5a1e24b94a7f5617a4460aeaaf5c7b5283957a6bae878b0a1150d65f78444973b023c5ce96ce9c7f1e54a1a4ccd9c7e0db41ae8ccca6b71d9ca505145ac3a57acb3d46e5878e2e1a370c6e10dca2e326c9cd3b1b1e364c6c896db1b0941de2e69616a0b7023c2414b9d8a82121251ecbad147a0ed45ce4f6d9eda3e7c123905a9beb16946fa444fabd241dc140844e87430adcbc7408d811a0e84bc49780a1b752a4281504d862243826cfcd9f220616fc8804d9f8b7616f48824a33946640b252cd1731b3d1eee3dd935a94670c6488242cd859a296451946039686180c6d04f8b8a7260125cbd0db1f16092c8264b4fa28a3fa424690ec946f2e5c1dd8a368a172d3c2858b4aa07f31e45c483cb14c510fe21f90d69eeb40fc7ba57a99fd22b6e880848f21f529de53b97cc948b29141e683cb15b51ba62de86e8af23371495c8da6aed3165c30e4d9f8ed616da301c6030bfe367ab9cc64d2f511ba639986e88f871f0c3cc572b840608044f5568d96da2d2c3238b70acf346841a1969ca76743648488311203d4b9618897389f7362149724d379f7234dc56d50418b5a08dc9d9827b2e55347e1df83d71a3d345668a8281050e41fa68acd151fd53f7629e84809f6312bc7a6cf4d1fba0a047d84fdda10a) (q (ReplayFast.packedGroup 6 0x47e0c6811f074d139687b910509ca40b2159c2b32c0913e627c842294870d1c52182c3071d1b46b6d902c874b1b441d251158c5a3cb2852c079004604440d196b32851048e09183492462006a847c2430b5e545a7afcf5f2a3e28827afc1352a953bee67c8f3d1a61343e1bc837f1a1d347617797c09a27171c7344a8b85460902521c7bd0f6a1e8452143438f6a0d0c8f74a5d8fda0e14b694a3b9ebe429468e838f15160ed451d8efb27da2974808908f1a25404637e90109a3b42947af8a5d0706347488a83b50a363462852d0a51ebe297477d93ed14762a2c1da908f1a2619768a7865d0cae50e28a7c6fd1e3655c27afcaad0a2e3d7a433c6fd10cd446e2a6859a9747019c10187e10c022e8c99c4b498dfa29ee3f2981c94bb2d2488d8a7b0762297288dc3b5078e318a88aca8b214b347428d8f5e95173bec9f68a8b1a0a0eec63786fd1476423c69c9011a0220a74994508f8a323d7a808c29d1e353bee77d958315153bee1e78efa972b2e548a644fbaa9e13ea7dfc29b063a482a7bfc0f905824812797c329028d3b6615f806e9b0f068c51f4d33853601ba690c45326293456390987099b70e0c1714937aeca4bca41cc8391efe24dc0bc908e971f171cc5542f7843a086c13382f7171d333672880f89957336c1984a87801a2a1c9984937926e48448524c87851e481249bc329202220e40b88f7e912314c4a3b485bad5a3eea41cd2f721491f0e76e8fba8d8f46ac15344cd8eba0f0c95241e3a7b60e540dec85b11220f720bbd87300323a52071c7c3036e038c14e8e5100a606f405c80bb016605dcc0581e30f224afcaa884cd0f8a1f246fa44cd80a6602c95f8411190d078e9a995213032078c2668d51257e4cf20f1c01b008e10dc07c84bc82ef20e414e93530f9206f405c8e5102ee538425c417790721ed43e287c3053a4d4c6f686fb037a06e438e81770f7a1b1c07197972aca59440db91c72c4e39440e0971701720254a94805303c60a4431d41e39ab6127cc2a89f909560c9c7268055190620940f1850d141120e60298f2b1bd9209696d972e837b06dc14e8e5100a620949a98f2b037920963e181b701c654a414e8e5100a615343c588251e561bec37a8c692f2e1c7c38e95653112356c8e294fb21563b644a28839195658a241ccd5b07621564ad448258f861e442bf81b701c60a747288ded1aa253ec9649699190d1f0e0db80e32a520a7472880530f3e46f41ce854d30e237b491094e71aa2140c3e194fb21563b641d88caf128a56a428d8d308f8702ec05981c1303207343ddc3090d9f3efcab7901c8a075a946f644ff9dda49720dbc1b701c654a45884327893e11920f9c763261506de0298f2f01c60626a948b3881c754a414e80532ae20c9c07193a71251038e1938053053a55c49d38053053a55c46a88053053a55c407184492aa1038e27f81b701c60c9c19887910afe014c14e95711ca207cc6c3801903120a6ca7d8b752aa261cc48286cf08c907ce07181b70a9a54a4728971731420a6c0db80e3064e086c72897170afe1534029829d2ae254a4bb194fb1bda539c2338ed9259262e427e8945025a10c40f944ff81c60a6c2814327836e15fcac88325053a0e7407180532ae237b427f826fae9e5d8a0dbc0e30536072a09fc2350605038e14e95291ca2050409f81b72b861eec13780b9016616640dd81b5126e03e4071426f853a06dc3cf832726a6448c1a980532ae254a44948e51053a06f67c28d50836f014c14e95711ca215fc3e185b3036e0b1c41241b7828204fc137801b00a60a74a949571037a55443e181b70afe1d8c2d385ad065e0a3ca9a941d0c76445424084ad2d1109be0298e51053a54a4ab881410f8616cc8ae81b726ae1d8c2d6857f0a9a09bc19783232a6a0e7431d846708f612e415f95411252354441c970b03e51f0e2bf8053053a55c472887c3058e5414412c0f900e6625422c87c930991f0e029829d2ae255443e1810b08b22094bd79894904b014c14e95711bd91f0e0298e51053a54a4ab881c12aa206dc09f8141199a12e42328825093e10cc00d82670f8533360e0857f00a60a74ab895291ca212b415f847f0f8711949b58ded1aa244d449494fa86b71e7cb54911b0f850cb610183fe80a7014c14f80531a2a1ad405c80bb06b650940e095c31a4234cc2e19265197a0cb4a9480e38972038c6664d33827e32f268ac6b500a602e41ad94251a2a348639e87e5097a12e4b1d96730845345635a8053017202ec1ad94250b8602cc1f9861d2a66185c9328b1529ae118ca9581c703c2083c666c2911a650e763da96bc86b746f402986b506b63c6c1f991bf0d6a0d6c78d8dbd00a602e48de84b908ae444c16c87e90f321ef4c26435b80a61ad468a40538b8e014a17ecccd06b5078e672839d1a41014e35a805302164b0414e93992bd601ca029c6b503c6453c02941e3ab5e1ad494b800b001a003c17e81e3229f17948a742fd8a065d8cc2386b5197a361c3a482fc8a0707acaf342fd8d6a32f43a395290dea1cf40e5878b0f221e54bb1984727b2108cc398e25244e105497986332dde0bf49a541e383c61f9428187bd0f8a1f2438e93e50f31140eab198470fca1d3c14e93cf2a6a5284c39963b095212ca0f1d763308e1ad430b8dbd0bc6135c2814053ab5e5d8cc2386b50436) (ReplayFast.packedGroup 6 0x389c1c9969d00ea3d8c118884910ea0ba4771810f09ae409a42dc10b240101d619480ff00ea063442d81bf1d8523fe194827f240a23fc141901e91ff0ca413f9205200923e67c482831eed21a61a2979e889f540443442118592481410842c3886a1192108c2590592053407e825921da100c22784ad02160b0c1648211058e0fa4232936b0442088c00585a52ace111c1d288f9054e42d41c64881a9f656940b794fe8d2b063c0e14259889e12b416182c711fe2c3412c8b6d1bbe312c8768381110233da12cc10b0592488c08582c900de0d6458688ff2462113c25682c3185e2bdc5aa8afb16962c64069864b02aa1a5448d8921122e21fc46191d5264e4d1c15582dd16d20964b4e8b24985f2c3447f872f2462113c25682c3185e31243258c2d246a5e42624c8ff0586113c2569231161a30bcaf6891719a6146c61e4c2f99be338c60586712572034c4908917118647549a382ab19ea095c12c949119852c3629088fe928f095ca4848ffa1d65dc4918844f095a041c16182c7161a0ccc79e83812bc630bc4a38e1f040a23fc2cd88e911de475448e8c4918a237949a08d34989330dc91f8e391b99251e70c8c4d1c3a251c77d4c2f87023c2a586c44f095a0b0c16482c7185e2c348f590eb1c32313467c8de11c3a034c6244b0d985e48c422784ad058608441638f012bc6371470c8c4d19f237841ac864b02aa08b406992ab161a21a43d19500985f041c6178ce111fe578c2a68da924aa36d42b58ac49b53041c7c581ca91ff15345698337101323fc4044ce1ac9a5ddc9cb4c2fa462113c25682c3058e43ac1028c2f247e314467e8de502aa0d9c11692ab10d221b443f88f106761e8c2cd4c2f9b9230bc6d48ce123fa034c96a91c0a47f192c61b92b6a46b334c48b5231859243aca7e5223870201ba669d1d510fa334a8bad0c3049241628b7c10b21f70d640374487850228fa227c4b3089e27e4164810b00de121c1c384030e3e42d60a68ea90e95121e45c82c9021601bc20182c7216a199407e82c304220fa46cd90fb1d52455424350fb871a4dd4bb684a5074942d6aa88211080e0b241c392ed0422101c3f4844f01fa0fa487d873f2ce61bec9d48595302e42d44fc50fb8422101c1c387e905920e740a6874a9f43162c7d050eb870e3c2a227c2c9300655441649205020e042c1618f0b070e43ac94a814d089d43b608582c900dd43ae108840301fa0fa425283a505864dac1648ea9029a0884111800b0b4a111447c82a708465eb41c650a18ce60ab283ec305028d03b60aa822d019e01840768819102a21fc8ea833b0f5a0ab281ec27f05a140ee3f3981ca00716dc8e78e9b0f393fa6c1e914d001a003caa14eef810a0a44062453f8a7e12247778e5121f53bbe29f848d1ca23fa4777902b1f7f041c0da4eef8a7e12347f490031f7e3d0c01781150536030c995945703de40ec7cb8eef215d40ee0b790be9f7f00bc75190d51e8641f4141910310e63efc85048738632044435f8872a0630c748d55003891a041c7f44fdd9b2e461417f4df78d4a12f2319c29b018514fe72890ec83d707ac29f44118b661042159c633056532e6101933895d70f5cb9c48ff8ac637da27bc1df09ed0d0e3e2834291f73aa4875404980924e720dbc359036d0bc63938aea81bf037cb1e419183220bc2422c2052e55023e0478fdc900b0b1c83b452b997223a48ea92030aa238ec477891d0fbe4f04402946d227a190433986970b76177410a85db10ae211406792a304660f9c2c688f111fe1c5445f934720062364295840d11f5056610481589d673acc061502fa35a546280ec5c331652b7656e922ea02f170c9205007ab5225f21f5c3eb2fc914fe0ee853e8d335ebc34c4e158d523852658c2cb2dbd154e658855289ef07bc27b4661858e41dc8b992690cc13ee67dc97b89fa70ee497d4c5d91d2475447a83e710760ab40a78c5c95cb0e0c1724a87934228fc5728996905b2a1c8b746d5871201ba0d3c1a70daa3f4c0d190168c5362c431446858f121a120fec203078e20b40fe4faf81ea48fc99f4f69979e19246eb4f31870e0b6276aced50fb61f7469f4ed59b421f8c6a0463b9e6256f2092d21b18d218ea082d3f30a6216cc96884d7020a0492766c02f020e0a6c97e4277851e09da277d02f09de117490484ef89de4bdc7b444ef89de394c81e44efa40a40eca118faf09de05e480e44ef8b76007c1ac85d3006e48441478ecd060a45d48038219072a01e49ed862510ba217c45694c12062102401e85d927ba1ff44208ed509dd02ae24680aaa06b0b2c7dd44efa06a13bc08786b9246947be2e68662a33700bc8cd51bf807a502c9ee51bda37a15d42b48aa2a37b614c6d150b588725aaa4f8c22b04fa4ff4024804d29110fbe0708350836b0a6c4f881ed06520a6c1f781b503763b0c0374e7582c20d3a680c0f905a91a0673a83a683e71a040f94b77a4ca0fcc836436b9a022c741b58b769a030dfc6804a6b8fd61d3a1f7c3ef07d229aa857c30b15525b843db947a86170c2c16d4fa59f4a42d4857877921652f9e5f397f317d93b369088ecd063a20e2421c24b108608ca3e8d57d05961f4273ac3eb03ba07a40c6845a98c3172434d8e74971b389c91181c28e1b1c346308c7f171a0ecc6354c618eea51341e083cd18c14576504931713d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f40028075060a508c08a800101123ddc47c80ad872a02b2044c02f063a477414a8f430816190c2d394a7075606fc88b80890f7e41ca000c77b0b7e14f400285f700ea0c741828f9509da4ab47bb91df0c0e00022fcc005065617e2321c02f1ddd17e67288f9a865317e472883288c83008c0d1903686530cac00285f71b3e0ca43bd8f9a86530cac0028f9b0656001419495d90a7a01d4956910f07263e4c7bb93e308163d4a2fcc32b000a14f403a83291ca257642fc800506563e6a2fcd2ad1f263ddc9f191df1ea514f6728831d000a09647bd43d9820e3d0a056d44916990086143862300f647dc48980ac8003086481b86bf000200843788f991f223e5c48092ad0c463ddc2d185db04ee3daa169c395210d0b3e2808dec84f3055cc4b406d841e070a025d44b07b1011670f859a800b3944025821d236a0014036802906560ca4022810b129204547dd806b2402241420087c70a7a501c242406d851e012a022c04500da47e4025406d8bee011486b831d00da0114848906f0d7e01d408885bf021601e43128075004609e2022c06d009609fc03a831d060a0b3c2df877b05a64ab47e48023034601149f342d39f821dec2df8023034640dc83242cf8bee41fc036804b0bee01d418e83052292428c09ec1a30046044435f839523ea04f2036c04b063a17dc13f807506560c1441c811121b201b48448ffb072a008c0d1813d1042215443887f7244901b68408fed0222008c0d193db26c204f2002c04b043a09fc2fb8075063a0cac1948305236a0a3c03682cf10724364878800521020b4c7f64005a1123fec8838395000a217490942cf80960a3c10e91b504fe17dc03a831d060a0b3c2fc8fc92146426c8328023091a068c2df877b27cd17e635f84af20fe41e47e085bf0ef61234002948c895f4ab443990ee859f042c7ed90d7212241bc01185bf0f9e044435f807904f3198492790cd059e412a036cb3d09d620e484090f11fda0b4c882404bb14620b47dd8401070e0fa40368029044a169c2fb832b279a01d418e804b0bf2042c900827904f63b2c1628393031a213490286410c8612bcbc1884907ae3732257c4af13423faa424c5ff2f060f5c6e54643a1e2190c39981a30146264a025d2b1105a17dc7dd8401070e0fa43308029044a16a42d3920528ba49141958329021648044828ecb009612ac6a88ded090624ec9f891f2809700a4085806b0086241490093cd240a08942d485a705aa13c479a84830f8a517c0259849273e62740518642905b3eec1c394fc8c8743c45a7873307ea3faa036c643005208942d39205279a17dc03a831d06560ca4330810b00da01ac90080390f96436486690d5212220b4acf9408905b2cf44738497090628f2321d20528ba49149e680290bee01d418e832b1f760e1c321806d821601b2330c029008e464a321cd9f21ae412c86a90d9212208542ed87330d7e502449289270ff21814325864312e223da036c44900da58ca320cd9f22020a1c7e58ff90ef6443a2fbc29d04b217341948ab1058e20149be8e5324c24944a4c98b10422002c37995473102072c7aa8f771f1228fc1408f52852f06449a1425982e201d612c8075052e1734930829d00160e1c168838315621abc07e937d23960aea14bc297105913d62e6829d05d318b4a3f40759ca201d20bbc531259205da03ac32900ea40b212cce5100ea0964194902c84b3173414e9261006e13d4772937d063a198416398b1105a003492882e906560ca427784ad04b251f4379838f068e62040e5901f247a28ec39996ea89eb0a74c58882d24a2173419484f50396212455844f586520c7417484f50b9a494414e92610016003401b882d0bee1902424c2c726fa620452182110de5190655882590cc229e480f45f7b16211248118ab10d5e096491b941b0cc20e3c37983473102072c51b44f5a5ee01d419494992059102e8ee82952cf90ba6174898705d21aa42e383870706394c14e882d081649c4772937d0de5102e35495d31a261bca174c075065240b4b5880750652117481640c582164624a084075865201d40628e511f5901d627a8e5108160ba403a832b065213bc18e83050bee17e6a3b969d051e48a22fbc77b15ee401424781e3255a40a40ce92770a62160a27ac329063a3944806440b86560ca4277831d1ca2102c35f900c88170ca47289025065203147288075065613bc174831d201a0c142df877b0c7a53fc3118653121e2404375872f0816086443a91990baa401413b83dd2056176c80043dd8b8e5c6a062d423236e3b34017832b065213bc174877b00ea16fc18e8305109214fc80682190d7e13d414a80851e86477406282c70b4e06747138393238a0f74577895b17e2223c32085f889eb1afc3bd85bf060a409480288cd072a13d494d8909124a17dcb3a484990920cac19484ef05d21dec03a831d060a23fc57bd00510ea403247fc02f063a0a548ee94a7179a169c91c8e2690eb1dec2df86252d72242427ac85510e21afc27a484986563b3419482e900ea508c31e879f09de1deca62829b17991b76017829b2595181e14a86390dba389a26bc10b24020a6c8c742e9865208c6728901e80eb0ca447f8075190e407a03ac8ff04fe0cac19484ef063a0c141439205316209dc8008fad201a181cbda91b30d7e0a8c81585a70b52) (ReplayFast.packedGroup 6 0x2d3e056924a829702b40a54b4d815a431a586c0ad2f392c06056933a95ff02b46b14af7815a522227bc0ad09ed29e6056901c94d302b4bc04a65815a6252530c0ad30e5295e0568d6c8c6302b43184a49815a5dfa521c0ad176528f60569692946f02b47474a33815a612a4c3c0ad1fc52616056989092e302b4c41495f815a605a4adc0ad2691244e05697a2921f02b49074745815a1d1247fc0ad2f3d23e60568f1e91ef02b4ada48e7815a527a00bc0ad002d23360568eca911f02b47614883815a3b0243bc0ad17dd1a7e056869e90eb02b47574873815a3a6a29dc0ad0a7521c60568e9490bb02b473f44d3815a134a42ac0ad1ced212e0568e58909302b47254847815a3892421c0ad1c451f1e05687c68f7302b43dc4597815a165a2cac0ad0b2920b605691d68a1302b4284411d815a0472211c0ad084507d605681f4904727e428c850f1bd120860c696a6901f0b7436d812f092d1ff6b1f800123991fde05695451cb11f3e0568bb300324f423e6c3bb04611f262498b09192e273a3e1c12724d11df611b82d08eef081c33880d11f625cba378d4452eb908ee2f7823a8ddb33541e18cbf14491b76186830f09dd1b46317948a8c834804acc460787a217e609a82308bef1b6c24b45b9815a083c05d91d68a971be438085b68a7b0b8cb2f4535826a04dc64642f5801e0bd4c15451d8b72121a276c28723ed13960008edb044d13260f484a30a95125e0008330890f000496b4419a19a11347c4440b8dda2d2a1f6c00107190fa607d806e8757012c0374329815a5ffa18ec2c7060f2ddc494427d8ba6520212cc4a10965091614e81d100dd07c615b92f283c70b4410882d48043008484482811ff5074600092ec82fb397c7b98a3e82db351c6b286471ac104661f39744822b1a94ae041138bb6210a07dc001241503ae1078388815b03ac0568419022903ae01b8114815b1f2408a845303e2140422e845f04fa02b4a1594151dbe38a41258b8a815b0fb41f480a780020e22044c1e9031e0c1a035d403317901763c587910f4101662f38f86809700040a6403b8002484201cc01d0002440405680fb007600e4025827f05365b2483f8edd0f860e247cc8333067e078c82b404b807600e40c680ad2d9203ec000920b0446558c76e8b751db60c2a01cc0ad20fe435c000804b24163fac1408038809709fc8a48039815a41fc86b83590002007407d803b0232012c85191ab00d601741cc910521ee1af4816811309ca067410b910100f2008c8c382591042208c01c913f118e203c26480a701d203342098f9900b203ac18e888315fd01762728c6480970464056907f21ae00041ca895f1602022413f90d7015a41fc07d902d2292012c7cc806100ba4292025c0fb205a044486b80ad20fe0e5401d819d1de23eec88283f10d7e012a044d20b17020a047f5403b8112046401d406b800201aa08cc0fb205a435c000830d1466428c035cea3001e530a01dc06b1f32022400090d7015a41fc07d83ab003a44041948a57144200ec1ca824b2146415c15f824480d7022400090d7015a41fc07d83ab205a085c08a8ef100523eec51982c908020a6c035890524023b2c8a495c90da200e40cd802302da14d412c40898002435c056907f01f60eac8168217022a52440448ef100523eec8828a3302320af442682c90596100414d806b1d964524ae486d1007205f4011816d14c229245348a6503a215343bb92a70a3a4f02044c0fb01110eae9058feb0da2121a194c29b0da10c76199833f2d9d0466a6c84e481f700040a3831d0002479ca49915504fe47ec01980ad20fe085c86b819d01f6428cb648395065207047f595c91602257c35f934d21ee0464771804b10ee0fc47dd8f99003e01743fe4329a1ae43f43cf877d18d503ee00091e70b52455413f8033015a41fc08a801d22023a2c76d912d031a415c199834101f50c7600091e7292616a48aa827f006602b483f90d7022a0074880830f21463a2c76d912d20ae0ccc1a0964f031a03ee0f18f9901f608ce7dd84011d95078e1c982331096211c456913d242643bc84c8497093e51c487340ad80020a3c8f2915501133e640b8902c803b00049088e67011201f400e81cb015a05b687e90d7220a1e7c519877d14d102b600092111cce053403e801d0396435c08a92c11f32078c04492970016171c3a3838b2dee02b4851830d007728840308984803b0004908811502da00040a6828f0002484403e90d7146644147338feb03c6022494b801d001e002c960907f2b9200ec85184eb027900ee83f821721ae28cc7cc946b20ae00eca938259a1ee13940e8c40d02263a4a056c001252e003c1a185c7029a0a3c3a380ad29860744b7b95c322e248b43aa81e90981078e000807d242240b20b6c6b502d90226000921100fa0224816416d8b8e00043a392850f9a0fcc58a40ad86861b340e887910f16108c33c97ba8113000473392c10112068c0b88f588113000496081711f19018e0318067134501d63bd82830159008614182871f8900160b6816924bd000612c85f7000a00047288f98800339440028f890a7a00142fb8075060a0ca42fc85bf0ef600047288f5303460a1c32081e309da3ddc7ca88912b4a00847c8400180ea17e429e80050002067472886431eee23e443986dd1f2100062fc877b0652)) (q (ReplayFast.packedGroup 6 0x49749ea4b45a1f606dc0838359053a3dbc5e796ef16f607bc5a24bcf858e2574aee864706fe60fa5bdd6ef2d965d8c5a9c32323cd2d16147820d06b216a410e85d11e2a5b8ca4a938f14d12be61bc8d42959f37045344a6d86f229b254bc2c706f2334229fc53f2201295e71f86fd2dda56ca528ccbd0e0d26eeb168c7318ca0edc65447a3ae5e552424e4635a1fe123c88243b3876611342258f9687672d1487242d785462a5a0d8c1b1076606c431a89bb05ae2be41b9836717f6302439088752f310b5e24c82d50c6a26ec3d18c3d03620d6432e82d68f471e8c0d849bb8c6a1fb40d883591552310c31a8a5115f20dcc1b38bfb18123cf46088c3d26ce0b7435647a397f60dcc57c43b398360de457c41b1987a06c416bc51f184906c66148c3d0c6a0b5c60d87ed093226ec0d88a512c9a083c5fd83b3188654a41c28e5515f2302461d806102aa154452b8c3f05962dec051913701e21e8c40c887f06720b7416f91c51821295e61e863505ae306c3f6820f09320ecc6218e5518761544a948385181205544dd8af900c24a8c6b789310a1a034404a812f187230c4bb18932876730f424c89bb040218d43ea85690b3623b4477882922662be403091390a1a47b407a8095187230c40eb893302f604bcbb141b1987a0b5c60d8635093226ec2b580a103622fec1d98c430faa44e457c43b3870e331c309865d05a906c624c89bb187a0b5c60d81b114ae53c20d8c499137615ac10088172266474447781b123fa2dec1658c3e85af30f4567849913760ecc28f8b7b0fc60b5c61880d1263a30a216bcc2509320fc425582d6959f30f428f8c250c6a0a742868c39159e310c3f295ad2c921e72567c3b32ec230a21d9c499137618d4567889f11e20ecc5fd959d078a0f1c1e48b7b14a2310c0c6829d0fca47143b380e326ae52848e3934f187a1b34ac88eab0e8a15347ee867b251639321d9c63516a62dec1e683b31886304461e86fd0ece5924c274b53987a2f3c61f8acf113e23c424c89bb040218d4945854d053a22245a94bcf893226ec5e78c3d0a3e30942558c3101a2590c57c4bcf8fc630f2567d1ad1879295e0308af88c6b310461e4499952e1264612851f1879126654b8499187a2b3c1f88a57071218d41bc8d3516bf39448554499952e12649b5937530fa30f224cca57159e0b1c54b863506f230fcb74889f118630f44a2850d0a9a30e4b0182a726ea38b48c28c3108425644338849908ce4b9a52bca97187a2b3c1638a970c6a0de461f96e9113e23c41018a5716a7310cbab8c2894af2a5c6208a970a3e309452b987c952f0afc3144797ad462b0231ac629057e2be2314cacf152e18a45ae863516c61e5c1e283cb07662c245168b230ece32bc40294a51d891e5e5ae8203058e2d7c28f8b3f168e5d4c2568b528c6b2d741638b5f079a1924b928b530a3e12b459f4629952e2b3c5e78797040618a431a8dfd079a192425696251ba118d63148acf152e2f3c3cb8d8d040612b46c883cd2c5e18d26c8d3172e4a60346d24d8d858e363231ac2c706f23634ae546299b222b3c54b8bcf0f2e080c08586290c9618d41bc84ad0406572c3388dcf0a1a374231ac7e50e3e56b4037842306b218d2314cd910fca2b3c5e7810b058e0fc46d883792f861534696806f1bca1c7cad686289b232b3c54b8bcf0f2e080c16383f116c240bc44e891d095a375433892b92b7e36d26c6c64b29d91e5e1638acf06f22f3c0858df9128a53a4726854d00de1c7c6c68e011bca56b43f286298f2e18a46dc4d8d858e5df46d94bcf858e2f3c6c2cdf91973147c6c84bcf959e080c1bc82c7159e1c4c44e891d152e0fc45e78c251b1e32e46c98d850ce25c344fc8e390bea1c7c6ca8de51b7132e66c78713113e23c43438cb91b2a35f48fe977b0a9a15ac6c6955113f22a740c79395258e460438f87e50a7532e6bab8d7c979f2b3c389889d123a2a5c28f901b2bad2a5e56795231bea2b9c1638bdb0fc232e444f88f104060de45ec8a971c3e2f7a54bc2c7095a2f645ed8bcf2e1a17d454b4df5858e2f6c3f08ae71972227c47882031bea2f7c5ec8e1faeae2f126fad4fd1bcb1bf49574dc99b920f141e68ca89b932f7c1e48b869b530dbc1b18c56954f14d45534d35959e2fecace836f078e0f244a28a51188615341068e6c959f084469a8c1b18e60afc5d78acf151e051c7a28d9f87a208c2567cd5f057e367c6ad82c71ac22ebc06c8d470c96042c102820d095a01bc6a983890ce2059495b81f5031e2b3a6cfc51f1a7534d61088d35183535b632492b69ac735946af8205298e351a69ac2bf19eb042c671c00100dd057e38f868723fe10c4889815f0a765aaa65eccbd0fce0ca2670c6b50e8e18722f9d3530be6325a669d109206613ba1cdd1a7073605fc55f40ad859612f2044c0ad011105de056817690d302b44344c97815a400a082c0ad020908ce0568232990f02b484744f9815a13e2271c0ad09c5048e056812298c302b46304b95815a2e52635c0ad1be92c560568b148d3702b434d44fb815a13ea344c0ad0d11035605680d4956702b45594c51815a50d2046c0ad01190e9605683a488b702b422d4c49815a57a21d0c0ad074102d605680b4985f02b4bb44229815a08a25f8c0ad2e612fbe0569282976702b4b814b81815a43ca5b6c0ad2f0d) (q (ReplayFast.packedGroup 6 0x3c8c7a08e410b7a3f9c01d8ee0801339440044051891e15da004c8210892164c2c8800908c6115c7188ef7007a10a445788ab1152217c46a88b508e23bf402884dd09ce5a5c7818f072b2222447648eb727b63baa028c5910b1a149439b81711da601f473e40099e1a208422485910b1a0024718845902163bdc9fa87331156235429284eb09ce109a004c01f104216fc1d584490b2616440288ef708124fd42ec8fe7007a22bc769885f051e00047758eb727b6085c312807928da3b24215800907261ae4087830080a3208422483ab00a205e476940518e660f7c2c8858d0002014475081711e0a39f4483803311ae149426e934d1e0501468f085f100a2201c764824106660a8c23a828f1d6d11d613f862504be3baa1efc01f0b7e09fc125824d1d423b4c14780011dd63adc10b862500f20f7c77b91e126d6201c76482a30666097a1efc59108124fd42ec91bf115a20fc08786b90d7e519476443ab827a0eac9028f128757112441085930b220f7c23a83ab08ba117c7908e3d007a10a445588a90ff622d42388f2909ee15e426e84e7251a3cccc1e8f388af311742628f331fd207642478f3889ef05c474643ab9e1a118c1d5447588a6115c78643df90420f7c22984591c6211d42758e7d02f24554769447587be114c41087330892164c2c785910b1a14944689167118e11c42628efd1e06127c9fc81d91d6e123c1428f070a622f421efc82107be394477b43df8e6611242c8858d27ea22ac46a852509d6139c1ef845f0216109e73e8f07083b299492443df8bea481423241d98b1a36c209ec13d03b1074e2c9858d058e22142558da70146281209ec5cb027a112414e81d31042114c22e841d05d20f7a20ec45d08a6172c22485930b1e16442c6841d1cb63c8403d8733084e149446888d322ce249c03f84751d76168436887750dd1109e27594c91d0110762e5841d0b26164421393f5085200f471e4427915622a43fa88d5116a240c03f8427168a3afa213c5d90b7a172c2c8858d0e66149430284eb0d165324a418e7087bf16442c68f291e3a1ccc9fa88ab11aa149427594c91d05076609e8449053a164c2c885cd03b2118c22b8e311dee00f421488a9116a1a9ca4191bb053f3adc03f8efc83b3074c72b88211e1a1ccc09e829d0b1a0764772875117d628640518dc483b304f414e85930b1a0b1c25686651bb229dc6f0413d853e4bc40e98821027a163c2c68e571e0e122c273846f116e238c2bc81a91dd504f614e882103a64bc414f85cd027a13d41ef81d9062e23dc77b8e571cfa188421384dd1e06212c91d84f70e4e3854b388f0d152e3ada310c44b089a3c349e68e30884f164c2c8858d0c423adc03f88b711662354453852527ea109c3978f0d0baa49aa310c8050c5e060c3d3866683b30a741ef85cd062e0a7c09e92f1104239f45a78f0309ba131446588b500fe076475b43df8d561e4c33243178d3a54c214fd2f109ea3bf209ed2f109ea3bf441081d3053a13d497884eb027a22dc03f83171d6d04f672b829f00f6164c2c78901027a22ec23a85a11dd60c64377413d827a0c5e2e681d98d5e520a09ec85f1d6e163c3fd84cb1e063bac0d18319027a0a0451f8ec9242617340ec83930cca199c75686ab10e61cacb40429f853e39942e086a7217254c431583df0b2e05cc727429f89d60a7c79486a70b8242e4a98862b07be165c0b98ed6853f01ec78686a70b82164c2c793df217254c43ba86210c560f7c23a872f0b2e22dc7698901062e16720e9c29f020e074a3d3c58f0b1a4bac6f841d98b1e1634a9741d38d5e2d8404a863d279219943d7858f03a607643d3858d25d638449268a1496c31abc9ff86650186505c16d4b458d5e41da54bd3f522b601fa442c5930b1a12ac14e8bd29043394478c4759a4fe0af4aae444f889e1772170c2e10eb222123c2d8892e7a354205aceff016908fe23184bc816b01ac11f80b506b25b84168878512522ce468e937706b224a489a8905082639d47398e8b30922d823c2c1b706b25b8403580732c8e1d4490d973d0e421b6c6298cd5108a580479d85650faa166c4758821122a32fc3ae8785076e5e12460c3592bba467c3909646847f01ac16c8359041e47343da8ec70052442c90093092a420dfc1b38cf30a1a33e205ac45f00e601ae085820d058e041c03590fb036e0afc16480b5245e23fc11f818b031e16b446094ad233e39e42428b7a918301ac87d82bf016a08fc2d2823d0016083447f922f020e0b240db82c7095a47648cf8e79229a2dea05ad0fb00d60b240db8cd5016a17d41648a97233e191c349892111e258041029756816b43ec03582c9152e06dc66a829d1ede191c8cf406b8422041c1068b4521f60afc14e806b242261dc49b8b7b1182089c2d285a7223e02d2460c2bf041a002c01982411eca5d8c7fb85ad169901ae87d8b45057e06dc10682c706b20874460806b24ca079c171832326d12306106810721f6562c147829d168a0afc0db8c092bba2f3c608834905d60c8c0fa81cb031e15344608c1b9f4605bc81c48c1858e25742ff86011d4e12b46ab88c1296e60a2608d6c91a1e30441268f8d1efa0e547bc4c11a1be42a48424c0986b243ec0db875117f747ec9b44b7bab4a093429f4b45820e083416390fb168a0d642e38b7b16720fcc5bb821b0646) (ReplayFast.packedGroup 6 0x1a6c5f7400980120b8208cc0090231085e0048c5c800b002400241db801245aa0ecc00929b9074e00493808383002447e41bf801220f20dcc00903b5068e0048800827b002441d413180121ec2087c5090651040e081982a818b23e412140bfa92a261a054c0a91b462a8c2b98d8e81535f9cbf08d9480ff1bec14d86fd240d00b63de82c728ae030c2d2943b11ee1d5414c8f35057600b4b0f40778e9a5254390977880bf170c42485b680a3170c2f28e6a801301447248008807b490c01e85ad0bc639e402f8789084500f692185c32ca600f42db4075853a54c202fc5c90f1e1aac32f405180a201dc0048449082d014603b844900a2002402f8f07018a3c342e186b51cd23a8403a8efd021e02fa03acf070d6a00242e184491cd23a8477580751e26123c03f88df0fea02a203ac5c30c5a01d474f8743225e1e2442341058d4e5742062c07708963bdc22886611c61017e004805f1e261e5478b805f0d5e3c4a02fc0770892014402f82c7026204f47189189018a1284aaf40c5858e11248c493fb018a3bdc00481050b861ac428488470c3504f622886b51e1904c634585931dfa0c04238862322ce242435a8f0d0b763bac143865080bf01dc02f84490965043e45988a701533d5c19985e51ded017e03b80510012164c2c7858d021e03a409e8efd060201ec238862312de22ec409810b1c62007c02f964501525b1c13f8131297239f209ec49f1dee11340858e30821f01dc22484bc820b112c78640778012394408781a3095606fc08080771e2504063ca8f1680ef014472880771cfa043c082813d034612ac0df81010862002418095a10e3e014472880771cfa043c082813d034612ac0df81010b1e16340dc8df11bf215fcc3c41b980a2394403b8e7d021e041409e81a3095606fc08084310b1e16340dc851b1c2504060ce80230b1e16346df8dc30afe371c78b8db11e26137c3248f03020214c477e41bf9ca20414087805100ee072c09e41a380a201dc728810f1cfa164c2c681a31b4e16342c9858f1bba12e40e98f13091e0c0478385311e06137c6e841a380a201dc728810f020a04f42c7858d0b2637740c78b74827b39f42c9858d034604f455b41a38b1a068c09e8aac834712b425580090b1e163409e8acd13222b440518a3f053a3c4c24783010c8e3c1c25084770a6e2b543c885d112b5041608780510b2216340828acb1bb212b46dd80a1142104160878e51020a163c2c8858d1c0a37642bf84ab1b76382c78b968f1c0d04167288077020a3c1a087c5910b1a3664087858d1ca201dc73e8051154604f60d18eea821f01dc7288e7d00a2164c2c7858d021e04f46ce8d891b02363c0dcc00909be3c0c365853106023c4c2e4942d1cc25b9cb1b413d8012164c2c7858d1b3a36246c0849f094a10e41808f132aa217240b996910e8a3b4a087c077038a00242c9858f0b1a36746c49303031e1744178969e820b15340e5410188de22c49f740bf891611ba03fc58f0b1a06a43bf857c80ef47ec00440758c5a3184a2140519ca2395a01ec62b0a110026728882100a200242738f06801301d40288009027a20842c7858d1cae3c4c783877900fe3bf4043803d11be01da01ec0091cae208409e8f1300a23c1c03f8efd010e1de403a858f0b1a00f403bc57b033a00bc05f403d91ca24ac41087f5027a3c4c0288f0700fe3bf403b85930b1a00f477b849f1ba100f62c98591007a51c4214842f1e1a11242ea859f27ee1cbc63e407780ea0144004813d1042163c2c68e571e263c1c718877900ee01fc77e80872822157c77b819d0af6237c3fa8333249e3a8203fc48908d901de02882411e0d01d600481071cad014602881051cfa01d408081711c6101d641081051cfa13ac03f8075027a3c4c02880c304fe00bc32180bf1d6e3bac03b8087021e12bc3bd8319117622dc764885f1202098c2ce83930e6e40c4769410f810e021414f410580fe5624028407f904204f478985bf00a23c0c1d584c5118e249403f8e7d1dd61decaea83051d2101fe41083ab1e0613144638925027a3c4c8c68eea80eb208409e8f130b7e01442c781c11cfa3bac275877b063201d478196e5099501d641080511dd6070473e813d1e260c640ce810f052a3adc03a8ec9017602cc05c81b9037e04140958efd003601fc4f8801711663a8477b88a70665043e410813d1e263bac3bd810f05063adc1ec8050821f163c2c68be50afe2fb2028ce570013043c21383df1042085c2df80090b1e16442c68efd03b23c0c20686bd098a233c46487fb10be229c259849f1dee0ccc750805128ee25fc7028eb7274a189413085a3054650ba028c4271dfa0024410821703b23c0c259849f1dee128c1ef84c5119623840288f071192229c2c8858d0a7211e46f493a50856077c27e442b86663a842c888f903ea597c3348f0d00524f7471841d987be085c2158f07091e0762215c4271dfa0f7c2c7858d0a6237c2213c3df042e12340ec43df8012208412083df1d12586c78343df842e002409e882107be109cb0d842b1dfa14c4a2c85b30da64e4c7769551294a1602215c5930c4612342389167121213b4775442789d65ac473e43dfad620eae26e8f028667164c2c894f88603123477e424189ce208210bc13d1e26043eb588009827a0024789813d10421644229845d08be)))) (q (q (ReplayFast.packedGroup 6 0x1a1c17497aa89db084425c44e783963d541d544c58142028c51f44afadde2c421c5c14708560c86190986c820b0e2c3ca810526650e2e3ca81050ea21abc93e841a82031e5408287510d5e0404aa8434d99325ccc65941058d52041218ac1471e8a10aa082c1010f261e34423810485a70b4c87042f7846a0bda189c315062613ba01ec03d2d2a1bd49234295a7b604449ae41f1852a1192015c02b25e1046e3768a6d144901360f8811b009a45fc2f3824306920cc42f3804d0486059425781e5190507c6026965f009a07c42e184c5009a0d343a1838a89bb5dccbb1434d869a108c2f3805f0c6e28f426284dd053642f226ec8490b86179c1a68423239e1314265c21b2cb113168bf8328823745fca55806f23f645fc02692f30582171c93285e704860d343a78d13057e046c019801b266a46d485e834902ca0adc22b84b901be11ec2db949d208912be2f3804d04860d24979830522fe0adc25787bb09770c1494c44af8bce29e4528448b860a0e32244d50f08f3051c11844758ee6211a238c7d303b511be033966888db03fc447444d867e458a225d097087b4aec5b8856f16b904ae14e845900dd00ae14e8453222a48cc095802b053a3cb431586652b2a084418bd863072104ae0158ab1053a084483b84532b2a173408086f305a20a8c88a94c9229a18a4005812b2a8e25c2015c29d005601ba122c84710ee1192080c101047f042c12241d1853a0742080c29d0972040421e85cd0cc60c5c316823f1dca4e4407282d4847f1d4411f806e888b2914bfb443d8202106a181cbe717ae2f62095c49719a604acac886d709aa4b9c9ba83028877000494b443991fe063c5f8442f84123eba215ce51202904c6346886f0261109e7c2840d834e072c1d543ef841e4dba1a9c14709dd06de11685dd0f5a0cea0c4c73d147a017a0a0c1a70755039e8c584470bda0fba057c7e30faa31da03ad601280900461ac9529002201d404280af10ea1c8458840af86b200440368075010a54a468a8b10810b2f04354886680eb01d41ac81b724f901d61ac9529036e0b6a016c06d0f3d004600883590afe140c2064011815e004420683592a5206dc03a82d105b61f9c33e84230ec200b43cf80e70e020d4411b8c96805b01d43f3867d084654a432c8085046e00b48914075a6a601d4b7640af86b20622008c3592a522ce420681b706b20d4c03a8011015e28dc1a58caa815f0834a9494cf2dda109c05781cb0282404a008c2c7036e0d4c1ac9529002220143794353881a0d640db83530afe140a214c78b0f22108a1a9c20d2a52533c3cf93532aaa10a41aa83531e1e072c56f80ae88530584c0444278016004c56f9308881b0d64a94892887bf1f9c93a8075238d0f669298db4875756ec5564369859601ba1abc64926490cce0a68759209d0cae13282da86534f340374321826e04e452d430186c62c3a153c5e1058e3d5a018d6ab0d964c32012c29b24160004018829b058e009407c40318062450c8a0429f8d6a523a14ac2c70c660c04165829f052a0e3c5988321054e37b2190c301052a0a7c1658391071e0bb4bb9807f1bd90c0607d829e85e30e04716429f88a6116407c429583da1ad43f5829505e20a7c3a5832b291d0bc614a84570956200c000948e852b348402380f900020b1c02387cb0596002c07c8ea32e221fac1638df7071261fc160829485c31a94211429f8f7a1c7c628429990e6514214ac7212306182c716875f088a005458042918a32341a141c4232d22298213ac98d132a3f9450d42618df61bd4913979684535644ba6409181220b520cac135078e08c206cc211064203641c841278dca2eba06cc3210df64f1c19081270d9a1bec39f80d907120cfcb4d8261053a1f9403682831f76530c3b383ad2922108c0ca8e6124c6041c113800b06d256041d98229028e1cb2114cd7d0a0e35fa093c3210d9a1bec39f828f01b31f94093833f05a2489c06c8e2b05761d9cab98274824f0bfc093801904510a0e3a3839084c30c8490840178216119408680fd095a005c32781f4821f5abc03740eb8b86211c30c40e78ba201b436683250e1102161aa80e30ef901fe21d8437096501d614e88fa80db1bec036878900ea1954b28869e80eb01b43c487950dea1bec37e87e500ea043c3a284231c5654a4c05871d161a59c4b428caf25d6589c03f93592992072a03fd4971ab625e48948da9215501d603686fb00e901b603f8caf0ece01b41488085231e55643a2806e80db1f948e3807f238a564437e86f51fba32bc3b386fb00da449c8b29427251a5e5c33c80272ce60acc1b484b280db01fc37a818d0ece1bec5ba806d0e8a59cc33c84b880db01fc0c68b7500da1f9437e86f5269e32bc3b386fb01c603ac79598c52ca101fe03f80e301ce01ba075c73d108650dc62440e78dfa4f2a070c389046e1bca03fc0e10f1601fc8fd81ca81c31f948e380e72c4e1d1c39f86f50df61bf43a29673244e19e407582d91f760e24728820d01fa12cc534846501c221dca9240e78e7e1f948e386f50df61bf4130838901ce59cc913867901d7078c16484b881cf1bd43f291c70e7e4c3437e86fb04c203ac1c484230b2a1e2cad68439087a08441418de509fe039c4af85b92f650a0e16284ba84c34c340b28e2d230a489cac8842322220d5a120c7890f1e) (ReplayFast.packedGroup 6 0x354231acdb101d214846da8605ac9a0ba45a445a3978a32346db85a31b6636c430289fb0a424c14312cdb52c9a0eaa302d0eb1aa1168e6468d51070e1e12281c9fb23da3692031c06313e500862d180211fc10a0683382811f990d4e2818352887b1fb421e403d8d5200f22efcb7b29f5168e0108eb08a7b174419294bc8a3b10041d244a983d2078446643ef81a219c421740bb841e0fbc7df922a816702ec0598b3685d30e1c1748cc6826715b430240ab8266457c0554461a7a6226443083cb25850fa638d85a90b5e61c42ca96630cba574a1f1c47b09710e5e026853c86871c6c36c42d38016004c11a930881db0d9c076427da39e1fa43cc41318ed21db490d97591a3d022613e802905920af414d8f370cc224148c9804300821a9c243803b00020fa420085a9011220e41a1943f074a2b3c17f814305a6559c25084ef21e22a9a044c66104fa0b24353803b005210ec24385a708020fa4119851d0002464c02080431e6e0a3c14d82bd01120e34a8697ad07d61e6409842d382926122098c4b9026212a45a68634826312e4254911f29a215da044c2dd08c22dac9ba94db0e1e1ef43e2839d075202241698131072a4362098c3e320ea0e5c6228e0d142619cc0989202811311840449087171638342ff8d2b0a1a34c2044c62521b243a482c8e09150a10242ef80890b451b16660850d19851a9e13e82c9120a0a3c35397b12d8a61ac3f68a5d1d8e47340ee83ad10ba492419846a784fa0b24039845f04fa0b240398f372ee2118c8ba91028b47168c36290f88b4708642d186a70ff63fbc75c8ff08d4f420410c884110be4f6c86c427d88c2042c13e93cd09fe3cdc88187510d4e53f2370cbe3226a262a353c75121861a9c124817309de06d482882871f79118695891051e6e4184230803b221a43243a890cb0492188236bd0c90ea21882369d51d2a111b464be8ca28cf719cc24c44e58002139400597a48cb344cca78463b8aea4722315d60d29e116765ed851717d115c61ea848882031e64080879a8ac71c7ca9f433b849a092c19d43098cb20c222abd3970b3a18ea27cc4f90e6a306a27cc4ef02de3e9a1fac3f50c5510f6b28875287bf48448f280f886ef0dec2ff972d07fe1eb439d42d789f210f416b87e9041e0f7c3fe854d09f210f41bb84f90a9a49440e543df8a9a13e421e829d06ef1e7c036977085af13e421e854d06ee2d742a88b5b0eca0b5c14e80e30f3e570c3a2977085af0f7ca8182d686ef13e421e854d0ac6155c5b487652ee201b4c27433786ee18820e3c20f031e0cdc7df81c689f3555c27c857116b913e6aab8a2e886b0dbc3bb43e988063eea155d2ef29ea4ba205bc5dd26be0aaa058c7b90ece1d5433d8eaa8117042c21a80b10116042c1638e51053a162cbb894e91aa25ea42ff8ad31eda2e5c7c280011aed02c61f480b70162022ca1943e982160fa2045c1070216022c21ac06f063f00041c8408b858e1fc414e82bf26d2022c8238391063e5f62045c4ad041a042c1638929071e35446f680fd00663944334901308ca53ec9508435011651e427c44af895e2ce2367d3871f2918d631a8fec8d7b146c0d846b980c22d72358c2b526d51aae25c960309791a9e39c8620819303240ea91b905751a8e36e869f03da3f8234fc6dd062208c2186c30d09de08c4187900e861b0c34849831910710c36186904c8d3b37e46e894b51abd19f633e8f348d370a1c6c3468d878e0f1451f464386f2190a292c3bb0a491a163b7881081130774044466982c624f2333d7c90de1198e0f388688cbf0de45d1418b83ce062a32cc3130d9d195e51e8b9c81ff03fc90b41eb83d207aa208c72308211956025832885eb006417a4651800207b2159c6a3056507ce32b81f28c9f0c149d6464384065bfa0fec36f03f919062e18b148317062ca95463786b23c5217bc00105ed035606a8b748c53138431446339e962892317c1df03de29a2262c4c5136602944c9462b94fa2f2a310d09f16dd186ec288b728c0b402c9bf81d52cb623aa2f6d5552bee1ca439295928bb315a4abf43df87be0b6a2eac7d52b4511be23789c9160916663e39192837702ec2cc81bb09c517361eb81ff0ada19246b687ab2549172e0c682eb1285016e02d80cd277114d61d581470a6917263ec95e48b831fa442692670f3116e622595ee8a6b14d4215444f845a113a2d0c0ff0c81167e3ae93648b3b54f4c1c95bc860332fc1808b1e8297556c0a54593a05a13ac88245918f32162a02fc6a300bd163e38e860b24d9163608589048afb051c10684e28af700340098eed022d0b5e16b82d08af3171c42386168aef0eac0a385350461016639082eb26ee554c15f8059243515be5a583791a95157e9c182652b891036ad887e50dfa1ef42f196ba82231abc25c410582220c34749402b852600ac793842a8057157c14986af0056041427a9121025e1032082c29304fe041473d455f8526394c7e84353a90e0d4a292c17f26f1140e37086e289ff00048f244fd98d224a227bd661243d13b6c3094a0883705cc11841799f9e106c0bc8f5088374bdc7ed41bf837e21ac155412b853a13b416a84f708361724331862d0256444a27bc29d05aa13b43f484f70c5e18b4a18945a89ef0a7416a87e909ee172434244f78ea20ba627684bd080e078414e85c105aa)) (q (ReplayFast.packedGroup 6 0x14a45b1806d1caa52840328b5b0eae14aa294c6730913531c03240b1819e3a5c3ef820100c25b64997850d254633942a680b1038e33bc9d88ce686eb02ec1ba82bd16ba3a5c0d896d919d10dd6b268ca30fda02ec5ec8b5d00c20dd4036952903a251a469180650772192c14c4375ac9a328c5ec80bb16ba01846fe864907a63b1c14cc1d109fe3e32114c22916ba08a428f8b3e845302ec131806100e60dd42448229057a3a5c0d896d919ad08a605d8d8f2c9a14346c5871f0fda2eec32482291b060a62244d64d04c6621c1ba8061040258d430081b1057a147c6518bd906e6214cc5743759bfa147c6ca422999020f4c7c641fb857a06c20e9cac7026a32a20d9c98f07aa273a0adc38514de33bc1b08c5681771b8ca7487ed29de056c3128ca50a52282c05d8ac303f60dcc155806103a20e142a88ceb1c025d240aa87650e8a06ccb39882b226619720adc625194a53bc3598dff06ea1b8c2b880bb158637cc0c08529141607eca8782ab00c207441c6815b09120eec692884d057a08a40d883e7019e074c0ab91851bd5056e312815a8d6702ec5618df303021b8c3128ca529de14a450581fb2a1e0dcc1558061070a33ac0aa83e503a6033c0d882bd09120f442ce457181762b0c3128ca50ae23802353c1b10d0e108a312d4e91bf21a9c6b083870aa2380437e839f197115463538d611bf253bc2948a0b01762b0c0fd813326fe2f6c47782bd22661b940d843bf8dfa0e7a0adc59d01762b0c65283d1091102ee6fc8cb91bf21b8c0ad8dd30a52282c10094ef00c247b440a9133110e23bc2908dff1c9a0efc2cd854d1d8e593465281d1070a02ec05881c719d6349470097411be50efe3ea86251c020744359806d1e35056e371815b2c9a14846ff415b994a14a42a88bdb053a01945058201057a06c4a7780cf00c20dcc07a8819226621fc47785d50a4238046ff8e97077e33ac0ad8dea8dcb033c64e46e39ac21a9e29486a68d5315a489b46258fc61f546b095291c01154603294ef0c4a54a40e88529141637e43f480a3238e37cc2a891390fb637fc131806d0c6b52843cf8f1b30c11896a778625194a14a450580650146380436083d3051a218c40e85290d511896b268dff0a4237e22b0c06b29dd14a61088d610a5208fc03286350ac22f6c6fc977d29d20714700456189320a8c81e45298a5218d42b0859d0a520d64561823f00ca578c70086c10aea0f5c2c590dc8ac314a431282c91ac114a629482111ac114a656180652f9e37e2155c1472a1e10aa055c75b0fae080c0c083cf0ac20aac4b98529015606b2359c06d14ed1a9ea778a0b06f201943598ac31bf21a9c051977d29d22f6c70086d9853a0712359c065141602843538a0a8203074408046a99416018407846a780c20de46fc92db2359197650591ed1ba5196e52b95708c6b3584312c37929dd14b635a85f51ac214b44f486251a76147c6af4625893219cc11f8d5f00ca0814a5893891ab6539c2a6949b01622a3a296c06501d21ad42fa84bd1abe12e429684571ac203a416d82d900a6444c54784670ad6028494588eb092322f4248452d9abe35840b6949b1d6914a6155852d0a524c8a2fcc0cf2db9168e20082128a0728d43b382cc898f252424c43bf8fca1c7cad684232ce654d21cfcf0b0256528478d949480bf1acc02f436187aa17e2148c1f9040a5dd2131c1bd097907160368053098d06f635a806d0fca1abc3a5806d0739065e0a392910855032e19584f08193191c0de8262816356b4036963880cb03b47ba405b80ca351c5a38379040603b46be806712d625b405881b109320b044fd8db30c021f84b60864313aa197c41292cf2c86016c44b8da50456008c3d5866b03aa032c44384f104ae099468c92b5019204141cf40b181da35f4148850f1b5a1c7c0328d47168e0de4101806702fa36cc16389fb019e2374b6e83610f4a36dc66e822b0cb602c4b25417d8c025d7a032c2c913f60af40d880cf01da35f41658db3168e18040328673085e36c2076cb471b6208140be81c513f6018407682cb057a36cc0d885211c5e14346da8cdd1fe636b2076c3bf09fe05f41df80ed168e2f140cb81c513f60184182920b240a455476e8d1907723e221dfc0ed060a479403741c5842205f20cbc30507562a9c0a38d9e82fb2d1c07683731a8e05f41638499095a36cc6d891ad113e230c6d291b1260e337421093751a5905f65a380ed06e636c46a391ad113e2074102830513f60efc030854d0a0605f46d9864328322094696812f154e02540e2893282fb36c41028b4701da0dcc6a391ad113e20744fd806102f903b65a38c8d01da065c16482cb057a27ec6d986350362033c0308db10a424a8c6da964d0aad065e0768c8d168e351c10183791b6246b444f881d032e27ec0308503077e15342d18557095636cc32194191a5a04bca6b89328b470a744449418877f351c1018b4706f24a746d84197968e351c1bc8db1235a227c47887e3040603b414e8c8d2832065c88d8888832f5f0c2a68557032e2aaa076c0ed05a20a8c24c82db168e0a8c24c89fb00c2351c1bc82031b6246b444f881d02fb12ac28140ed978a32345a385a30fd218d416382c513f606c46d880ed19ba0e0479e970f010a269c68c83ab02fa36d41df837f1f9d03b629080ed0c4918d631a89fb2eee) (q (ReplayFast.packedGroup 6 0x55e0ea8ca716b904c60848d5c816302ec50480951abe2b040588ca3026a04063218b5c81632b0403d8d23012a357c05d8a0925c602c46fe889f106a06bc03240b1812a357c05d807b1a46282456092e3113e20d40bf97010fca1bf403293450a9a5c8cafc407b812a357c05d807b01622b040808dfd0ece529414e8bd908c20192080cac11412357c05d8c9300c902c603d80951412357c05d81011bfa04c41e68bd902ae02c40324157ad822d72058c6470fc2226c44b889d10fe475448e80b127164eacadc96c9036237443d682dd05d613c4674822b067904c603d81011bfa282404a8d5f040e02ec96f8899113a245448e800100ca15749c586471be206c498887712a761994bca90b28213191c032410180da1f943b38101294902c612b8265240606c203dc09505b2328c04a8d5f00f60f141e386d117b23004560407b821202ec04a8d5f0fc22824651836f065a227c4618897040e0f844ba89770e5e02c40ab81310d3a374433887772e524bfc0689735093a126c21285bb00f6007cb2181a328ce240c8b387f3030a11ca098c0951abe328c1b781090162055c05d87e114120cb444d8851105204c4278822b046a0b6c5ae971d00c2094c09781350bea2b040c695ab29b2250c90d844d28d504c604a832a816302c46f496030261042605d80951abe1f845048ca306de0cb444c8861016204246f4815b04ae09945ec83c50262057c3f2806523d6028c145415b816204246f480951abe328c1b79007026224cc0af843103ce058c0b383ae826302ec04a8d5f0fc22824196889f11861cbc34e8dd12e520344b9a849d0b76590c520410999d2055405d80951abe1f845048ca306de0cb444c891510c2226c43f936d02122b0435c81fc82130b748e28dfd0da204c46f8931102125392098c55d00c9042612b8bd90c920a22061d7bf243502c66c780bb012a357c3f08a09040e2d74b3789d503623744065822b0cbd02560d9815b070e02c405d80c317b20af45ae81b10ce604c4ad887ed02b60e1c05881b301862f645ae82bd036202ec33981310e9e1d4c06783e700c247340ee809515820a44c438dfd2c6a363cb0393571a4604246f48ae51c5e33a2084c75d02fe055c87a81b919d2222c08486ac82631c3c390871f19d257fc1b3844e818702540d9919d1582056c1c380b105221fb405d81310e3e208c04a81b3233a09fc0ad80bb03a637f432480c3038d074e1c383be838f155c2c586651fe904c613f95b1310e37f441b86491c2e37c499b8dd102621a9a0d9c15b070e02c404a87ed017606cc38f81c703620af41948752838f1c7c33980cf2b621d4c2fa94b3085e018451541b382b602c404a82910176071c0d88abd03660e1c15080cf0ce61f7c030932f085e4dfc2fa960b0cb637ba0e3c2bd2c16025455e81b382b60e1c05880bb260a027c0d98d6f00c2018c5b1812b229d06ce0ad80b1017615340d986fd05d21e7a0d9d3051bdd056e04a815b157a0254058815b0366051c0e381351d79071e05d81c7070a143413c8ce516b2327cb6c8af303620af45ea41c7885614341508373193d06ce0a381b282b702540a380b102b606ce5608ca3026a06cc215837316b906ce09a8359070a2d7467481552e3a08c441383d123aa21f45ec81b703f5056e058809505221fb405d815b145a018428f8a9d036606c40af8ab501a20fbc95185f50a9a3b3c0e893972b5a1e720d9c7ed0366033c3398061085e17d476741b3870a28b4b6b8a6e82b702c405d815b03625b54032415b8e3e1fb415e90b5016202540a3815b057a06cc03080bb038e521c09a809f0a3e35bc640854d2b5a04ac40d41c78856147c1b983671902315cad68261073d06ce0a38ae71ebe367c584415b812a051c0588291017606cc0fd81470fbe056c9bf8361265e2c220adc14703a632a45b1806106e638bc0ad842a836706cc98281d3195252fc11841b3970e0d845ef40b1812a02c450781c7028e4a440d98230838f28240e3850d140d071e50480bb038e26bc15e81b10ce61fb41c38095131e02c4507856d05223b3c2fa94b0838f02544c78a090162283c2e680ba816302c43b381c705d252920e3c0b1012a263c0a39291139e08c41e889af13460dcc0cb81d1070a46bc14787c2816302544c789e30c0a051c94887cd139d02560588ec703a2071404a8a09017602c415e81b10ce608142448a0e816302544d18095017659344e789af0fda3b1c74b81d10162283c1e986490532015419940b193b6273c0369469156614a44f14095841e593405d822906ea02c42958ec706b2074418180950a9a071c0168808812b018494592a31ade23b40eb809510525c740979281039613b46548bdf0ae20ee469344ed80da3c6c2764303817608a41ba80b10a561fb416a8ec706b20184107964d0eea0c0c94592a31ade23b40eb80d1012a20a4b8e812f03864a049d09763031e15c42a986491ed2057cb054553817608043f6956b0f5619ac3c0887106321d2464143038eea3b1cb26854d038e0c0c2a9864907a60a622b8c0610fbe4a2c47589150ae244dc032457197be2e7c2a8cf1100c914ae05d82012c9a1fb47638e9703a22b9c584852b16c619241e992bd274615340e38b5a8a572c2458b806d28d22acc591852980ca0ee416f864b212902c6100820f0fda0af414e81b10162) (ReplayFast.packedGroup 6 0xe1c0e8805f00624f6439783f105960a3c04a8593167a059c2378f7b1f3616fc3bd86bf0dd624b444983db09d608a20b3cb3d021f1b7441c8319201903ae62a8bf71922272c5839169191d036e51e84a11309017e2e3807d23ce1ad4b5a829d1d8e3c2c019803127b2456404a94750b16136a028c6392e3100c68fd805101b61ad401895f107e6190402f40db82be03ac22e80db236e109a028c05100622ce40288325021d0146018805f0062170c35a861702be101c2f195332752065c0f083f300a200340b3822680a300c435a83f30b8654cc02889110971065e0af90ec8313191c2b48eb4821f1ad4018815f0b860c1a06dc29d01b503ae01888b881b71ad40188e5d04825882061c6ff0a9100c635a819701b61d0c018815f239a0774061810f1d8e0b240d386db01d606bc1b3837319ee29c462c86fd2c0e33ec04a93570fa6330c0bf8188835f1d0c0af91cd03ba3b1c16486db29de0d7c51786fd2c0e2dc404a93570fa62c94bdb817f07864d92075c19701b61d0c018815f239a077c06181a70b8617d430c80eb2f161d5c0d794ef06be2c6457d8b650dfa0f94339871908e22dc20d7c36719b2143c67841978186043c01882c90a2e025208dc673019e10ba06dc7430062057c8e681df03ba030c0878ec705921cf436d80db0dfa025408d960726ae065c22b8500832f393428b98930ab262640bf87d303130f0c2cf411b8b861864bc5810081b7057c3a18031239a077c061810f0592170c06d86192f160254080c5171045036e306815f0062030c0878ec7059217d40a3809514f2065c155842b0cd613a4a59803d826e04e453140318b86107c06182d901b600c43a1860d0f7e0624b1d810f035e069c080803d233d040614e810b02be04040da81e881b7030c0878031053a0b640af85c301b607ec03695eb0a6a107c08d41fb81860b6406d81012422030c08782d9035e00c406d810102be042c14e811b03d33ee40e9d1fb0da5046e39e874302be041c256868929f504060af810b023604020dac10729f5046e0b8832f0855036e0618031034e1cf43a185c31622467c37e9607147a107c01ec10f053a0b64083893b23f65842018c1af01860b6408581a70e86170c30c80eb007a1794018876501b6332466a919f082e1064a79811b0c8e158206dc743034e030c16c81af0b8646a430c80310bca042c39e81d313f25aac9ca853b01b500c62f2810b0e7a1d0c0af84750dfa00c49048b111dd227e20d7c7430b8606bc30c80eb0ece06d477a41d382be4f6477441b58186043c14785c3035e186406182d90216043c0da821b052d06d62e181af0e8646a40d381d2835f030c16c81a7021e170c30697bf05f214240d78325224906be1d484ad0565069e061810f0e7a1d0c0af81a70c1a55043669759035e06d416c84ad03d24d5c0f389372ddd07a65218add02ba0d520dac73d02be1d0c0da958c821f057c08741b58e7a1d0c0af92f515ba01bc8e681dd26ad06be39e815f034e030c30683252a81069e0af85c31cd25b2c192815f0b8639a430c96cb0e8603ac80b87671de9030e39e815f0b86030c0d781a7256239a40378ed906aa0af40f784c0834f46dc0d341afa44e0adc4f641a781863bfc30681a702be01bc0d7829d0b861b34bac92270d0a5d0a0d7c15f00de18340d385c30e7a06bc3a1835105c60adc44190bd1092132a0d3c73d0e86057c2e18189147a0adc7b0412d857a0ca2061c2a30e86057c2e191fb236e23ec13f829d051e0afc15e81b5018657d4734861901d6610c26085e503d207bcab1869903a60e9c0968cc9095e086c37e915102361062096c74302be04040d38641025a14dc23a41d3864a2c9a0d3c1a7153d04b623a85850a4e3f3c85690b320d212343ff40c391f60a3c15f81b5057a47ec0af80c303f607bc15c81d30c1a170c28496910e86212439e88fb02be12bc192821b025a134422b80308187170c30688fb051e0afc0da82bd0e86057cb2f82b722f6002c00a850910920624061969109b207f2114cf5d1eb60e5411841fda3f646dc47d829d051e170c11381fd064a08a422e94ff233d08a61808f3b08ba137c868907b072a42720fec15f03a507ee0af85c305765c6491396070d9a18dc0e9c42b02e204020dac0731e6e4f2c01489053136581a0d7c6f5244e16520afc1af0e8e057c38393eb02cd057e0d787470b86057c384816703671ad41f9415f8e8e1b2c37c815e835f338422b87470f81061650d85211439059e2e18ded2952017c2a586f90bca17849d4984c82bf58241c6405f8b86433c9f5805f0c2d056e3c8870682833e140a04157abc65772098ce511f0504069ec8f8281634ebc26d8121101501ee058807b012a1b6416d407b80f6348c04a8d5f141237f4b15889f103a055c08080951abe282403d8d231bfa58ac44b88870eba607c10380bb276a0b74098815b0db606d424b415b82122502098c07b1a4637f404a981f1abe2824b158897110e4ed416e8101113620a405880bb026204bc0af912319b633a4bca815502b5057e691962b113224542a685508263357c504962b112e221c9da82dd113224543ae80bb039615342fb9218820304c404a8d5f141202ec09781008263328c04a8d5f141201ec6918dfd303e04c405d415bae3a2d72098d62b112e221c44f881d0eba08c40988311276a))))) (q (q (q (ReplayFast.packedGroup 6 0x34fc0338d751526352c2ba8fa0817308fc05580711aea1f4c59a80931ca2042c15f80e90172307c1238f9881d3394400090c10173191c6a540ab81260afc0558b7100e25b0444e891d112e475444f88c30126014cab48379017218f4728810b189e05f49f48da3095a378cbe28dc72556119c083824b2b4902ae02980ab145e0f3c0389569058e5a340298a2b0c3502ae03880532ad2024c05583790173572c96286710ce6180415f8c33095a309a055c07100a655a4049864706f202ac2568d8102fa0afc61640ab80e2014c32396c1112e47541bc80ab2ad2024c08583ab1b4e0f3c33892cf057e30b42ad92ab19be092c08040ab80e2014c05587d3012602e459a8a931ae617fcaa884ad1aaa352c33896150c8e15d46b489ef122e24648ea89150f0e342ca9c931123b502e60298071012602acc149569058e1c4c44e891d01724b3cae581af0c8e180c25697912d1902e6ab498290e2619c433980b9057e313205cc89d123a02ac05c95c7113a2474af685230c8e2a6a05cc4ad16aa41046d340abaad22dc46ba8e1d2e5a19c42918de3095a368a038c2c71ae20b1ca77837907f60b1c049827f01d2014c5688e1b29ee227c44a8899122a20d40558e11112e47542568ddf1b8601c4697931129224c6462540718aea53dc44c8915113e20d41e78071281e123415f822c8127014c16380930172167470d8ad107ae07e41088d710fae0ff444f8899106a21840c584ad1bbe47ac6e186c30aea2baca838e1104ae5244697418b858e02e404983fa82030e0c7c040b98126014c05c82110201059e574864916e10406523956902160b1c33291eb02ce040459a931f1a7e019c0838f5882031f841fe8b73113a1eac48e81012bae2dc4bed861a82cf55a42b78b4b1a962a6c30092c48173024c02982c7095a47ac10881072ad2291c0b3818b0ade02e41d5418b948e062c8f581ff263e071a0ffc61b2ea615d455b418b9aea378cba98dc682cf2ba45d88bd306f2588a05ccd4b2a5a369a049c2110172062c02982c72ad203542e683d726fe15b40b388eb2ea2343443080931a9a4e8c57589471ad50356ab482c701aa289c54a86490756531cbab867111de2a3448e84ad2bae2a2206ac3cd01aa4c5a05cc053042202e40ff8517158d02e616380b91af107fe108818b0a2e464425680650ad6130cba886711ab1062e0298a3f03162bbc0ff8211176d07fe1bc89450ad62f320c5c053147e4dfc47a88a125de08445708bab147e4dfc47a88a125de23bc48e81ff058e1674a638a670c8e19c4aeb8bad095a12c20b3c4cd26fe23ac8e8856d259a0a1444641019b022efc6d191bd06ad02e6163859d01720f3498b856d01ab15a41d540b9858e2b640b397211b95024e16388da81170b1c05d96770931014e0298cf480ff33541db830080d7108457a405380a6000414440538216394404580530002024c035957b2fbe0a8403f84648127022c5af405380a601ac0458e51000242aa029c0530116394405c8211057e024c11f84570896073489185812ee20a8457296ab0a6210fc8cf95ee81270b1c085808b1ca25f7c5c78418811702e407e820d058e022c04980310c3a0354915829904d62ecc15080b9012600c4163808b0c3a035414c820d2456153407e806b0202062a14cc0012d8a4e3a080c26b176604020c5c211058e14b46c28499040605f4c5040d5858e024c029808b0172035489182a701fa08447ab85e50b0212cc06f8bb305310356163810b0172086c06a818b1ead0a2e49d80648127022c000832f2665022e108809308ae5a2c04540938516014c08580b9043603f4108820d057e01f42e3828f06465b240498299853201ac15042999ab6094cc44977d076e0a5e2ac8d2285235b2c5bb4093b15a19a468b882d0b02024c298847d09f50a2e0858e5108c9045e728810b000225ea03fc0b90436084410684572d1601fc08b808b80020cbc071875101150a26071936884f3145c24c42559c1e248a129cdef0a2e6262120c51700c908b616389451896377c70d8203123e035a114c517017507f63388673264107ee1bf837d2bf907a609a83aa839b0a84b1b9770835f17f43008620834f5ac41d94035806a5daa064d7472cd62e02063c0790192031a0cbc06116a1059e163859d15b20f2c6bc412d9d5a365c17d4111b0ae13d47c240eb82163e140888f8530ae18b4039829d095647ba06dd86f06e60dbc59740ad804e38dc8c9405f81b602b415e805f1e16347a056c0db00be4ac478593d91a02017c06d8f0b0159017e06d8f0b0c2603ac16a829d0fda00c402f8ec727b25b142c881ae81d704b406dc21103a200c40cb86110c261d041c3838500be4f643f685f500960af4116848703d2069c0e680db02ce1cb40754167832e017c309803127b2059c04a41e980960744116843b001e065c308848700be4f641c28387057a00c43098f1b06b217d40f4975905fe18c40fd810f821e4eca0fdc22903f61cb458341fb8482213c42891d5123607f40fd8c5f2db2300a0fecbff193607f4955424180c20952116c3871ccd08a64eb899913a627144da89cd03f608b443292aa83fb2ffc1168c5a83f71f4c8a391c30ce22fe20f4c7ed0fee069a0d7c80b0129069e4a48094832f012c1088387070a017c01893d9032e07344a482cb0129065e13f82112562) (ReplayFast.packedGroup 6 0xb1c047806d2ad2029405580b9128a5bd42b580bb093228fc52f864b0ce64aa205cc017011e01b40278147005a084405c40ab8422005c047806d009e051c01680ab017300f406a8230815700b41b780a50422005c047806d009e00b411f8e51021602ac1bc8a20815701b41ac81470fca5c841e58a350a061e740ba8b7f1c560984af0953711010296108804f00ca029428b8e6e814b005c047806d075601940168211009e538c06a8576811f3544052802d058e023c05c894501a615ac05540b9858e386416394de811f0294aa884ad0db600b405c808f295e227448e80e10c96588c3498de10bfe2d52070c02d0fc22fac101837715d1023e05c80a52aa212b401680170422013c06a820d01fa023c5c48beb076214445d08be1238a37040b29874811f00b4108804f058e192c1e297cd011d0356346903e81730294aa884ad005a005c108823f009e2514038856b01a602e480c8a3481a708fc052802d128a01c42a69551095a08340e440b9841628fcba9852115710296016804f159101660a3842b007b00f43cb402d805a08445d88d5f00b2024e07e804f0071016616382111ae2352c325804f18f204e411f8e51205900e6019857c805b081401c80b9005a153428b805881170a1c140405980ca192c045402d847e00b405280170fca013c11f821100b215340a38f450f3a140c1184059840a02e48fe88ef123a1f7c04980a5002e1f9401c851700b261fc2fa867b0d2d02a61ad8230805b005c01680a58422539a049c211009e042c36a405984220b1c03680bb09322a3c33984c31a8d00e610897fc802f45bc108804f00720b3400b85768073005c1088ea500720b1c03298410a2e36046a58dc323d612b45b986711b4d00e608681070072005c108804f0e1a48ac2a68d03204100e602c80170422013cb9b8038811f0d3463c40598422013c5c14039af9631bc1e68c94802f49f4027814d007208fc72880170a7d00e6108804f00720d645c18107047e39442fa801722aa4abcb0e401780720844027838900b212b48bb801680b35cec25940178422013c1c482c703c603f4728810b095a119402c8017011e416c19a805080b30b1c0f18211009e17a407040399ca208fc163805923d600e202cc059012602940838e42814b084402c8d5b012651cc1068211009e03f40fa81650711024e163821111b608fc02782cd020e3f7c05280d5153101661ac804f2dea01646e483592dea0b1c24c96bf0175016616386c080a7084459c404f8002042c037805900a61bf4aa88053064a0164af186fd1ca2042c256809308ca5a2c0278929022e5dc2049c03100a501ae72881070221014e00080591ca2042c93e806b012608fc3cf80a900a63e0c85f80d32092092cbb840d39ca2042cb45846480a71534256823f043a09fc02980592bc655a416385f507e6185c06981071ca20b1ca7d960f099e4b3c4a281fc81a711fc29889e51bd902a602c8093047e1e7c2a684ad24fa087403580532bc655a472889290536055c0548457063a4dd41918f4c81530b1c4ae982923fa23a445f8e51021602a406990f116f6035e39a862081a7119c15f81fb0c42355c06b97a6815347f447488bf1ca214fc23382bf296207ec61b4093a4fa5544035c05907d2103403540719ca2041c3d4406b980a016602980a900b2084403880e901260afc5189569143e19cca6383aa80b302a403582111676014c02c8a2501a5016608080a9042201ac59d8071012601644a2856b16a101661ac805919a901ae038856d11e601c49bf88ef123a23a446c88bf042203a43ef80a9012639440858113095a2cb4595867108d2191c3478b33099a17d458f931100d61192089c0a904222ca428f8070820302a484f807081a702a4038805314564c5a054c093057e01c402980e90152034c1088101128a148456941018fbe55a4bb3859b11de24740808521184219cca638d4e820335ec2e48c2281a701c4049805305920de4bb3805300e203a4054809305920de4ab4827f1f860dfcbd38d7b020205f468740a981520de40548053042255a40748071022619cc0c580d3298e341408083aa81a719cc1ac95690fbe335454c8d110e42147c0bf8af9095a3564bb380d3042e166a0c5c11301520d6410880e900e2024c13f805303163354390958705d6086cc15418baad25d9c0bec673298e0e4c3ef859b296223a412491d511b2428495582a903aa095c49a949125c23522089c0a906b2014c108956901d201c45278c2306ce301c0808c0f2a263074282849882034dfc475891523a215b41e184cd0eba05fc9b3926f243219144f082e6815301c40748101128a02a42568053042255a40898c2318322d0460b411380e203a408089450fbe014c10895690b3623bc48e88e9117e475405484ad047e11243978e510216470c083817d0bf619cca6397a11ab2119c2ad92ab022656920becd450ab64aac665822b070657ea080c0530aad02a602982112ad203a4038818b01520404289817d09310406080856d0ace35920c5c07101d21f7c02982112ad2166c477891d128a06bc0c58d42835f2e9c13c418baad2251428f8c150ce6531c54d41018a3e2a22074c07101730b1c11440ab8a422b5a038c21100a6042c163807101562cd45498d75017212b46a58d3f0c8e15d4300806701d25be42c58f9e81d3)) (q (ReplayFast.packedGroup 6 0x27d4030820302ae0d641c18da1288e5c54078c89f019e207461380f1014605920abc11702ae1f740088b4313ea590c0678c270582347a0b2c2c1177d056e55194f11b01055e0ab8117053e36820abc7210e56366a08bc1572736045c4fc4157aaa21c840ab8359053d055e8f889450aca5df47ba414d8fd61d4c535860f0c161a84b488508822f06f435a871f1b72523c35283590e8a25143b295772c62153c5504053828e014a089c39101c5043600884bc8217004425b4107875a0e9c192949482031a0c13940fda1aa03b401d90b081db106ca4290d481d7004420e40e982e208c206ac7d903b50216b7080d5058e4804a378085096a1abc255845f01d253ec075917709021534532802b0a625c5cc4740e99aa2038635b84b508c63b3cc4440d39b8a034c4ff4085810a1ad435286b72dc203a206ac0d501c60b2c25a8085058e015423180fd0202038426782c101da373450093712db903b63e8852101da27fa070c101010a12d423180fd08be035407182cb058e015490082c1155e038408384830b4e4b5a083c6af29f63e3cba78af68203021425a846330d103f616586a50d6e03a659c8b11243638aa06ac4ab096903061048cb523d90216b7080d505a20b1c25a80e92402241479b91352dc2021449486af09560354014867d08be03048bb94ea81db5cd46d340e99bda021606a96e1058e1abc3f58085096a184c2558ecf004a117c3a886db108a582c1298d5b311203a41e69099087d03a61298d5b311219341e6976112821d7414b40d581aa0366163924e81ab12d416384130956010c14d82c10cc20a3c48280e301aa087401496e10d5e03643f58ecf1ca25bbc2c796190ea24f1409291fb08ce03a4b8b929281d3198405a81cc81b30b1c02a80d901c202d45c540e1942656dc12a85f91889036616392010d5e0b94b3291f30a02104449487bd271a117c24085310222354206ac463096902964ce80a481a7566cb8a40b99046147c4fc40ab8cee4c3a054d491271e161a052c99f262e269202ec05d25e9024e0ad808fa57e31aa035c3e7037d00e601c806e807b61240324039858e5b8492440198032003479a826705b5005e16c8011807a00e400b801117f5013eacb8780807b00f40278211002201ac4a88199007200c4083823f1ca2042c0478aa507665c1c25985871911023e0838011042208fc0278e51095a01c4a06970680d700e4728810b23f63912029c321046100f601c8031002e0afc08680fd002208440278e51021607d401e968b0cc611941d98aa503a500f608680fd03ea00e40188017020e0044108823f009e3944085828f0ba247ec113800d00d60594047805312a255ecbf88a290da612b41c88a330079023e1d383ad0e0a0d0490d406b802e043407e828f00720044108804f1ca20e24c3a8b11074e2544855403d887e577a01cc04f01fa00e4728803d1016041c0089610807b043408380110422013c16380bb0932036c339808f040601ac01e92ce80d726ec9409400807b005c108804f01b601ac8ca803c80d7023c108804f01b601ac01e408f858e02ec24c8673002208446b1406b8bea0b1c05d84990ce6084402780db0022394408583f9295e227c461806b095a119407684210c8e4c1c6eb406b8bea01ac00b82bf021a03f40088211009e394408582c7228a1d441c48e2d1492134c2d7818f12260ecca31406b80d6043408394610d2a00442c0406b842239444a4804f01b60044a00803c80b716bc2f394ba80a72544118403d809e051c00882110462155c02d4011802e013c02996f700a6004439f87e5047e3944085803d147a1054035879d0eca3a74751406b8f1610a41228258807b0044036804f028e014c06c8359042201ac2a6803d011e08c42c1969d147500f601e89451e8901ae008806d009e1f94108823f1ca21e743b38107127628ec2bb405b807a228c7a24053809e08440298b39002e038c108804f00b20c5402d89450a9a01aa02dc04f0a69014e008801701c608440278e510216041c07e810d057e00c4795802d828e1bd43f287210e3e2c448d28a490856016418a97170542251455e81a505e5004611f802d002229ec016804f00a500b6016805b095a08fcc0e87e52aa1016e0498017042208fc027805b0f3e54d42a69479062e038c4a2831480e311fc24085a72345016e049801700e2145c02d40718422013c052823f0722005c9ad87e50126394408380fd021a0afc03889452a6a5d241d28bf500724b92052c23f1ca206d4108801701c6024c11f879f14f615344a284ce8127013c01680590422013c016823f07224d6c79f803d08f1023e11f8e51020e53fa016c017047e013c07181c52ded005e8b780931aa245bc0498241002e023c11f802d0a9a1e7a016d16f005a024c1638dc32dd2225c443889f112a013c6478bc9078a005c3f2808f047e39440529469020e03f468d80a92c721d5c3b281cf1b7e3f4c0c38257097e00ac8aa8628815315fc0328dbf0272141c9bd8dbb19be059405440a5a2de00b404982c71b865ba444f8835009e323c5e483c5002e1f94047823f075604d4b6897491b7d024e0478017047e1e7c05280931ca2042c055842b02e23e0a055c08f002e08440278e51058e0e241c881e30fca1c841518177098d0296049823f1ca2042c083872c811f00b400b8211009e) (q (ReplayFast.packedGroup 6 0xb60de81950f161d1403786fb0fca108cb28871f0e3a142402981350f2a1bf4036858308ee07cc085867f0a8a1324229843303ba064c8e6802f0059042e9e28b95001e042a0cac6fb0f161f9421196510e3e014c0368459037a160c33f858d2789042e2c1857705d211dc21f40538f16042cb398509082e04d437e806d00a64ac4abd415986de251209dcc9d29dd04d637a86fb026a19e473081bc826b1e2c09386fd00da1f9421187450e3e051c0ac842b03ca04ec09a41598f161f94211871f1c56049c37d86fd00da079409a83d10776582c13682a106ba1b1209ac5173125049e37d86fd00da1f940ca813506e2056417c8229151e34241e8826d024d0be617c854d026a1f940ac86fd032a1d14715806d05fa0c54451805885f3065409a83a9072508a61d8826d0d19056637d86f51cc20ebc09a87e520ba065437a86fb244e19e405d81b11cc219ac036872f0eea0564114956900f64c5c18e881f2daa23143ef94b321164adc8e98d5325a612742dd932f0c46519c4858652845305640ca86f50df619e405d8e6100da08a45478ab505f2081c3f083fd25fe227c46192d3091a01920acc6f50df619e405d8e6106e20654036815904522a3c55a843500c905660ca86f50df6489c33c80bb03621bf41b8806d078e0f444b38d0912d2082c0ac807a86e304d40ca86f50df61bf403687e514be31cc1b883cb076a2e1c632826d1cc20ebc3ce854d073509b6715842307d609b4b28439b994625944b18297244e19e40d880bb02b305648454371832a1bf46398297026a1f940ea8ca320ba4a7a09ac6fd026a328c0ca86fd026a31cc0368a5f0ece31941da876519420a5c2aa929e826b1d9c0ca86fd00da04d41d88d08826b0654036813511161d941b8820b1abe2a4454791c900c90dc60ca806d026a221c44b956925b236bc1fb4135826a065601c8094826b1d9c37e806d026a051c1b841358dfa01b40a387650ece1d5c1d88231026a0fc41cd82dd032a1bec8e7806d157a29bcbad95ad2fa104d609a8a7e87630ec41e38a7e87e314949bd8abe83c30f7c0f1414b83c2052a13ec1d504f90fbe0958f1a86db0db4a2a43e98db61a7a1f2c6af300d08660ea881a803b074400e410584320412004c71500110c1e183817687c7000485a43e183aa60721edd05320d90f3e7238dec878b3f5c34043bfade23d82170c6b705c10ee6acd96dc876f1144ad240c98192151a1d7c12b0d5e042a1d4c6af053a05da1d1d0711fb10e7e1a683ab1796027c0fd41d58d5e0434095c6af1e2e0a7435781d1025605da0d5c1ab03aa4e121cec22b09e10e5638f952087271f943ce43839f3a117c29f43778d921dbc2db413d87ce033c09e4375ab8617ca1b8cf451a1208c21b6c06d257d05f608b838c802300440be40d38022034a052c011014900660088018830b00440c2436180220f8a1adc01109510256008809480f7004403d40cb8022032a1abc0110b45098e008826286a30044355414b8022052a1a6c01109890d06008951482570044095433d8022532a048c01101210cd6008840a81030044040433380226292031c01100c50cb600887c886570044543432980221f3a190c011098108ce0088232863b00448ae430b80220c2a18bc0111e610c4600890ae860f0044b0943038022347a180c011131109d6008827485ff004469442f980225a1a178c01113410ba60088eb285cf004494742db80221f2a16cc01113050b5600889f6859b004422a42c9802227f2163c011133502f600880bc857f004498042b980225bf2159c01108850aae008958e855300444ec42a78022535214fc01124ad0a6600885b08427004410942978022273a144c01113ad0a1e00889c6850300444e842798022265a139c011133d09ae00889b084c300444db42598022270a12ac0111379091600889aa847f00444dc422d802227d2114c011131d085e00889a284230044507420d80222832105c01113d107fe0088a1683fb00444ff41fb802228020fcc01113a5076e00889a483a700444e041cf802226a20e6c01113bd07260088990838f00444ee41c5802226fa0dfc01113d506f600884b8836b00444d641af8022280a0d2d69b088d066607e824d02e9062e1f9818a831f08740c5cfd51625061e89a8a4909aa16cc2d4906c83074f647c4417d851e599a0bbc01105b505d67288f8882cb1b3c273415b91f601bc04286af207500e601c82cb11f500e616586af109a1f9c163803902b6573424b839d02ca01bc014890524023cdc984885c82cb00040adc2cb058a1abc42697c70ec21d8c9eb83df071a0bc46f640398596455401c415786da0dc43104073802201ccb5880f8822f045c00880f106b2347a08bc2cb02ad03c6078815b0596045a0adc15b01e200440b28b2913ce34fc5d480610a4235040de8d430faa1aa469c416582ca056cb708d9b230a1fbc16286a505e25db4b3c959082cb056c1c296e082b7055c16581572aa20e1401287ef0022056c221802b058a1a947158e3307461ab20adc1572aa20e140088073004a060c7a7415781e2045eae78d3e81e300441f8811702ae0d64078956d168627d4551806102b644cc44e83f707fe0f1c76a8383190903c608b8d81022e2d0c00889f500c2080c0ab835907e205941c88c85037a368cb6e80f1277d059608b8b430022) (ReplayFast.packedGroup 6 0xb2c7318ea92cfe2f1a03cc03d004601e4165985f177101e6012835900f203c41c440798046610201ec6b70d4a009401d802304fe455475482230b520884007803d071a01944058949309221c49ba84f300f100f635a967f007901ceb30842880471a9401186b700bb212404780372cb1008e0398023004a00ec02e86af0d6a029c95881270109029e0129711063d02160ca802480e7008c012803b0d5e017435b840105961ff427f872c80732f0c1e98c8a80570c943564025999a021401c92b10956118c02a8025058200ac0368073026a230405381fd0772371a053c0b9075501ce042802b075600e4036802505824ac4255805500e6029c06980b9928a5c1413a80c11b55029e01c802b11824ac2039c039005601b401282c1256212ac22c808500aa01cc055836526ea029c1bd850a81570154001407380da01cc4a280d280e701b41b28b9926ea17b451d850b262e01ca015c0250582021401c92b109561164231845f00aa017401186af29f60e0c49d80b90e720b3449498290c424dd46ed97a7049202acadb4025804a00ac79b80d8805700e495884ab00aa008c460802a804b00e416882af004a0366958846308be021402a805d00461abc49d80e1017304d42c5402580724ac42558463010a0154011806d0756009406c83cb1f9e02e447d95db073d009612b80b9010a0eac01c92b108c6008c345836517324ddc0ad8667004a465c07681f104923ed2070c0230d5e53ec1c187390c420d341248fb6805700ac06c40a787b20eaa039c37b1b8900e603980391aa101ce070803980724ac422f808500ba008c35796c280bb029c02e84ab00e5029e000805d093e0d6425580a701f22ef408b82c515c60acc0a0851f04d62df45c98201021505065df824517222de4102810b82aa033c08580f4822f029c02e84ab093e03e45de838881f3017435a849f09564ac407c81a7022d03e6165838881b32f2403681b501822f0a038d8590721017602e80012fa60b2c02e800100e2036400684830eda557c1c883890fd6165c519987e81b3017400097d31d464a5c165839107121facc3f405d80ba120442d8ccc815f0794bd4405d9ca203e402a800302f20b2c8bb94910d5e0b0435a81410d6e1a94958845925ee0214014805508ce01740a68e730ba2212406c93c306ca02bc0be837481b30364077ce75232502bead383650552454c05780ee829b021435797492bb62b4c2c590d280bb4bdc04280230d5e28ec02e97491d0e0e8c2c5873915b501760428a3b005201542338e73114a17440a6876507ca01740be825d20da39d423e801a82fb1534154915329e202842488816829b02143194141a5ee021401186af029a1c843a88135278647ec2c585570282106c51d8a252f52092482a4179a40a085407c40a7814e05f413f920501f202e635a8ef30ea1029e05380b902fa064c011802b04fe1abc0ad81f31de6021401081f102f21cdc222419382fa09fc1ef417d8172029c13f80230d5e481427f80010096088c11085a7001a120c255849f09465f5c08b955d061502e6053827f00461abc35a8193240a13fc0008ea9044608842d3800d090612ac24f97d702fa59fc05c419384fe48140c984ab03c20856a4085a710b6120a0f0c27f058a07840f9c27f19c5029e13f9755058a45dc255827f245251dc3b895e127f25d5435b86b503e608543a2987f014d0856aba838e83e74ac47bf41f184fe0bc41bf839e832b045c1c44193a56203e2073c56b0c5500964ac81f280470094011802510b640d48c740258d6a0092054c85d07022152040c6c723090096699802507da064c16287ef1a66009405481f10702045c1d986a50596100416d819501ce02041d24195894e0e94b414193815207c40128d33071e0f3c25940e7afa24a22054c03b1a6501e629982e08083039c403403f80be005a011c0850b41000e09884d7048204c4958812b2182116485b84091fa23cdc8248215007e000c020906b00f247ec73990ab085642340118294808316d4001cfd1256204ac8608463217e430c3a88733000600a4147885b044a0e7c2d3808504f60fd4426817680074ac423190bf21861ccc3a88f371fa204ac22c90b70052464c42d858d0082000c188839e8007430c39990c10326000c05490ba8327430c86090ab0ef6064c6e640a9a9f604449fd8531272612042d685a70b6612ac008822709b251640ca827d066202a47564263a9525482120d2f7026108a697b85d3251a1b4a0f9cbc9179a06d44ab8675173506de0db810c83cb1b3c1268110836f4ac41b44195870238841a882c53159064e01b8d50826b00b43a84127876e14fa085c819102a21fc8ea81b680db09046a54053824e31c40858c6f00a60bfc63c8569026a31ec323804f0db60a1c75a85f500da143463a87512c060e2209ac12718e212ac036412798de0a1c1008c79026a31fc2ea88ef2266034409380f4826b00dc085412780c22c0a085cc790a42124a036cc6d0a3e31e2029cc7f006f00b401b812b0c6900de01682630fca0f82016c6fb0dfa089c0198037001e00b409387e503aa1e74a108978805b1bd437d86fd0f1600b433c874527963332016c053005a01b42318ef118d101b637a86fb005a489c09a86fd00da042c0af80fd02ea005c0a38b6b046217ac7af824b0076412a085c03118d1)))) (q (q (ReplayFast.packedGroup 6 0x125201cc0030fbe09fc2e686490172082408b811d25164af4ab58eb5009e23b447588ef26aa0f043d686710cde19b42de882910fe22f448e80390146125201cc3ab12c22fdc6318039041e03945838dc12bda053c2498ec71d2e0d6462a971d10f20ce208ec7752e6d045e001877500a60f34bb0967a8173000c28b82968097145414b4003800603e40018b8900960d6409a8281022e32dc05c8b0b1d8e298c120914b07ae047205cc0b900950476324881710c20a32001c003196e045e0928b0a8007000c08b8a63191e04d4140861f0239049602580372dc5000e02583590005045e02583591d8e02e6b718b0a8097024408b81350502075458581ed017209fc07c92af009608840068125092617fc07e81450c9204cc220414584fe012c0308fa2824b02e49088b0b012204d414081d5006e32dc32480611f3102e609a82811616045c5c480b9024a014c103972f2b96226c3388851193200441158061049d02e65c4813505022c2c08b828f024a014c00b972f11362274428891d028a124c01b80b9191d051609a8b0b0bfe4ae4128839d1931049609a8125050104ce2e08cb6824b0af45fe80cf2db2329c62c881d070a24842e48492822f045c098828100c22c2a08ec2bd17f9045e08b80252aa1045e02c8ec70007000c02940ff804a04c2001c281161660cc030800281df3b9c42e404983de01241aa40ed857a0452075c1d102560c0a06ec11d028902d602f88b8815700940b88130812300949584085894a560202ad453201100a6339973e804b009402a8ef10155009602a8ef1010a00940148f3701dd009601285210e5e0dfc8b640859ce60152012c0551ce6021402a8ef10052229406e8f372e3e0094808862119da145cc22408986ce0242012c0551de2021406e82bd1e6e009476380b50c4100962c58024808b0d9c0e340258052015477885d1010a0a6c8fd88a501ba00c479b971f0cc2216c012828f262604ac0758045087a022409240458c420dacc228205008a23ac8e8836702e633149378a7281d700a402a85d123f60374330885b25ee03ac3818dec81d70e5404a962712f10096095854d039603b4235854d15a61bdc21e921b072a022401240dd80aa02140148ef106b622942e88f37051e005c01881e32e320f6c27e408988ee029a042cef300ab021406e84ff00aa4f3409590c9015a03fc04483a30d36576a02ac0eb010a13fc9e6875125ee015408b86211e6e02b40018717049249ca08bc08501bb13fc01482250b4e3cdc42d858d232603e407b80dd0622010c107927881d7021427f93cd0ea200a4095805517ba03dc07c94810b4e03ac554820f0f6e166479b927a81d737ec10680bb158a0cf40998d6f1c0615346568de6811310ac39b84ee810b00a40e2835b01123cdc04280952f62078a042c02910b619840e28f37051e03ac0428331170a045a042c85b0cc23cdc0758029038a02241478085287e37b2042c0bb0612021414b8c57161207c4b6c84f103610716044828f00023cdc7dd8095071a5a6c04a8dec811303ac97b80291016252404484870b5216349f8823281130a3c07592f712925364014812b01123cdc42d8d3d0109022697b8b3d00aa000c18989492276125c960986b0e2e124c044912a81d70a6c0148f37051e198442d858d01d602b474291232232000410e81c51d8e2aa43da82ce838b005c0de9719038a31a41318dec81131cd404442698fd254a41f0425d84fe03e20a6c06102990916000955c84832a0c140422784d25c620d7c2a3002d065e8c88da28277065c0d74023804604ea0c5c0230315063e011818e8023008c008421980460a4200cc023003108560118360812b008c04a40bb804602ea03dc02300f5032e01180ca8423008ca7741ff80460fd2044c023011107f6011835083f7008c2ce41f9804615e20f9c0231fa907c6011832c83cb008c1944045804601120f1c023064107860118316838b008c77c41bd80460c1a0dac0232d1901a60118068834f008cab04195804636f20c9c0230c2905f601195f482f3008caf84177804630d20b6c02315a1056e0118c46829b008c0ff4141804607e209ac0231965049e0118d70821b008c0e2410b804632ea078c0231895038e0118a548127008c70c4091804633f2047c023192101460118cfe802f008c00b402d804601440de849f01c603c43c5802d011e024cb538090811f008c0de80e3051e13c424f810d006203c43c8802d011e3944000821b002e0c9c554885b02164e4c08bd1f31bd9014601180f10f2206f471a80e309460144016808f02160004554801681ef008c0f140e38f2203dc08b802300022aa40718176822f03dc3c8878b0f42152c085c023283e06f207cc02302ed03de3c8802d011e03c601184a1037903b610c87e90d920dd201ac5cf006a03da070c02300ca02ec6eb816d0eee084206cc68d147e2ed41dd83d5174a21345f940d3804657d4617403f804600fa060c023021902e60118cb70c8e32ca053c02303790216898834e80f3127c27b407180c208b2012c54308d5008e0128001004500f619a8521121a01840fd4023804a008c81a84fe8047008c01e8079010a01b435286b7004a00ec35a835900e20c7c1c487bd2f5a0f8c2e8802d0582029c16495df1856018406797092dba371a053c2c306ee38b2042c6b5004a) (ReplayFast.packedGroup 6 0x5c07c860d056a1a440dd846300de0af4032803102564f6403d8037014e004407280df01f60e5c0268b6c81bf118c03782bd00f6047449780a7222601940188033006e5ec406d872105a6040c10a80df2eb252741a140db80da01d48cf807f2ec2335203dc0650c222d4a032c463006204ac06d805f002a03e400b91b70436047422b8123002a4f64bf4805f00da019400a97e900f600dc7a480152fd202ec092848f0c8e25141bc8b62824b3d9c8604123ad564dd4b1b816304e1036e01893d9002a115ca1f97e900be00dc036806500f6036cbbe825280b7178c317805a8033006400b4117842202261bf808880a3014467781cd181a4d4467d411182fa0a3c21682ba821700dc2c540fb82623e94088813a81df05d421f833481d703f40cc8fb281af0cbc00140d195de0af457e40c58892030205fcbdd0a222f5200dc06d02ae000c6f6835904ba2bb4494918b05da44d48c2937505ca10dcbb98fd704360bdc0e5801b054a5902036c0bf009601b405f80c5041203eca7380f901a2035ca6387ab002e030405385d91ab63a6490e856281a302fc07d80d101af145c6b240d1a9ce03ec07c80bf301e03141048647298e3ad402787ab002e17d436d85d90ea25eb4ad5864f00a5031605f8517041502fe06094e701de049c05f94e701d6035c0df8d5501a20ae412e8bb100c2329c9598815102e10848ea91d100f615cc283813724de359c68593752c6e5aac06291db03ce56444a140fb806e539a077c0371ae9023e3e986470aea023a06bc1bf017e0184a7380eb057206fc03d813701de333c03a815501ae05ea077c5072c06359a075c1bf017e0184077810b01d603fc07d807481d70004075410b84ba2ec4549812729ce06fc10080bf00c235548f692b3103210844148d5b26ea58dc03a814f263609ba075c0ef024e06fc10080bf00c260d407f838901d63554959842126ea356a075c0ef037e02fc030983501fe0e247dd825d1762539c549803701d6005a07dd6031ab503bea738d3f0a3201ea075c17518ce06344a1833f0195039e0ae816109b9035e415865900d9032610480e6818b4c4400b40bf817e146c59740bf818209cc100821116560b5c59a80bf1676191c75a804f0b7a531c337866d129a253c22493630dbe2cba05fc0370c4102f6201851c805f052c22d40218006083c0ea827f255e088cb1f85a70b520154ab18b8d14d200bc010408b83aa435a043c0911edd0056184801480ab042c76e402f87d200bc0459095050a418a017c3e91f8e0c647d4402b80563b9a009c02f03aa09fc07c8055010e201c90280910026029c060843116d601bc8aa872d273d021e009827f014e444c07b4083858e0112017c27f01f200bc1079452805f09fc07b82b501f2042c8da85a90b4a39240f6802f1f7e02fc0438083017a533c24b813f11cd021e13f8fbf03da03dc15a82b7236a16947248277010e031205fc27f01ee0ad415b91b50b4a39240f6802f1f7e09dc16d94a70486021e207849680ab09fc32a4015892e000a009c27f11f609fc32a827f0122045c1108001044a169c04380fb01ee0adc07c80eb1e4a0a4c02a91cd03ba035c01b9495017e0eb4009801501de121424b858b0191035e13f80eb0042035c09183e104fe0e7c0758d3703fe2b4ca4885871fe9048e13f80eb0e6a0dfc220832b14e9035e07e819901ad015613f80f9022e088400080871e4a03ac1498021044a169c2d280fb01ee0ad43da840500aa08d4091982b22ae125a02ac27f01f21fa41998405010e48140758f25048603140098e35090a5244061827f00aa5ea439a8d36822f09fc04380fb01ee0ad415b80f9240a0244792800b001a003c01981250806101419981170eb2090c24b85ad2f26321a08bc27f01d60a4c07b80f90266125c79e840f0252066c29c811702ca138414f4133826a000a092c033001e0034005827f010e03dc15a82b701f203ac7928125046e04cc11185a7027a0d141d08485080215040fa413d800609fc07b82b7052602fc09ad6e3066d04ce019800d092e087c1a58282824b1d6412184970b5a17bc42e91a10909021e043919a81f709fc04880fb00dd045e010873501fa110427c40fb84fe03e410780f7056e03ec2018245068e455432b81c281df1fb4a8580ee8217042c0c69452821719440379453041e11b2063c981075902e60b781aa81471c1c1a9408f8c76248449f92dc80a700040014039a6fe23ac48a91d111d2221c2b6875d078620c49db926f2432203c001c0a3052e000c00b922101460252001d221000600dcb9b40038146023c001928b11ea228406380532e5e00e4a8d8b088073023c001928b11ea228406380532e5e4a7c08580390146045c05c96fa823b486c01896c4822f028c4dd410b8072028c58482bd0146014cb1480372a35031e15e8039814600e45c340b986b256ac1328b110f7a1ecc3df82f505a65dcc02e83c5292a5d8cbdf842d0b8e064a00fd1fd11d2475447a8673256e38ec4629203003e031c1cc816b0279028e28b8002811f012c0014039807205040018211011e4474249803722c2042a025c517017500e6025954d00965cdc01c404b806e488201cc00300964a2c477891d014600e464a8037092657b4583404b8072012c00140a3800600e4051804b851200dc025849281474a2c05188eb117a)) (q (ReplayFast.packedGroup 6 0x3f45b2812d212a410c31f8645045e4d8a00fd7710052007c574821100fe059c0008a2f00321f4c0ea80172c9a017c0018b6b07a61b9c09c8b1906be00d459297b7063621ec3c1403580aa438c01a808a80532d7400fc019003e159400b8521012a188200fc01f0a2e085a00fc019002e075415397f904224a2c477891d1da21924c578003009e17d436d86d7070e427a00cc07f30f62dc2000c07f0002073c047821116e2005c5a896d501a1000600082170a2e076a000c017011e000457485210c42001628b8094800308443e9819d054e62a400b807f0032255401480230ce6033c01c8075003e2da43ad8057164a0014c0d8f3d1632076487a862116ca00043f6805f1d9d001610882a712aa1d6c02b80cf0ce60f9c4a9808f0fa6112497c8097013601ac03b882f122e24e40d68697278248648af80050bae18fc39886bb26c501de067867307ce475446c81a3240614bc0a88627016d015e067867307ce1f4c1e1805701ea205440b91d5110e07040d18915055a054c03b401f819e25541538211003e2c94bdb83c300ae01ae419813716b9015e1e180cf0ce60f9c3e9805700d621b4445893f02320ab403bd15f04b501ae41a81b902d249ba00fc0cf042219cc0ce82a72922095c00f806b10da055441a8b1916ba3cf4c0d89e080eb033c0ce82a7042206040bf8b69164a5a74a48801f10da2074079819f0342528c1184039833a28aa014c2bd002d00662248211007202f49bf88ef123a44cc47491d50fa619cc01496a1019e480c9e082ad0b76176ca3688570ff21484304401780da01fc065800300ea005c48680c9233e0064590844b262d0066a2795de802f01d4065800303aa01b410182110fc2097403f82d723fa23a48ea80cd06c64c5c07c8019144a0b6400f9491002e161c151807700f628c45118647298e013c175866d04be429a03dc0a10172544203bc2d703aa0844841864714622d8c050807a803f095c132920300450066065800300fe01b41018075019a0df41ac83630c420b5c98b80a504ba0674108801f004601dc06d81d501c6191c05380e50e420b4c05996550d0e0064b7782af01b900660738349003228e2071c25d00da080c03a819d05ae01fc066837d262e032c10880a5003e008c001835906c6188403b80db0e420b4c059965523fa23bc48e81d52ad65c9c33580e316ae039406e82af04ce5bbc51c976281cb0974036820300ea067416b807f019a0df498b80cb0422029400f802300060d641b1862100ee036c8c58b6681c70b5c1088eb50bea080c02786db0ea10376177872105a602cc15d8091043a394410d8e8b046e2cdc440847b0b6d01de16b8211277606342e582652b56250c58e81910eae1ecc32381890f0217d436d8076814b01b403f820300ea033416b80cb00060974052827905ce172c00b40cd84220b5c8fe88f511421c4c03640758196000c036820304ba01fc10881b516962dc40ed8ae905ae324c00b861b145e57cc0c685cb04ca0e9c03a8b1905ba572cb9781550f5a4ef2065c06d040601fc108830506de032416b80cb036a2dc4862861a8197056403640c980fe16e205ec2bd0045027e01b811301f10266958822d16860184028c379026100ae01b8ec7057a0a3c3f691cd03ba041c011802b012a014428b816d03925b645384051812a00ac028832f0ea1014609b823108560d9c02883c30a2e330a049c37f0125023e0538091013e09fc047825d01ee09fc072868700de23ec8aa8001000602f435183d11f8d023e13f819d28a501fe01b97708047008c03f407b8ace04dc0d54023821a00dc011807b189d008e065810d002e03dc01b81d50fda04a406e80610182008c3238099011e083c763964d070a000c04e8c1308720ef4048904e813b0a6c147811f1db9023e04c8017021a037403080c1004600dc529808f024604940018f3d03c2302c1b380fe8133037408680610182008c32382010252005ca6397570ad254446b792a30f5a1eac476804f013a02640eb80cd0bb221fc36d8ee70192252c52583670672145c082893081933b1cb26835900060c644984023840203dc00b80f10faa03242ea80e311da23bc763882922660d6401191ed0a1a075c0bb815b02f624cc097826e821b1af408641298d7a00fc086c07b1899037612a820501ba032c35e81d3002e00dc12c8255021a191ca6397570ad2013c3d687ab11da23bc36d85d910fe2474aeb805f047e3b9c130815506ce0ce407f830f070e000a06ec6bd03a6005c01b8255040a043406580dd0c8e531c3d697570ad2013c02f88ed11de1b6c43f891d1dce1a4c13081550675049eb268002824706746278123011d049660983c314a500be01d802f27c2116a091cc4f07aa294a081c03b1291037e7b8824d048e417a06ec06104b1032e03d8c2c80ff2bec03dc51703610196067886d103a329a026cded309a49644f285311f55012602f801700920ad4026806504260372024c05f00625ec400c93d908c6013400b803700ca04ac024807b057e029c07d80cb01b501ee024804d00be00dc07c8017023a00c4bd8854d00f64f6403a801701f200dc2af9585215501ee0368945262e157c03f4049809a017c00b80f900ca1834308872100920864113975905de051a026c04d00ca017c01897b1002e46dc94c965503c50136032845700be) (q (ReplayFast.packedGroup 6 0x12400a85c703e60024a208179001e078c90681ef03150036001800b009200340088057009e06cc0bc83dd03c606f42f281ef0242436c6f640118006002c02481f2801b000c0058049051e015c0f981b3035e022c494802e8017002c001805f0006014c0f985c70366122c8be8dec8017000c03e800302be0d64029831f07de007401f800b09ca020400881030051002e0af93d9021d000e001801300320034013800b15523b1c8c987b50086011c167400d800600641078013003e3c24006401f80060064093801f08ca37b421880a6803f004c02b928c8033004c056801320fa004c06b80030016004c14e80190536015c94682690b16007a00cc00b002600640278e3722ae2a2c04a804480270094005800300263b1ca948039265a00e400180bd007a17140204013804a00ec0058003053a0004025829b051e3c2401e85d1005a16bc2d99215077e01443f6803700ba32c425085df2e26004a028c07b085601642908f46807b00040058f09007a25ea025c003017a171401d80419e12119201ec313033100ee04880398016000c14e800100720a6c015803b1ca201a4b8f802f0002029c02080c28077000c0008039001600ac1478079170a3944578960919da00ba01cc003017a17142328057009e4532019c0010096024a00fc00105e602bc07d83ab033206a47b6401b80020224025814d01fd006605e800280170a74005400380060a74010801923f61d4200cc003053a0a6c00f801b2ec6558c048803700421d4463484650a7a0b8c00c401b80360a3c0488003053a00dc010875100ea485403f86d2803f3c2400dc1af009e015c14e8003051e0a6c00d80851ca20244010875118d201a401c81e28037006c0d7806d0002013c02b828f05360244001829d006e008408e875100d201cc01c8051003e03aa00dc1af00da00040278057053a0084001828f012200dc01d801f00ee0274047809722f206f402a808d00d21d42001c03300360a74010829b004a000c07f80a700023c2401e8041864e177a019c29d000600cc14e8003004241f401740038082000a006c305001900b6182802c805700ac001405b860a016a011c11100450176182805c807f0a8c01f409f831e000a04ec1070005026e182838a80b30c1402c4097a44e008a04ac23b0005023e0c88002811b2964001408b80460f6c001408580465954001408180460c14a66407f860a254203dc305163501e6198800280ef1dac0014075860a5962039c92f004501ae42c802280d30c9400140678646000a02bc21d0005015611c8022809f086c0014045854608f2020c091000201b41bc821b043a0a6c0108001051e04c40208045064600e485f824b209100e623285ab250e01e401c4045804200ba020c21b043a453201dc021045100ce0ab806c805f02ac21540218016030200cc80703c5002e04886510032100c0058053060a00ec232802106da01740768ea880430c14200803b001a0084232857b005e0102006c0332c7e052427182bd001901060008465080610041828edd2ac64e840228a6901520bec04097e90b66543408a82bd017d00be01d840308020c143ac936b0b56478c2f886b111ce3a5c1a28347057a07d401981eb020662e405f402d8e1200dc38540198ca200ec2328019014e4f8425281e2803300ec232800b100e4dac00c96b723f647a405381fd0b520c9c058828a8033002c0298305013e01b401d846523c20d640538327039629342a6894518ce03ba00bc305280100369f0834080170104200800b00a60c14017400b8032042c01d84650082100c00c800d00a60c141c680171d522294147800b005a5a6c042402d8ba2243c0168072802f014c00680190082000401d830508061004022801701ee0a3c02780552a6a21341d293e103c901562c48a80809f000401d800d2fe1005e0298305008210041c6803b08ca003415e82230442005c2d2800b09e20692022c30d008a1b7441c83191ffa092c7ae404582ea092c7ff90508033014c182804108020064017d63f057a00ba00cc03b08ca014c18281ed0082100c0228385006e015415e828f0032013c452800f224a015c8b9811500b9015e18280a729a20c9c3964055a55e013e4058094808b014c0208403060a00ec1c694d3008a0a3c00c8a8129b25822022c305255e028c4058607158214845624041801a014c182804107220e243908142808303e4036800d00a60c141ac8391006e00ec0088465084200641e483c7034e0aac3d18aba802708c421f81e8801b014c18281470026014c182803b09ca1194403936b001a0e1415e8001255e07ec18685ff01b20062006c053001a15341ac806d128a0c7c01b982100310036009803b08ca201c9b5800d070a0102006c03b08ca201c1a291e30d6217c413b831f1e5e00ec029830506ae07d402288a50ba21d14006800f06ee5a440cd4045806e0c14abc801880830af4a7e40398b56010201ac067000100a605d810901c1007e1808050803303a40ba401785620232004c195009201a2002c3590dc2045c15e802306fe611408d80448003000484f8017000a000600f821100321f4c00098a9002e01fc517820f2ede59343f682bd1d8e017c74b800300460d6458c83e70ce60554004809d0422008c3398b1900061cbc4a989550fa607542248b252f6e10e41de82df26e6) (ReplayFast.packedGroup 4 0x503aa00040018020800b014c000c091000201ba001d43d0003024400280070262000c01a8001006e00240cb800b1d8e026a005cf0900da0f248554001812204c401a800105aa14840384009800602440028007026200d4000800b00da026428b8062800f00041b98003018a00140038197006e06dc7534007818a000414e80050006001c05e80b50016040400480910332021cb8f877b00d2037a005c00500be00aa004c5c52ae9001e03683790001001600181d100424f6405a88b9006206bc7dd807d0536014c0698007051e008c01b94130bca01ac0f795632c6e5fa400b80630305000e0018031001e001425d8002800b0024005800d001e000c02485f504fe02f4000803303e6019cb8f8013000a091c33980650bb90026006800f017a0a3c005800d000601240f980672e3e006c33983e707ba05e40278057053603fc0d980090bea0a7400a8011080e1fa43cf81f703be07e457f854d29621d5c14c871101a900562f285e3009201347d24011800201840c2400f8022002c0018009001a012400a85c728820f74147800f00b648340c581e703be031a009c08300010046008828f0002000c005804903e606cc009809f03be07bc0c39608802707cc00a93d9170a2032008c00b005d003600680030976000c018800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34808 : (runProg 6 (evenMask 217) (s34808,get4 s34808 0) p34808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h44 h76 h82 h84 h88 h94 h102 h104 h106 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34808 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R Z7058 u34 34),(R u1 Z7 1)⟩,⟨(R u15 (R u12 Z763 12) 15),(R Z4874 u102 102),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u88 Z1649 88),Z5429,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2666,(R Z5851 u106 106),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z221 65),Z3577,(R Z7452 u34 34),(R u65 Z221 65)⟩,⟨Z1084,(R Z5134 u112 112),Z1084,Z1084⟩,⟨(R Z1919 u102 102),(R Z5544 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z6135,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3774,(R Z7766 u34 34),(R u104 Z392 104)⟩,⟨(R Z1286 u81 81),(R Z5223 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2240 u108 108),Z5652,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3009,(R Z6546 u34 34),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z622 15),(R Z4716 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1421,Z5328,Z1421,Z1421⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z5757 u102 102) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3198,(R Z6818 u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R Z7127 u94 94),(R u1 Z37 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u84 84),(R Z5059 u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨Z2700,(R Z5915 u34 34),Z2700,Z2700⟩⟩,⟨⟨Z262,Z3619,(R Z7594 u34 34),Z262⟩,⟨(R u82 Z1121 82),Z5152,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 Z2006 104),(R Z5567 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2891 104),(R Z6255 u34 34),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3831,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1318,(R (R Z5249 u84 84) u102 102),Z1318,Z1318⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5687 u106 106),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u127 Z3051 127),Z6591,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z679,(R (R Z4775 u84 84) u102 102),Z679,Z679⟩,⟨Z1490,(R Z5359 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R Z5784 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3229 u94 94),Z6879,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z7305,(R u65 Z115 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5084 u112 112),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1813,(R Z5492 u106 106),Z1813,Z1813⟩,⟨Z2756,Z6023,Z2756,Z2756⟩⟩,⟨⟨(R Z296 u102 102),Z3682,(R Z7650 u34 34),(R Z296 u102 102)⟩,⟨(R u88 Z1212 88),(R (R Z5174 u106 106) u112 112),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2099,Z5592,Z2099,Z2099⟩,⟨(R u49 Z2927 49),Z6404,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z502,Z3879,Z502,Z502⟩,⟨Z1370,(R Z5271 u84 84),Z1370,Z1370⟩,⟨Z2341,Z5715,Z2341,Z2341⟩,⟨Z3106,Z6703,Z3106,Z3106⟩⟩,⟨⟨Z715,Z4811,Z715,Z715⟩,⟨Z1509,Z5381,Z1509,Z1509⟩,⟨(R u113 Z2568 113),(R Z5810 u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3255 127),(R Z6936 u34 34),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3528,Z7397,(R u12 Z158 12)⟩,⟨Z1046,Z5110,Z1046,Z1046⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,⟨Z2801,Z6080,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z343 79),Z3745,(R Z7731 u94 94),(R u79 Z343 79)⟩,⟨Z1239,(R Z5197 u84 84),Z1239,Z1239⟩,⟨Z2142,(R Z5623 u102 102),Z2142,Z2142⟩,⟨Z2977,Z6487,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),(R Z4387 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,(R (R Z5296 u84 84) u106 106),Z1399,Z1399⟩,⟨Z2358,(R Z5735 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R Z6737 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4838,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5404 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R Z5833 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3273 63),(R Z6991 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z7095,(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R (R Z4885 u106 106) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2671,(R Z5858 u112 112),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z232 65),Z3591,Z7488,(R u65 Z232 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5138,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1932,Z5550,Z1932,Z1932⟩,⟨Z2855,Z6155,Z2855,Z2855⟩⟩,⟨⟨(R u104 Z397 104),Z3810,Z7839,(R u104 Z397 104)⟩,⟨Z1291,(R (R Z5228 u84 84) u106 106),Z1291,Z1291⟩,⟨(R u44 Z2247 44),(R Z5656 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3015 u106 106),(R Z6556 u34 34),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4757,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5336 u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5764 u112 112),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3208,(R (R Z6829 u34 34) u94 94),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3434,(R Z7133 u34 34),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 (R Z915 u81 81) 82),(R Z5063 u84 84),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨Z1787,(R (R Z5474 u102 102) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2727 113),Z5982,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z269,Z3645,Z7630,Z269⟩,⟨(R Z1151 u24 24),(R Z5159 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2029,(R Z5571 u106 106),Z2029,Z2029⟩,⟨(R u88 Z2898 88),Z6272,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1328 82),(R Z5258 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2300,(R Z5694 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z6619,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,(R Z4783 u84 84),Z691,Z691⟩,⟨(R Z1495 u94 94),Z5363,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),(R Z5794 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),Z6888,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R Z7333 u34 34),(R u65 Z126 65)⟩,⟨Z979,Z5088,Z979,Z979⟩,⟨Z1818,Z5497,Z1818,Z1818⟩,⟨Z2768,Z6040,Z2768,Z2768⟩⟩,⟨⟨Z300,Z3699,Z7685,Z300⟩,⟨(R u88 Z1222 88),Z5178,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2107,Z5598,Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R Z6411 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3886,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1381,(R (R Z5279 u84 84) u102 102),Z1381,Z1381⟩,⟨Z2345,(R Z5720 u102 102),Z2345,Z2345⟩,⟨Z3115,Z6713,Z3115,Z3115⟩⟩,⟨⟨(R Z721 u94 94),Z4816,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1513,(R (R Z5386 u102 102) u112 112),Z1513,Z1513⟩,⟨(R u113 Z2572 113),(R Z5814 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),(R Z6961 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z164,Z3539,(R Z7423 u94 94),Z164⟩,⟨Z1053,Z5114,Z1053,Z1053⟩,⟨Z1873,Z5530,Z1873,Z1873⟩,⟨(R Z2805 u102 102),Z6096,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z353,Z3758,(R Z7740 u34 34),Z353⟩,⟨Z1260,(R (R Z5204 u84 84) u112 112),Z1260,Z1260⟩,⟨(R u44 Z2149 44),(R (R Z5634 u106 106) u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2986,(R (R Z6494 u34 34) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u12 Z567 12),(R Z4527 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1403,(R (R Z5303 u84 84) u112 112),Z1403,Z1403⟩,⟨Z2362,(R Z5743 u112 112),Z2362,Z2362⟩,⟨(R u127 Z3162 127),Z6747,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4852 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5412 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3294 127),(R Z6998 u34 34),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,Z7106,(R u65 Z23 65)⟩,⟨(R u79 Z792 79),(R Z4890 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2687,(R Z5863 u112 112),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z239 65),Z3602,(R (R Z7578 u34 34) u94 94),(R u65 Z239 65)⟩,⟨(R u88 Z1105 88),Z5143,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z5556 u102 102),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R Z2881 u24 24),Z6164,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3816,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,(R Z5236 u84 84),Z1298,Z1298⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5662,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u63 Z3024 63),(R Z6562 u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4764 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5342,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5771 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R Z6840 u34 34),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z7144,(R u65 Z68 65)⟩,⟨Z940,(R Z5072 u84 84),Z940,Z940⟩,⟨Z1796,(R Z5481 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2738 113),(R Z5991 u34 34),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z276,Z3661,(R Z7640 u94 94),Z276⟩,⟨(R u88 Z1158 88),(R Z5163 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2075 104),Z5580,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2902 104),Z6290,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u12 Z460 12),Z3861,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1337 u94 94),(R Z5262 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2326,(R Z5703 u112 112),Z2326,Z2326⟩,⟨Z3073,Z6660,Z3073,Z3073⟩⟩,⟨⟨Z696,(R Z4795 u112 112),Z696,Z696⟩,⟨Z1501,(R Z5369 u112 112),Z1501,Z1501⟩,⟨(R u113 Z2532 113),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),Z6917,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,(R Z7352 u94 94),(R u65 Z130 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5095 u106 106),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u44 Z1838 44),Z5506,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2776,Z6056,Z2776,Z2776⟩⟩,⟨⟨(R u15 Z309 15),Z3725,(R (R Z7691 u34 34) u94 94),(R u15 Z309 15)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5187 u112 112),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2130 u106 106),Z5605,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2953 113),(R Z6454 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4215 u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1389,(R (R Z5284 u84 84) u102 102),Z1389,Z1389⟩,⟨Z2350,(R Z5724 u102 102),Z2350,Z2350⟩,⟨(R Z3121 u108 108),(R Z6720 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4822 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1517,Z5392,Z1517,Z1517⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z5819 u106 106) u112 112),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3265 63),(R Z6972 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3553,(R Z7436 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1063,(R Z5123 u112 112),Z1063,Z1063⟩,⟨Z1894,Z5534,Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z6111,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3762,(R Z7747 u34 34),(R (R Z376 u24 24) u40 40)⟩,⟨Z1267,(R Z5209 u84 84),Z1267,Z1267⟩,⟨(R u44 Z2191 44),(R Z5639 u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2990,(R Z6528 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4615 u102 102),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1407,(R (R Z5309 u84 84) u112 112),Z1407,Z1407⟩,⟨Z2366,(R Z5747 u112 112),Z2366,Z2366⟩,⟨(R u127 Z3166 127),Z6778,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4859 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1606,Z5416,Z1606,Z1606⟩,⟨(R u113 Z2636 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R Z3316 u112 112),Z7026,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3394,Z7115,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4899 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5456,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2696 u84 84),(R Z5869 u112 112),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z251,Z3615,(R Z7588 u34 34),Z251⟩,⟨Z1112,Z5147,Z1112,Z1112⟩,⟨(R Z1998 u40 40),(R Z5562 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6242,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3827,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1307,(R (R Z5243 u84 84) u112 112),Z1307,Z1307⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z5673 u102 102) u106 106),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u63 Z3037 63),(R Z6567 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4770 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1455,Z5353,Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5775 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3225 u94 94),(R Z6846 u34 34),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z7170,Z88⟩,⟨Z962,Z5078,Z962,Z962⟩,⟨Z1808,(R Z5488 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6008,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z287,Z3668,(R Z7644 u34 34),Z287⟩,⟨(R u88 Z1165 88),Z5170,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5584,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2912,(R Z6312 u34 34),Z2912,Z2912⟩⟩,⟨⟨(R u12 Z475 12),Z3873,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1364,(R Z5266 u84 84),Z1364,Z1364⟩,⟨Z2330,(R Z5708 u102 102),Z2330,Z2330⟩,⟨(R u44 Z3091 44),Z6691,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z706,Z4803,Z706,Z706⟩,⟨Z1505,(R Z5373 u102 102),Z1505,Z1505⟩,⟨Z2541,(R Z5802 u102 102),Z2541,Z2541⟩,⟨(R u127 Z3251 127),Z6929,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z147,Z3521,(R Z7361 u34 34),Z147⟩,⟨Z1025,Z5104,Z1025,Z1025⟩,⟨(R u104 Z1851 104),(R Z5517 u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2790,(R Z6064 u34 34),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z334 79),Z3733,(R (R Z7696 u34 34) u94 94),(R u79 Z334 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5191,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,(R Z5613 u112 112),Z2135,Z2135⟩,⟨Z2961,Z6464,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z524 15),(R Z4279 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,(R (R Z5292 u84 84) u106 106),Z1394,Z1394⟩,⟨Z2354,Z5731,Z2354,Z2354⟩,⟨(R u63 Z3125 63),Z6729,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4827,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1521,(R (R Z5399 u106 106) u112 112),Z1521,Z1521⟩,⟨(R u49 Z2597 49),(R Z5824 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3269 63),Z6981,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3561,(R Z7445 u34 34),(R u1 Z200 1)⟩,⟨(R Z1072 u81 81),Z5128,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1912,(R Z5538 u112 112),Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R Z6128 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3767,(R Z7758 u34 34),(R u88 Z382 88)⟩,⟨Z1280,(R (R Z5215 u84 84) u106 106),Z1280,Z1280⟩,⟨Z2235,(R Z5648 u112 112),Z2235,Z2235⟩,⟨Z2998,(R Z6536 u34 34),Z2998,Z2998⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4660 u106 106) u112 112),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u12 Z1411 12),Z5317,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2370,Z5751,Z2370,Z2370⟩,⟨Z3194,Z6791,Z3194,Z3194⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4867,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1628 u24 24),Z5423,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2654,(R (R Z5847 u106 106) u112 112),Z2654,Z2654⟩,⟨Z3320,Z7035,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,Z7070,(R u1 Z9 1)⟩,⟨(R u15 (R u12 Z764 12) 15),(R Z4875 u102 102),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u88 Z1650 88),Z5430,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2667,(R Z5852 u106 106),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z225 65),Z3578,Z7484,(R u65 Z225 65)⟩,⟨Z1085,Z5135,Z1085,Z1085⟩,⟨(R Z1920 u102 102),Z5545,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z6139,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3793,(R Z7767 u34 34),(R u88 Z393 88)⟩,⟨(R Z1287 u81 81),(R Z5224 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2241,Z5653,Z2241,Z2241⟩,⟨(R Z3012 u106 106),(R Z6547 u34 34),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4751 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1424,Z5329,Z1424,Z1424⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z5760 u102 102),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3199,(R Z6819 u34 34),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R Z7128 u34 34),(R u1 Z40 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u84 84),(R Z5060 u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨Z1770,Z5463,Z1770,Z1770⟩,⟨(R u49 Z2706 49),Z5956,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z263,Z3620,(R Z7595 u34 34),Z263⟩,⟨Z1129,(R Z5153 u112 112),Z1129,Z1129⟩,⟨(R u104 Z2007 104),(R (R Z5568 u106 106) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2892 88),(R Z6256 u34 34),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1322 82),(R (R Z5251 u84 84) u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z5689 u106 106) u112 112),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u127 Z3056 127),Z6595,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R (R Z4777 u84 84) u106 106),Z688,Z688⟩,⟨Z1491,Z5360,Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z5785 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3233 63),Z6881,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7321 u94 94),(R u65 Z116 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5085,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1814,(R Z5493 u106 106),Z1814,Z1814⟩,⟨Z2757,Z6026,Z2757,Z2757⟩⟩,⟨⟨(R Z297 u102 102),Z3686,(R Z7651 u34 34),(R Z297 u102 102)⟩,⟨(R u88 Z1216 88),(R Z5175 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2102,(R Z5594 u112 112),Z2102,Z2102⟩,⟨(R u49 Z2930 49),(R Z6408 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3880,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1371,(R (R Z5273 u84 84) u112 112),Z1371,Z1371⟩,⟨Z2342,Z5716,Z2342,Z2342⟩,⟨Z3108,Z6704,Z3108,Z3108⟩⟩,⟨⟨(R Z718 u94 94),Z4812,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1510,(R Z5382 u102 102),Z1510,Z1510⟩,⟨(R u113 Z2569 113),(R (R Z5811 u102 102) u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3256 127),Z6943,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3533,(R Z7412 u94 94),(R u12 Z159 12)⟩,⟨Z1048,(R Z5111 u112 112),Z1048,Z1048⟩,⟨(R u104 Z1863 104),(R Z5523 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2802 u102 102),Z6088,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3746,(R Z7732 u94 94),(R u79 Z344 79)⟩,⟨Z1256,(R Z5198 u84 84),Z1256,Z1256⟩,⟨Z2143,(R Z5628 u112 112),Z2143,Z2143⟩,⟨Z2978,Z6488,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z556 79),(R Z4393 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u12 Z1400 12),(R (R Z5297 u84 84) u106 106),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2359,(R Z5736 u106 106),Z2359,Z2359⟩,⟨(R u127 Z3152 127),(R Z6738 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4842 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5406,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R Z5834 u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3274 63),(R Z6992 u34 34),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z7096 u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R Z4886 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5439 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,(R Z5859 u112 112),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z233 65),Z3595,(R Z7567 u94 94),(R u65 Z233 65)⟩,⟨(R Z1100 u24 24),(R Z5139 u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1933,(R Z5551 u102 102),Z1933,Z1933⟩,⟨Z2859,Z6156,Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3811,Z7849,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1292,(R (R Z5231 u84 84) u112 112),Z1292,Z1292⟩,⟨(R u44 Z2248 44),(R Z5659 u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3016 u106 106),(R Z6558 u34 34),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z646 79),Z4758,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1442 u84 84),Z5338,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z5768 u106 106),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3209,(R Z6835 u94 94),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,(R Z7134 u34 34),(R u65 Z65 65)⟩,⟨Z917,(R (R Z5064 u84 84) u102 102),Z917,Z917⟩,⟨Z1788,(R Z5475 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2731 113),Z5984,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z270,Z3647,(R (R Z7633 u34 34) u94 94),Z270⟩,⟨(R Z1153 u24 24),(R Z5160 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2062 104),(R Z5573 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2899 104),Z6280,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1329 82),(R (R Z5259 u84 84) u102 102),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2316,Z5696,Z2316,Z2316⟩,⟨(R u127 Z3063 127),Z6620,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z693,Z4789,Z693,Z693⟩,⟨(R Z1496 u94 94),(R Z5364 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),(R Z5795 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z6889,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R (R Z7343 u34 34) u94 94),(R u65 Z127 65)⟩,⟨Z980,Z5089,Z980,Z980⟩,⟨(R u44 Z1826 44),(R Z5503 u112 112),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2769,Z6044,Z2769,Z2769⟩⟩,⟨⟨(R u15 Z302 15),Z3701,Z7687,(R u15 Z302 15)⟩,⟨(R u88 Z1223 88),(R Z5179 u112 112),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2108,(R Z5599 u102 102),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R Z6412 u34 34),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4131,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1382,(R (R (R Z5281 u84 84) u102 102) u112 112),Z1382,Z1382⟩,⟨Z2347,(R (R Z5721 u102 102) u112 112),Z2347,Z2347⟩,⟨(R Z3118 u108 108),Z6715,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4817 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1514,(R Z5388 u102 102),Z1514,Z1514⟩,⟨(R u113 Z2573 113),(R Z5815 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3260 127),Z6968,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3540,(R Z7424 u34 34),(R (R Z188 u76 76) u84 84)⟩,⟨Z1057,Z5115,Z1057,Z1057⟩,⟨Z1875,Z5531,Z1875,Z1875⟩,⟨Z2806,Z6098,Z2806,Z2806⟩⟩,⟨⟨Z364,Z3759,(R Z7744 u34 34),Z364⟩,⟨Z1262,(R Z5205 u84 84),Z1262,Z1262⟩,⟨(R u44 Z2152 44),(R Z5635 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2987,(R (R Z6495 u34 34) u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4593 u102 102) u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1404 12),(R Z5306 u84 84),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2363,Z5744,Z2363,Z2363⟩,⟨(R u127 Z3163 127),(R Z6769 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4855 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5413 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z5840 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3295 127),(R Z6999 u34 34),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,(R Z7107 u94 94),(R u65 Z24 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4892,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5450 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2690,(R Z5864 u112 112),Z2690,Z2690⟩⟩,⟨⟨Z244,Z3604,(R Z7585 u94 94),Z244⟩,⟨(R u88 Z1106 88),(R Z5144 u112 112),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z1948 u40 40),(R Z5557 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6166,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3817,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1300,(R Z5237 u84 84),Z1300,Z1300⟩,⟨(R u44 Z2253 44),(R Z5663 u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u63 Z3025 63),(R Z6563 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4766,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1447,(R Z5348 u112 112),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5772 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3217,(R Z6842 u34 34),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3455,Z7159,(R u82 (R u65 Z69 65) 82)⟩,⟨Z941,Z5074,Z941,Z941⟩,⟨Z1798,(R Z5484 u112 112),Z1798,Z1798⟩,⟨(R u113 Z2739 113),(R Z5992 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z281,Z3663,(R Z7641 u94 94),Z281⟩,⟨(R u88 Z1159 88),(R Z5164 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5581 u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u88 Z2903 88),Z6292,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u12 Z470 12),Z3864,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1341,(R Z5263 u84 84),Z1341,Z1341⟩,⟨Z2327,(R Z5704 u112 112),Z2327,Z2327⟩,⟨(R u44 Z3085 44),Z6663,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z697,Z4797,Z697,Z697⟩,⟨Z1502,Z5370,Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R (R Z5799 u102 102) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),Z6920,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z139,Z3515,(R Z7356 u34 34),Z139⟩,⟨(R Z995 u24 24),(R Z5098 u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z1845 104),Z5510,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2778,(R Z6060 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u15 Z320 15),Z3726,(R (R Z7693 u34 34) u94 94),(R u15 Z320 15)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5188 u112 112),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2131 u106 106),Z5606,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2955 113),(R Z6455 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4237 u84 84) u112 112),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1390,(R (R Z5285 u84 84) u106 106),Z1390,Z1390⟩,⟨Z2351,(R Z5725 u106 106),Z2351,Z2351⟩,⟨(R Z3122 u108 108),(R Z6721 u34 34),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z730 15),Z4823,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1518,(R Z5393 u112 112),Z1518,Z1518⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5820 u106 106),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3266 63),Z6978,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3557,(R Z7441 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1064,Z5125,Z1064,Z1064⟩,⟨Z1896,(R Z5535 u106 106),Z1896,Z1896⟩,⟨(R u63 Z2815 63),Z6112,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3763,(R Z7755 u34 34),(R (R Z377 u24 24) u40 40)⟩,⟨Z1268,(R Z5210 u84 84),Z1268,Z1268⟩,⟨Z2229,Z5641,Z2229,Z2229⟩,⟨Z2991,(R Z6532 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4652 u106 106),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u12 Z1408 12),(R Z5310 u84 84),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2367,(R Z5748 u112 112),Z2367,Z2367⟩,⟨Z3175,Z6781,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z753 79),(R Z4861 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1618,Z5417,Z1618,Z1618⟩,⟨Z2645,(R Z5844 u106 106),Z2645,Z2645⟩,⟨Z3317,Z7031,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3395,Z7116,(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z907 82),(R Z4900 u112 112),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1761 u102 102),(R Z5457 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2697 u84 84),(R Z5870 u112 112),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z258,Z3616,(R Z7589 u34 34),Z258⟩,⟨(R u88 (R u82 Z1114 82) 88),(R Z5148 u102 102),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R Z2001 u40 40),Z5563,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,Z6246,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z434 65),Z3828,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,(R Z5245 u84 84),Z1311,Z1311⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z5676 u102 102) u112 112),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u127 Z3045 127),(R Z6568 u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,(R Z4771 u84 84),Z669,Z669⟩,⟨Z1470,(R Z5354 u102 102),Z1470,Z1470⟩,⟨(R Z2478 u40 40),Z5777,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3226 u94 94),(R Z6847 u34 34),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,Z7171,(R u1 Z91 1)⟩,⟨Z963,(R Z5079 u102 102),Z963,Z963⟩,⟨Z1809,(R Z5489 u106 106),Z1809,Z1809⟩,⟨Z2750,Z6016,Z2750,Z2750⟩⟩,⟨⟨Z290,Z3670,(R Z7646 u34 34),Z290⟩,⟨Z1181,Z5171,Z1181,Z1181⟩,⟨(R (R u104 Z2081 104) u112 112),Z5585,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u49 Z2914 49),Z6315,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1366,(R Z5267 u84 84),Z1366,Z1366⟩,⟨Z2338,(R Z5710 u106 106),Z2338,Z2338⟩,⟨Z3093,Z6692,Z3093,Z3093⟩⟩,⟨⟨Z708,(R Z4806 u106 106),Z708,Z708⟩,⟨Z1506,(R Z5375 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2542 49),(R (R Z5803 u102 102) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),Z6930,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z148,Z3522,Z7392,Z148⟩,⟨Z1038,Z5105,Z1038,Z1038⟩,⟨Z1854,Z5518,Z1854,Z1854⟩,⟨Z2794,Z6067,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z335 79),Z3735,(R Z7727 u94 94),(R u79 Z335 79)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5192,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u44 Z2137 44),Z5615,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2965,Z6472,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4311,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,(R (R Z5293 u84 84) u106 106),Z1395,Z1395⟩,⟨Z2355,(R Z5732 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3127 63),Z6733,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4831 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1522,(R Z5400 u106 106),Z1522,Z1522⟩,⟨(R u49 Z2598 49),Z5826,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3270 63),(R (R Z6982 u34 34) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3570,(R Z7447 u34 34),(R u1 Z201 1)⟩,⟨(R Z1074 u81 81),(R Z5129 u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1913,Z5539,Z1913,Z1913⟩,⟨(R u127 Z2837 127),(R Z6130 u34 34),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 Z386 104),Z3769,(R Z7763 u34 34),(R u104 Z386 104)⟩,⟨(R Z1282 u81 81),(R (R Z5218 u84 84) u112 112),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2236 u108 108),(R Z5649 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3002,(R Z6538 u34 34),Z3002,Z3002⟩⟩,⟨⟨(R u12 Z586 12),(R Z4668 u106 106),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1412,(R Z5320 u106 106),Z1412,Z1412⟩,⟨Z2371,Z5752,Z2371,Z2371⟩,⟨Z3195,(R Z6808 u34 34),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4869 u102 102) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1629,(R Z5424 u106 106),Z1629,Z1629⟩,⟨Z2660,(R (R Z5848 u106 106) u112 112),Z2660,Z2660⟩,⟨Z3324,Z7036,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3335,(R Z7072 u34 34),(R u1 Z12 1)⟩,⟨(R u15 (R u12 Z765 12) 15),(R Z4879 u112 112),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u88 Z1652 88),Z5431,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2668,(R Z5853 u112 112),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z226 65),Z3579,Z7486,(R u65 Z226 65)⟩,⟨Z1086,Z5136,Z1086,Z1086⟩,⟨(R Z1922 u102 102),(R Z5547 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z6140,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3794,(R Z7768 u34 34),(R u104 Z394 104)⟩,⟨Z1288,(R Z5225 u84 84),Z1288,Z1288⟩,⟨(R u44 Z2243 44),(R Z5654 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3013,(R Z6548 u34 34),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z631 15),Z4754,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1427,(R Z5331 u102 102),Z1427,Z1427⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5761 u106 106),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3200,Z6826,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,(R Z7129 u34 34),(R u65 Z62 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z5061 u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1783,(R Z5466 u106 106),Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z5960,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z267,Z3642,(R Z7596 u34 34),Z267⟩,⟨Z1141,Z5156,Z1141,Z1141⟩,⟨(R u104 Z2009 104),(R Z5569 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6260,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3842,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1323 82),(R (R Z5254 u84 84) u112 112),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u44 Z2263 44),(R Z5690 u106 106),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,(R (R Z4780 u84 84) u112 112),Z689,Z689⟩,⟨Z1492,Z5361,Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R (R Z5789 u102 102) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),Z6882,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R Z7322 u34 34),(R u65 Z117 65)⟩,⟨(R Z969 u81 81),Z5086,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1815,(R Z5495 u112 112),Z1815,Z1815⟩,⟨Z2764,Z6032,Z2764,Z2764⟩⟩,⟨⟨(R Z298 u102 102),Z3688,Z7683,(R Z298 u102 102)⟩,⟨(R u88 Z1217 88),(R Z5176 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2104,Z5596,Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R Z6409 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3881,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1375,(R Z5275 u84 84),Z1375,Z1375⟩,⟨Z2343,(R Z5717 u102 102),Z2343,Z2343⟩,⟨Z3110,Z6708,Z3110,Z3110⟩⟩,⟨⟨Z719,Z4813,Z719,Z719⟩,⟨Z1511,(R (R Z5383 u102 102) u106 106),Z1511,Z1511⟩,⟨(R u113 Z2570 113),(R (R Z5812 u102 102) u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3257 127),Z6945,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z160,Z3536,(R Z7413 u34 34),Z160⟩,⟨Z1051,Z5112,Z1051,Z1051⟩,⟨(R Z1868 u108 108),(R Z5525 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2803 u102 102),Z6091,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3747,(R Z7738 u34 34),(R u79 Z346 79)⟩,⟨Z1257,(R (R Z5199 u84 84) u102 102),Z1257,Z1257⟩,⟨Z2146,(R Z5632 u106 106),Z2146,Z2146⟩,⟨Z2981,Z6490,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z557 79),(R Z4395 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1401,(R (R Z5299 u84 84) u112 112),Z1401,Z1401⟩,⟨Z2360,(R Z5737 u106 106),Z2360,Z2360⟩,⟨(R u127 Z3153 127),Z6744,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4848,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5408 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z5835,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),(R Z6993 u34 34),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R Z7097 u34 34),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z4887 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,Z5860,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3596,(R Z7568 u34 34),(R u65 Z237 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5140,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1934,(R (R Z5552 u102 102) u106 106),Z1934,Z1934⟩,⟨Z2870,Z6159,Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3813,Z7852,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1294,(R Z5233 u84 84),Z1294,Z1294⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5660,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z3017 u106 106),(R Z6559 u34 34),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4759 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5339,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5769 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,(R Z6837 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R Z7135 u34 34),(R u65 Z66 65)⟩,⟨Z922,(R (R Z5066 u84 84) u106 106),Z922,Z922⟩,⟨Z1789,(R (R Z5477 u102 102) u112 112),Z1789,Z1789⟩,⟨(R u113 Z2732 113),(R Z5988 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z272,Z3649,(R Z7635 u94 94),Z272⟩,⟨(R Z1154 u24 24),(R (R Z5161 u102 102) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2063 104),Z5575,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2900 88),Z6286,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z455,Z3849,Z455,Z455⟩,⟨Z1330,(R Z5260 u84 84),Z1330,Z1330⟩,⟨Z2318,Z5701,Z2318,Z2318⟩,⟨Z3068,Z6624,Z3068,Z3068⟩⟩,⟨⟨Z694,(R Z4790 u102 102),Z694,Z694⟩,⟨(R Z1497 u94 94),Z5365,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),(R Z6891 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R Z7349 u94 94),(R u65 Z128 65)⟩,⟨Z990,Z5090,Z990,Z990⟩,⟨(R u44 Z1827 44),(R Z5504 u112 112),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2773,Z6052,Z2773,Z2773⟩⟩,⟨⟨(R u15 Z305 15),Z3703,(R (R Z7688 u34 34) u94 94),(R u15 Z305 15)⟩,⟨(R u88 Z1224 88),(R Z5183 u112 112),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2122,(R Z5601 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z6436,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4209 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1387,(R (R Z5282 u84 84) u102 102),Z1387,Z1387⟩,⟨Z2348,(R Z5722 u102 102),Z2348,Z2348⟩,⟨Z3119,Z6716,Z3119,Z3119⟩⟩,⟨⟨(R Z723 u94 94),Z4818,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1515,(R Z5389 u102 102),Z1515,Z1515⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z5816 u102 102),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3261 127),Z6969,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3542,Z7432,(R Z189 u76 76)⟩,⟨Z1058,Z5116,Z1058,Z1058⟩,⟨Z1892,Z5532,Z1892,Z1892⟩,⟨(R u63 Z2808 63),Z6100,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3760,(R Z7745 u34 34),(R Z374 u24 24)⟩,⟨Z1264,(R Z5206 u84 84),Z1264,Z1264⟩,⟨Z2155,(R Z5636 u106 106),Z2155,Z2155⟩,⟨Z2988,(R (R Z6496 u34 34) u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z4595 u102 102) u106 106),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1405,(R (R Z5307 u84 84) u112 112),Z1405,Z1405⟩,⟨Z2364,Z5745,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6775,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4857,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5414 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),(R Z5841 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3297 127),(R Z7000 u34 34),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R Z7108 u34 34),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4894 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2694,(R Z5865 u112 112),Z2694,Z2694⟩⟩,⟨⟨Z247,Z3613,(R Z7586 u94 94),Z247⟩,⟨(R u82 Z1108 82),Z5145,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z5558 u102 102),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6168,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z420 1),Z3823,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1301,(R (R Z5238 u84 84) u102 102),Z1301,Z1301⟩,⟨(R u44 Z2254 44),(R Z5665 u106 106),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3031 63),(R Z6564 u34 34),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4767,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,Z5350,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5773 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,(R Z6844 u34 34),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,Z7162,(R u65 Z70 65)⟩,⟨Z960,Z5076,Z960,Z960⟩,⟨Z1799,Z5485,Z1799,Z1799⟩,⟨(R u113 Z2743 113),Z5996,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z284,Z3665,(R Z7642 u94 94),Z284⟩,⟨(R u88 Z1161 88),(R Z5165 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5582 u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6310 u34 34),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u12 Z471 12),Z3866,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1343,(R (R Z5264 u84 84) u112 112),Z1343,Z1343⟩,⟨Z2328,Z5705,Z2328,Z2328⟩,⟨Z3086,Z6664,Z3086,Z3086⟩⟩,⟨⟨Z702,Z4799,Z702,Z702⟩,⟨Z1503,Z5371,Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),(R Z6921 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z141,Z3517,(R Z7358 u34 34),Z141⟩,⟨(R (R Z996 u18 18) u24 24),Z5099,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1848,(R Z5512 u102 102),Z1848,Z1848⟩,⟨Z2781,(R Z6062 u34 34),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z328 79),Z3729,(R (R Z7694 u34 34) u94 94),(R u79 Z328 79)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5189 u112 112),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2133 u106 106),Z5607,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2956 113),(R Z6456 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4239 u84 84) u112 112),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1392,(R (R Z5288 u84 84) u112 112),Z1392,Z1392⟩,⟨Z2352,(R Z5728 u112 112),Z2352,Z2352⟩,⟨(R Z3123 u108 108),Z6727,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4824,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1519,(R Z5397 u106 106),Z1519,Z1519⟩,⟨Z2594,(R Z5821 u106 106),Z2594,Z2594⟩,⟨(R u63 Z3267 63),Z6979,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3559,(R Z7443 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1070 u81 81),Z5126,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z1897,Z5536,Z1897,Z1897⟩,⟨(R u63 Z2824 63),Z6120,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3764,(R Z7756 u34 34),(R (R Z378 u24 24) u40 40)⟩,⟨Z1273,(R Z5211 u84 84),Z1273,Z1273⟩,⟨Z2230,(R Z5643 u112 112),Z2230,Z2230⟩,⟨Z2992,(R Z6534 u34 34),Z2992,Z2992⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R (R Z4657 u106 106) u112 112),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨Z1409,(R Z5311 u84 84),Z1409,Z1409⟩,⟨Z2368,(R Z5749 u112 112),Z2368,Z2368⟩,⟨Z3177,(R Z6782 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z757 79),(R Z4864 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1619,Z5420,Z1619,Z1619⟩,⟨Z2647,(R Z5845 u106 106),Z2647,Z2647⟩,⟨Z3318,Z7032,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3397,Z7117,Z35⟩,⟨(R u82 Z908 82),Z4903,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1762 u106 106),Z5458,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2698 u84 84),(R Z5871 u112 112),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z260,Z3617,(R Z7591 u34 34),Z260⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z5150 u106 106),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R Z2002 u40 40),Z5564,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2888 104),(R Z6250 u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u82 Z1316 82),(R Z5246 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u44 Z2259 44),(R Z5678 u102 102),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,(R Z4772 u84 84),Z671,Z671⟩,⟨Z1471,Z5355,Z1471,Z1471⟩,⟨(R u49 Z2511 49),(R Z5779 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u94 94),Z6860,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,Z7172,(R u1 Z92 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5080,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1811,(R (R Z5490 u106 106) u112 112),Z1811,Z1811⟩,⟨Z2753,Z6019,Z2753,Z2753⟩⟩,⟨⟨Z294,Z3672,(R Z7648 u34 34),Z294⟩,⟨(R u88 Z1210 88),(R Z5172 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5586,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u49 Z2920 49),Z6336,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z484,Z3875,Z484,Z484⟩,⟨Z1367,(R Z5269 u84 84),Z1367,Z1367⟩,⟨Z2339,Z5711,Z2339,Z2339⟩,⟨Z3099,Z6696,Z3099,Z3099⟩⟩,⟨⟨Z710,(R Z4809 u112 112),Z710,Z710⟩,⟨Z1507,Z5376,Z1507,Z1507⟩,⟨(R u49 Z2543 49),(R Z5805 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),Z6931,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3524,Z7395,(R u12 Z149 12)⟩,⟨Z1044,(R Z5106 u102 102),Z1044,Z1044⟩,⟨(R u104 Z1856 104),Z5519,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2797,Z6068,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z340 79),Z3739,(R Z7728 u94 94),(R u79 Z340 79)⟩,⟨Z1235,(R Z5193 u84 84),Z1235,Z1235⟩,⟨(R u44 Z2139 44),(R (R Z5618 u102 102) u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2966,Z6480,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z550 79),Z4323,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1396,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1396,Z1396⟩,⟨Z2356,(R Z5733 u106 106),Z2356,Z2356⟩,⟨(R u63 Z3128 63),Z6735,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4836,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1525,(R Z5401 u106 106),Z1525,Z1525⟩,⟨(R u49 Z2609 49),(R Z5828 u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3271 63),(R Z6989 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3572,(R Z7450 u34 34),(R u1 Z211 1)⟩,⟨(R Z1075 u81 81),Z5130,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1917,Z5540,Z1917,Z1917⟩,⟨(R u127 Z2841 127),(R Z6131 u34 34),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3771,(R Z7764 u34 34),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1283 u81 81),(R Z5221 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2237 u108 108),Z5650,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3004,(R Z6539 u34 34),Z3004,Z3004⟩⟩,⟨⟨Z618,(R Z4680 u112 112),Z618,Z618⟩,⟨(R u12 Z1413 12),(R Z5323 u112 112),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2372,(R (R Z5754 u102 102) u106 106),Z2372,Z2372⟩,⟨Z3196,Z6816,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z761 15),(R Z4870 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1630 u24 24),(R Z5427 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2664,(R (R Z5849 u106 106) u112 112),Z2664,Z2664⟩,⟨Z3325,Z7055,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7081,(R u1 Z15 1)⟩,⟨(R u15 Z766 15),(R Z4883 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1655 u94 94),Z5432,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2670,(R Z5857 u112 112),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z227 65),Z3589,Z7487,(R u65 Z227 65)⟩,⟨Z1096,Z5137,Z1096,Z1096⟩,⟨Z1923,Z5549,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6148,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3799,Z7817,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1289,(R (R Z5226 u84 84) u102 102),Z1289,Z1289⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5655,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z3014 u106 106),(R Z6555 u34 34),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z634 15),Z4756,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1433,(R Z5333 u106 106),Z1433,Z1433⟩,⟨(R (R Z2398 u102 102) u112 112),Z5762,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3201,Z6827,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R Z7131 u34 34),(R u65 Z63 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5062 u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1786,(R Z5469 u112 112),Z1786,Z1786⟩,⟨(R u49 Z2719 49),Z5968,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z268,Z3644,Z7628,Z268⟩,⟨Z1142,(R (R Z5158 u102 102) u106 106),Z1142,Z1142⟩,⟨(R u104 Z2010 104),(R Z5570 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2897 104),Z6264,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3843,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1324,(R Z5257 u84 84),Z1324,Z1324⟩,⟨Z2295,(R Z5692 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z6616,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,(R Z4782 u84 84),Z690,Z690⟩,⟨(R Z1494 u94 94),Z5362,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),(R (R Z5792 u102 102) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),Z6883,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z7332 u94 94),(R u65 Z118 65)⟩,⟨Z978,Z5087,Z978,Z978⟩,⟨Z1817,Z5496,Z1817,Z1817⟩,⟨Z2767,Z6038,Z2767,Z2767⟩⟩,⟨⟨(R Z299 u102 102),Z3697,Z7684,(R Z299 u102 102)⟩,⟨(R u88 Z1218 88),(R Z5177 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2105,Z5597,Z2105,Z2105⟩,⟨(R u113 Z2940 113),(R Z6410 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3885,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1376,(R (R (R Z5278 u84 84) u102 102) u106 106),Z1376,Z1376⟩,⟨Z2344,(R (R Z5718 u102 102) u106 106),Z2344,Z2344⟩,⟨Z3112,Z6712,Z3112,Z3112⟩⟩,⟨⟨(R Z720 u94 94),Z4815,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1512,(R Z5384 u102 102),Z1512,Z1512⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z5813 u102 102) u112 112),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3258 127),(R Z6960 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3538,Z7421,(R u12 Z161 12)⟩,⟨Z1052,Z5113,Z1052,Z1052⟩,⟨Z1871,(R Z5528 u112 112),Z1871,Z1871⟩,⟨(R Z2804 u102 102),Z6092,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z349,Z3756,(R Z7739 u34 34),Z349⟩,⟨Z1259,(R (R Z5201 u84 84) u106 106),Z1259,Z1259⟩,⟨(R u44 Z2148 44),(R Z5633 u106 106),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2984,Z6492,Z2984,Z2984⟩⟩,⟨⟨(R Z562 u76 76),(R Z4525 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1402 12),(R Z5302 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2361,(R Z5739 u112 112),Z2361,Z2361⟩,⟨(R u127 Z3154 127),Z6746,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4849,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5411,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R Z5838 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3292 127),(R Z6997 u34 34),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7104,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R Z4888 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z5862,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3598,Z7577,(R u65 Z238 65)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z5141 u106 106),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z1944,(R (R Z5555 u102 102) u112 112),Z1944,Z1944⟩,⟨(R Z2880 u40 40),Z6160,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z406,Z3814,Z406,Z406⟩,⟨Z1295,(R Z5235 u84 84),Z1295,Z1295⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5661,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3018,(R Z6560 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),(R Z4761 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5341,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5770 u106 106) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,(R Z6839 u34 34),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3451,(R Z7136 u34 34),(R u82 (R u65 Z67 65) 82)⟩,⟨Z935,(R (R Z5069 u84 84) u112 112),Z935,Z935⟩,⟨Z1791,(R Z5479 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R Z5990 u34 34),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z275,Z3651,(R Z7639 u94 94),Z275⟩,⟨(R u88 Z1156 88),(R Z5162 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2066 104),Z5579,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6288,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R u82 Z1334 82),(R (R Z5261 u84 84) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2319,(R Z5702 u112 112),Z2319,Z2319⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨Z695,(R Z4792 u106 106),Z695,Z695⟩,⟨Z1499,(R Z5366 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),Z6900,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3508,(R Z7351 u94 94),(R u65 Z129 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z5091,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1828,(R Z5505 u112 112),Z1828,Z1828⟩,⟨Z2775,Z6055,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R (R Z7689 u34 34) u94 94),(R u15 Z308 15)⟩,⟨(R u88 Z1228 88),Z5186,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2125,(R Z5604 u112 112),Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z6452 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,(R Z4211 u84 84),Z512,Z512⟩,⟨Z1388,(R (R Z5283 u84 84) u102 102),Z1388,Z1388⟩,⟨Z2349,(R Z5723 u102 102),Z2349,Z2349⟩,⟨(R Z3120 u108 108),Z6719,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4819 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1516,(R Z5390 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R Z5817 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3263 127),(R Z6971 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3543,(R (R Z7434 u34 34) u94 94),(R Z190 u84 84)⟩,⟨Z1059,(R Z5120 u106 106),Z1059,Z1059⟩,⟨Z1893,(R Z5533 u102 102),Z1893,Z1893⟩,⟨(R u63 Z2811 63),Z6106,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3761,(R Z7746 u34 34),(R Z375 u40 40)⟩,⟨Z1265,(R Z5207 u84 84),Z1265,Z1265⟩,⟨Z2189,(R Z5637 u106 106),Z2189,Z2189⟩,⟨Z2989,(R Z6520 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4605 u102 102) u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1406 12),(R (R Z5308 u84 84) u112 112),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2365,Z5746,Z2365,Z2365⟩,⟨(R u127 Z3165 127),Z6777,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4858,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5415,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),(R Z5842 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3299 127),Z7008,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,Z7114,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4898 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5455 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2695 u84 84),Z5868,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z249,Z3614,(R Z7587 u94 94),Z249⟩,⟨(R u82 Z1109 82),Z5146,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1977,(R Z5559 u106 106),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),Z6234,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3826,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1304,(R (R Z5240 u84 84) u106 106),Z1304,Z1304⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5671,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u63 Z3036 63),(R Z6566 u34 34),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4768 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1454,Z5352,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5774,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,(R Z6845 u34 34),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3458,Z7168,(R u82 (R u65 Z71 65) 82)⟩,⟨Z961,Z5077,Z961,Z961⟩,⟨Z1800,Z5486,Z1800,Z1800⟩,⟨(R u113 Z2744 113),Z6000,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z285,Z3666,(R Z7643 u34 34),Z285⟩,⟨(R u88 Z1162 88),(R Z5168 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5583 u112 112),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6311 u34 34),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u12 Z472 12),Z3868,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1356,(R Z5265 u84 84),Z1356,Z1356⟩,⟨Z2329,Z5707,Z2329,Z2329⟩,⟨(R u44 Z3087 44),Z6672,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z704,Z4800,Z704,Z704⟩,⟨Z1504,Z5372,Z1504,Z1504⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5801 u102 102) u106 106),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3250 127),(R Z6922 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3519,(R Z7360 u34 34),(R u12 Z146 12)⟩,⟨Z1023,Z5103,Z1023,Z1023⟩,⟨(R u104 Z1850 104),(R Z5514 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2788,(R Z6063 u34 34),Z2788,Z2788⟩⟩,⟨⟨(R u79 Z331 79),Z3730,(R (R Z7695 u34 34) u94 94),(R u79 Z331 79)⟩,⟨(R u88 Z1232 88),Z5190,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2134 u106 106),(R Z5610 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2958 113),Z6463,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4277 u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1393,(R Z5291 u84 84),Z1393,Z1393⟩,⟨Z2353,Z5730,Z2353,Z2353⟩,⟨Z3124,Z6728,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z735 15),Z4825,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1520,(R Z5398 u106 106),Z1520,Z1520⟩,⟨(R u49 Z2596 49),(R Z5822 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3268 63),Z6980,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z194,Z3560,(R Z7444 u34 34),Z194⟩,⟨(R Z1071 u81 81),Z5127,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z1911,Z5537,Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6124,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3765,(R Z7757 u34 34),(R (R Z379 u24 24) u40 40)⟩,⟨Z1277,(R Z5214 u84 84),Z1277,Z1277⟩,⟨Z2231,(R Z5647 u112 112),Z2231,Z2231⟩,⟨Z2995,(R Z6535 u34 34),Z2995,Z2995⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),(R (R Z4659 u106 106) u112 112),(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨(R u12 Z1410 12),(R Z5312 u84 84),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2369,Z5750,Z2369,Z2369⟩,⟨Z3190,(R Z6783 u34 34),Z3190,Z3190⟩⟩,⟨⟨Z758,Z4866,Z758,Z758⟩,⟨(R Z1627 u24 24),(R Z5422 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,(R Z5846 u106 106),Z2652,Z2652⟩,⟨Z3319,Z7034,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3399,(R (R Z7118 u34 34) u94 94),(R u1 Z36 1)⟩,⟨(R u82 Z910 82),(R Z5058 u84 84),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5460 u112 112),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2699 u84 84),Z5872,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z261,Z3618,(R Z7593 u34 34),Z261⟩,⟨(R u88 Z1118 88),Z5151,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u104 Z2004 104),(R Z5566 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2889 88),(R Z6254 u34 34),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,(R Z5247 u84 84),Z1317,Z1317⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5679 u102 102),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u127 Z3050 127),Z6572,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z676,(R Z4773 u84 84),Z676,Z676⟩,⟨Z1473,(R Z5356 u106 106),Z1473,Z1473⟩,⟨(R u49 Z2515 49),(R Z5783 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3228 u94 94),Z6878,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R Z7296 u94 94),(R u1 Z104 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5081 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1812,(R Z5491 u106 106),Z1812,Z1812⟩,⟨Z2755,Z6020,Z2755,Z2755⟩⟩,⟨⟨(R Z295 u102 102),Z3680,(R Z7649 u34 34),(R Z295 u102 102)⟩,⟨(R u88 Z1211 88),(R Z5173 u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z6339,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z491,Z3878,Z491,Z491⟩,⟨Z1369,(R (R Z5270 u84 84) u106 106),Z1369,Z1369⟩,⟨Z2340,(R Z5713 u112 112),Z2340,Z2340⟩,⟨Z3101,Z6700,Z3101,Z3101⟩⟩,⟨⟨Z712,Z4810,Z712,Z712⟩,⟨Z1508,(R Z5378 u112 112),Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R (R Z5807 u102 102) u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),Z6934,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3525,Z7396,(R u12 Z150 12)⟩,⟨Z1045,(R Z5108 u106 106),Z1045,Z1045⟩,⟨(R u104 Z1857 104),Z5520,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2800 u102 102),Z6072,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3742,(R Z7730 u94 94),(R u79 Z341 79)⟩,⟨Z1236,(R Z5195 u84 84),Z1236,Z1236⟩,⟨(R u44 Z2140 44),(R (R Z5621 u102 102) u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2971,Z6482,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z551 79),Z4375,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u12 Z1397 12),(R (R Z5295 u84 84) u106 106),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2357,(R (R Z5734 u106 106) u112 112),Z2357,Z2357⟩,⟨(R u63 Z3140 63),Z6736,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4837,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,(R Z5402 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2610 49),(R Z5832 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3272 63),(R Z6990 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3575,(R Z7451 u34 34),(R u1 Z213 1)⟩,⟨Z1076,(R Z5131 u106 106),Z1076,Z1076⟩,⟨(R Z1918 u102 102),Z5541,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6132 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3773,(R Z7765 u34 34),(R u88 Z391 88)⟩,⟨(R Z1285 u81 81),(R Z5222 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2238 u108 108),Z5651,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3006,(R Z6540 u34 34),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z621 15),(R Z4693 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u12 Z1414 12),Z5327,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2384,(R Z5755 u102 102),Z2384,Z2384⟩,⟨Z3197,Z6817,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4872 u102 102) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1631 u24 24),Z5428,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2665,(R Z5850 u106 106),Z2665,Z2665⟩,⟨Z3326,(R Z7057 u94 94),Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34808 ok34808)
