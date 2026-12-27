import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s33545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 945853783786012708) (lf 57349)) (node (lf 10994736874783047434250) (lf 1135020368882270286) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1974417) (lf 8043645202929371578414) (lf 1974417) (lf 1974417)) (node (lf 16712114405) (lf 127556168073266) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731907719) (lf 783715955024183312) (lf 1044956070969835558) (lf 9731907719)) (node (lf 31339772698647) (lf 7084369458605781860368) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825607806998102042) (lf 9150566944242804670516) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727732084845) (lf 801715503818375176) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 117660831105064) (lf 945857084065988664) (lf 1237015)) (node (lf 1581213) (lf 8264952078723155656732) (lf 1581213) (lf 1581213)) (node (lf 1876163) (lf 9150548936441364922432) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 5905874956) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 1116992774085738550) (lf 1269903) (lf 1269903)) (node (lf 48933166964805) (lf 1080963973643681832) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441600868452) (lf 74774039224328) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3473719) (lf 882803388063301652) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335431) (lf 3260781) (lf 107758045659172) (lf 1335431)) (node (lf 1974447) (lf 1135026963804553306) (lf 1974447) (lf 1974447)) (node (lf 16309248211) (lf 9298122879135705120814) (lf 16309248211) (lf 16309248211)) (node (lf 16712130803) (lf 1098986074036666436) (lf 16712130803) (lf 16712130803))) (node (node (lf 1206973497100812292) (lf 1008895936393117712) (lf 909834881834975274) (lf 1206973497100812292)) (node (lf 135801968418983) (lf 8855337954478412857360) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 9150449851752004452406) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 882780298319052808) (lf 1056887) (lf 1056887))) (node (node (lf 12349341846) (lf 900815593925050414) (lf 945863679793578052) (lf 12349341846)) (node (lf 1441187619047669792) (lf 7600923335263932383260) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564549) (lf 9150512912042392404040) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 101160975794188) (lf 3490065) (lf 3490065))) (node (node (lf 15100813469) (lf 900825483422752832) (lf 15100813469) (lf 15100813469)) (node (lf 128106595131529) (lf 1080969471201902632) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040714415) (lf 6376062988) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 101162317971476) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 120952453791780) (lf 4630683653)) (node (lf 102816619602099) (lf 7379400270195359711248) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254355) (lf 7084387492795500675124) (lf 65426915254355) (lf 65426915254355)) (node (lf 13872496543863466033208) (lf 1098993770618060882) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 7305793456577180106802) (lf 11745222791)) (node (lf 66524816023593) (lf 9298140877041540218896) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 7379562422871689527354) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 9002893888271801679880) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 878307492533633076) (lf 1099005865715728454) (lf 14698111123)) (node (lf 1663171) (lf 8855364982673246896156) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 8043744299713359953998) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 91262015537172) (lf 3195173) (lf 3195173))) (node (node (lf 10773348921001831055364) (lf 1080969471201902627) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 1008923970718318632) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255348851) (lf 120952655151124) (lf 8255348851) (lf 8255348851)) (node (lf 3457353) (lf 120952453791764) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 7748434242956652068902) (lf 11208351879)) (node (lf 31339638464533) (lf 1080943082922639376) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882121) (lf 8265042163909842763828) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056315) (lf 74768132964360) (lf 2056315) (lf 2056315))) (node (node (lf 3422740499) (lf 1135014318951071772) (lf 1099005864373551154) (lf 3422740499)) (node (lf 11585104751532957909018) (lf 1008892084880736284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450695256) (lf 7600959383852160712768) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050873) (lf 2416082956) (lf 17249050873) (lf 17249050873))) (node (node (lf 270363) (lf 837769597188259894) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 1135002771930857512) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621449416) (lf 9150666042126304673878) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244331) (lf 882796790993436692) (lf 3244331) (lf 3244331))) (node (node (lf 1035923583015338118) (lf 1080973872671359048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893197967) (lf 7084360467899201519662) (lf 13893197967) (lf 13893197967)) (node (lf 66528306159669) (lf 801731999512805414) (lf 66528306159669) (lf 66528306159669)) (node (lf 3277139) (lf 127554489204772) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 90119) (lf 3375457) (lf 97863783039012) (lf 90119)) (node (lf 25841409253391) (lf 1008923977362178134) (lf 25841409253391) (lf 25841409253391)) (node (lf 1080987069697294480) (lf 9298023799943902789678) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 139104664461493) (lf 891820484734795844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13490069641) (lf 837759150552727568) (lf 1098969576329019430) (lf 13490069641)) (node (lf 65424633258023) (lf 8264979093723850162192) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 9298167918430513791028) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 127552475922440) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237127) (lf 123151745310760) (lf 1044956072177795128) (lf 1237127)) (node (lf 2072733) (lf 7084369465202851627036) (lf 2072733) (lf 2072733)) (node (lf 1892547) (lf 9150566950839874437184) (lf 1892547) (lf 1892547)) (node (lf 3490055) (lf 801731996492808204) (lf 3490055) (lf 3490055))) (node (node (lf 1564823) (lf 878307492936286266) (lf 1564823) (lf 1564823)) (node (lf 1477229061188665412) (lf 900822184887795752) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7584211023) (lf 12818087948) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 97862440861716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3375473) (lf 909835981346619428) (lf 1335443)) (node (lf 1974417) (lf 1117015863829921888) (lf 1974417) (lf 1974417)) (node (lf 14832787653) (lf 9150593962542034059310) (lf 14832787653) (lf 14832787653)) (node (lf 16577880279) (lf 127558315720774) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 1080971122617221136) (lf 107759387836458) (lf 1171471)) (node (lf 9076653869361651826838) (lf 8043708236831480463376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846287716380) (lf 8855337975369133785142) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1007727) (lf 7305712368694143107080) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 963865988708352046) (lf 107759388000324) (lf 1269787)) (node (lf 1581241) (lf 8855301932278463594524) (lf 1581241) (lf 1581241)) (node (lf 15638241477) (lf 8855401035659521736776) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 891820483057057804) (lf 3293461) (lf 3293461))) (node (node (lf 15100813457) (lf 927847081589628992) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 963880277192015912) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723713644) (lf 7248535564) (lf 202317723713644) (lf 202317723713644)) (node (lf 3227973) (lf 107758045659156) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3473785) (lf 127558113525796) (lf 1105927)) (node (lf 6863008549520194945170) (lf 8855139796094808195088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426915254295) (lf 9150422829054728552500) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775554745) (lf 7248535640) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1187857) (lf 900827138327379996) (lf 882803390747803698) (lf 1187857)) (node (lf 136901614297269) (lf 9150666003643397701648) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810589) (lf 8265006138411358617658) (lf 1810589) (lf 1810589)) (node (lf 9445859000902036996286) (lf 9002902895471056437256) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 963869287243235380) (lf 120953527566424) (lf 8043618171440365453450)) (node (lf 1459205866317692932) (lf 9150548916650155622428) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15503777959) (lf 8265123242996786741326) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 107756703219732) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 1116998268757737507) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 1008926169741606952) (lf 14832722117) (lf 14832722117)) (node (lf 7718199347) (lf 7248535572) (lf 7718199347) (lf 7718199347)) (node (lf 3244363) (lf 1098999263142838292) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 3506559) (lf 801732000385220646) (lf 13356032135)) (node (lf 11363446580124630417428) (lf 7084333429808762830864) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1549304248956297302) (lf 8043708256622689763380) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255135803) (lf 127552475725832) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 102265520603176) (lf 882806687940509752) (lf 12013756563)) (node (lf 16845856923) (lf 6641611578635998052380) (lf 16845856923) (lf 16845856923)) (node (lf 12987084341976450662432) (lf 8855337980866691924032) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249018081) (lf 107756703088652) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 900819991971561526) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 927840484519739432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960491) (lf 9150666044325327929434) (lf 7449960491) (lf 7449960491)) (node (lf 3359023) (lf 127554489204756) (lf 3359023) (lf 3359023))) (node (node (lf 22542605918217) (lf 1117002671837872200) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843407) (lf 9150395804158429397038) (lf 1843407) (lf 1843407)) (node (lf 66528306044981) (lf 127556167974950) (lf 66528306044981) (lf 66528306044981)) (node (lf 3539287) (lf 101158828195876) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 101160975794212) (lf 77978150488493595035746308)) (node (lf 11142328850567594819598) (lf 1117010368419266646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026183699) (lf 9150485876150976970798) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023543) (lf 107758045659199) (lf 2023543) (lf 2023543))) (node (node (lf 5033271307) (lf 878307490117713936) (lf 1098976173398310954) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 8043645186436697161744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 7084387493895012302902) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025498824900700) (lf 6567788562548890320904) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429642899) (lf 138549404860456) (lf 7453376426261984362564) (lf 14429642899)) (node (lf 516155) (lf 8855256896282189807644) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 9298167925027583557696) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 127554489204748) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 981886984287633466) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 1008908577555300392) (lf 13490512069) (lf 13490512069)) (node (lf 16175194347) (lf 105015708942348) (lf 16175194347) (lf 16175194347)) (node (lf 3506491) (lf 1098976173398310932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3482023) (lf 1098987168514752548) (lf 872488965)) (node (lf 30240126951443) (lf 1117024659922944112) (lf 30240126951443) (lf 30240126951443)) (node (lf 134155184259268) (lf 6863008549512073887796) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577650871) (lf 990902975072010314) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 1135014318145765392) (lf 7248478250) (lf 5301739535)) (node (lf 31339772813353) (lf 8043744265628499492880) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810651) (lf 8265069186607118663734) (lf 1810651) (lf 1810651)) (node (lf 115457138689183988937637950) (lf 9002812823478508863496) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127827) (lf 1080959579020197934) (lf 1099005865581510724) (lf 6107127827)) (node (lf 12953526433) (lf 7896107269240841109532) (lf 12953526433) (lf 12953526433)) (node (lf 7449927751) (lf 9150566955237920948296) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 108857557303308) (lf 3490077) (lf 3490077))) (node (node (lf 319523) (lf 981890277923356707) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 1117002666804314152) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194345) (lf 105014500835348) (lf 16175194345) (lf 16175194345)) (node (lf 3162439) (lf 909835981346619412) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 134148204101668) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 819734300642836496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 8043645206227906461748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238713) (lf 120953527591004) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1224996691971784712) (lf 981874339434151964) (lf 9002902918560800620594) (lf 1224996691971784712)) (node (lf 12953526453) (lf 810733698323644444) (lf 12953526453) (lf 12953526453)) (node (lf 778327) (lf 8265042167208377647162) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 1044950571398348808) (lf 8658067553) (lf 8658067553))) (node (node (lf 18143888187405) (lf 1008905283517022260) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646789) (lf 9150566931048665137180) (lf 1646789) (lf 1646789)) (node (lf 136905372803301) (lf 9298167932724164952142) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 5905874964) (lf 3326247) (lf 3326247))) (node (node (lf 30239724199943) (lf 1135014321366990912) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028197556295) (lf 1080987063388209192) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 107758515421220) (lf 16443662515) (lf 16443662515)) (node (lf 3359055) (lf 91262283989028) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133315338247) (lf 100066497421366) (lf 1044936279760240678) (lf 40133315338247)) (node (lf 134702591025331) (lf 7084360451406527102992) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 9298086853637220974644) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 801715503818244104) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004465171) (lf 107215269134376) (lf 891813887195267128) (lf 29139004465171)) (node (lf 12953542813) (lf 7600842270470639566876) (lf 12953542813) (lf 12953542813)) (node (lf 876645) (lf 8043708263219759530048) (lf 876645) (lf 876645)) (node (lf 9482761497348356702400) (lf 15569420300) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 778255) (lf 963870386754863158) (lf 778255) (lf 778255)) (node (lf 118210990497927) (lf 1080962874132037672) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 9298276029010826690656) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 101158828195860) (lf 3522863) (lf 3522863))) (node (node (lf 1333096278779019300) (lf 981897981551394894) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 13893181585) (lf 8264961095818015064110) (lf 13893181585) (lf 13893181585)) (node (lf 13724936103172250681396) (lf 1098969576328912934) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3293529) (lf 115454224187428) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1098979471933243428) (lf 1335429)) (node (lf 131403384938639) (lf 1008926176385433690) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512453668770955282) (lf 9150512897748741242926) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 127556502937668) (lf 8121147447) (lf 8121147447))) (node (node (lf 111061010333835) (lf 963859940119330832) (lf 127555697311786) (lf 111061010333835)) (node (lf 135802102669491) (lf 9298023783451228373008) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 7896071254737473241142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050845) (lf 747672310840082440) (lf 17249050845) (lf 17249050845))) (node (node (lf 12416376969) (lf 819750800632234030) (lf 7748542345840383574084) (lf 12416376969)) (node (lf 1564859) (lf 7896044218846057807900) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 7896134315027861192776) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 127555294609420) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 1080971125435793466) (lf 6509830161) (lf 6509830161)) (node (lf 13490512009) (lf 927847081589604392) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 111057050353676) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 945857082320945172) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 111057922768932) (lf 1409392645)) (node (lf 63225878470707) (lf 1135043456478969976) (lf 63225878470707) (lf 63225878470707)) (node (lf 134155184259268) (lf 8264961099116549947444) (lf 134155184259268) (lf 134155184259268)) (node (lf 66528305946681) (lf 990907373118521426) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 828760193877082162) (lf 9731956871)) (node (lf 66524279136297) (lf 9298122862643030704144) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 8855401025763917086774) (lf 14832853149) (lf 14832853149)) (node (lf 2056439) (lf 9002839845076273135624) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 837768497676632116) (lf 127556637098054) (lf 10537361547)) (node (lf 614467) (lf 9150485866255372320796) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 9298167929425630068808) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 15569977356) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 1008911876090232867) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 1008919572671741992) (lf 15772278987) (lf 15772278987)) (node (lf 1974505) (lf 108858027065364) (lf 1974505) (lf 1974505)) (node (lf 3293511) (lf 111056580591636) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 127554489237542) (lf 9597689991)) (node (lf 64325255864371) (lf 927820693310341136) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 9298023803242437673012) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 134155989409908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 1098976173398622258) (lf 1204243)) (node (lf 1531963) (lf 900805692213231644) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 8043708259921224646714) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 9003001974662858768392) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875817996) (lf 1080962874132160564) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1613957) (lf 810743593928343592) (lf 1613957) (lf 1613957)) (node (lf 1117024664621465828) (lf 8855419057754612645974) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506473) (lf 134148203511828) (lf 3506473) (lf 3506473))) (node (node (lf 100617059360903) (lf 981894683016511560) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 1135039055815114792) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 15571083300) (lf 16846315699) (lf 16846315699)) (node (lf 3490127) (lf 891803990382395428) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40134926016521) (lf 734172510832263184) (lf 882796793678037030) (lf 40134926016521)) (node (lf 1499191) (lf 8264952072126085890064) (lf 1499191) (lf 1499191)) (node (lf 67626072629275) (lf 9150548929844295155764) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250171) (lf 127552475791368) (lf 16846250171) (lf 16846250171))) (node (node (lf 1243022086335799314) (lf 109964249595944) (lf 1044946176572997688) (lf 1243022086335799314)) (node (lf 16980074653) (lf 7379508363183486566428) (lf 16980074653) (lf 16980074653)) (node (lf 106994141370981130044981282) (lf 9298086860234290741312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 101158828146700) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 1008906383028650038) (lf 1319055) (lf 1319055)) (node (lf 8486430125394151096454) (lf 864791188308672552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314408036) (lf 74773166194696) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 5905924116) (lf 3424565) (lf 3424565))) (node (node (lf 32438747488267) (lf 1080977173353726030) (lf 32438747488267) (lf 32438747488267)) (node (lf 1974473) (lf 8264979110216524578862) (lf 1974473) (lf 1974473)) (node (lf 16712114419) (lf 120952655151146) (lf 16712114419) (lf 16712114419)) (node (lf 3440987) (lf 134148203560996) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90117) (lf 3277149) (lf 97862440861732) (lf 90117)) (node (lf 10994736881380117200906) (lf 981902377450422358) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16175079625) (lf 8265006131814288850990) (lf 16175079625) (lf 16175079625)) (node (lf 136905641205941) (lf 127558315556914) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13490004103) (lf 810737552788455440) (lf 990883184735125542) (lf 13490004103)) (node (lf 65424767508519) (lf 8264961079325340647440) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 9298140896832749518900) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019293) (lf 882780298319003656) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5838659591) (lf 119857706909736) (lf 127555697573944) (lf 5838659591)) (node (lf 2072769) (lf 8855247889082935050268) (lf 2072769) (lf 2072769)) (node (lf 1876131) (lf 9298122889031309770816) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 120952453365772) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 1135007172595253302) (lf 1564827) (lf 1564827)) (node (lf 40136939708425) (lf 1116992771199516712) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1098953083654496264) (lf 1957999) (lf 1957999)) (node (lf 3506487) (lf 891810587452260372) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597575) (lf 3309933) (lf 127556502716452) (lf 1597575)) (node (lf 16174817455) (lf 1135026965952036954) (lf 16174817455) (lf 16174817455)) (node (lf 14698569875) (lf 8855419035764380090414) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 1098986069003329604) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206980094371930122) (lf 1008885487811190800) (lf 945863679390810154) (lf 1206980094371930122)) (node (lf 7010591510958326464662) (lf 9150485859658302554128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 9298023804341949300790) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 127552475971592) (lf 1056879) (lf 1056879))) (node (node (lf 12349259912) (lf 900827139535339566) (lf 1044950575424880708) (lf 12349259912)) (node (lf 1441222253865320504) (lf 7896071240443822080028) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7852564517) (lf 9298086864632337252424) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 127555697311756) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 900827140743299136) (lf 1319057) (lf 1319057)) (node (lf 15638012041) (lf 1116998268757737512) (lf 15638012041) (lf 15638012041)) (node (lf 8855513644349823500462) (lf 120952655151116) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 1098979471933243412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 15569977380) (lf 4630814725)) (node (lf 133602945179827) (lf 7600761199080276983824) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587159) (lf 7896044232040197341236) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710259286072) (lf 15570034776) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 7748515314347014651954) (lf 13892706439)) (node (lf 11511056563710617616424) (lf 8855446040869469945872) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16980386013) (lf 7600923351756606799930) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 891787498916200456) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 900827139937992756) (lf 1044956073385754698) (lf 12550627467)) (node (lf 1728707) (lf 9150512887853136592924) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 8265105228598277226574) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 2818867220) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 1080969474624847936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 1080981565829988392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 15570821140) (lf 7852679251) (lf 7852679251)) (node (lf 3539273) (lf 15569977364) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 801731999043043366) (lf 13355835527)) (node (lf 64325255864357) (lf 1116971880478474256) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769417) (lf 8855337974269622157364) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615731) (lf 74769206706184) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570453523) (lf 95668450738216) (lf 1098976173398786098) (lf 5570453523)) (node (lf 11585104751532957843482) (lf 1080949679992406044) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600517664) (lf 7896107289032050409536) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249050865) (lf 91262015406092) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 864791194952532022) (lf 270359) (lf 270359)) (node (lf 56630687883271) (lf 819754091852234792) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925227) (lf 9298276023513268551766) (lf 1925227) (lf 1925227)) (node (lf 3260715) (lf 945847186716147732) (lf 3260715) (lf 3260715))) (node (node (lf 1035927981061849222) (lf 1080973869248479299) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 7600869301964008489006) (lf 16040714439) (lf 16040714439)) (node (lf 68727329415221) (lf 860288695038050342) (lf 68727329415221) (lf 68727329415221)) (node (lf 3359063) (lf 91266713174052) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 1098976173398310948) (lf 155655)) (node (lf 61026049810471) (lf 1080981569252753494) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 7896107279136445759534) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 909834883244310596) (lf 16980549813) (lf 16980549813))) (node (node (lf 900799099506311300) (lf 864770297587589136) (lf 828760191729549354) (lf 900799099506311300)) (node (lf 65424633258007) (lf 7379562399781945344016) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 9150666023434607001652) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619420) (lf 74774038741000) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1499287) (lf 123158389325864) (lf 990893080339775544) (lf 1499287)) (node (lf 1135012671697354908) (lf 7379517370382741323804) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1892515) (lf 9298140903429819285568) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 828753594659684364) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 900827140340645946) (lf 1826967) (lf 1826967)) (node (lf 1477220814650114056) (lf 927843783054671912) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584210991) (lf 105014500835340) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 990889780730806292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3408241) (lf 108857557303332) (lf 1597587)) (node (lf 131954281660560) (lf 1117015865977405536) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443482323) (lf 9298167915131978907694) (lf 16443482323) (lf 16443482323)) (node (lf 16577880247) (lf 108858899685446) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973579) (lf 1116982327450206224) (lf 127556905418794) (lf 1140973579)) (node (lf 9076653868811560468630) (lf 8265069165716397735952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 9150485880549023481910) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 801715506368626696) (lf 974959) (lf 974959))) (node (node (lf 1946378259) (lf 981880387217866798) (lf 1098986069003272260) (lf 1946378259)) (node (lf 17248559289) (lf 9150449837458353291292) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 9298122893429356281928) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 945863679390810124) (lf 3326229) (lf 3326229))) (node (node (lf 15101075617) (lf 927848738507571264) (lf 15101075617) (lf 15101075617)) (node (lf 50033081278475) (lf 981894675969933352) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723052) (lf 134153237331980) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260741) (lf 127556502716436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 1098999263142838308) (lf 1006706695)) (node (lf 8929061901273753084066) (lf 9150287701274697891856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 65426781003847) (lf 7379562419573154644020) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456441) (lf 134148203995224) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9346855575561) (lf 927831143905607708) (lf 9002893911361545863218) (lf 9346855575561)) (node (lf 12953526455) (lf 9298239956233342550032) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 8855301948771138011194) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 909801897425715208) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 963877534721294388) (lf 134155988795480) (lf 1286173)) (node (lf 11953940559313576148996) (lf 9298122869240100470812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 8855419053356566134862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 108856349065236) (lf 3162407) (lf 3162407))) (node (node (lf 25841275035655) (lf 1116998271643877440) (lf 25841275035655) (lf 25841275035655)) (node (lf 1810629) (lf 1080983764853276712) (lf 1810629) (lf 1810629)) (node (lf 16577896691) (lf 134153237331988) (lf 16577896691) (lf 16577896691)) (node (lf 3260747) (lf 15570141204) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 9002812839971183280166) (lf 7305658333200028598407)) (node (lf 11363716797751741530148) (lf 9150368766067990708240) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549304248486510664) (lf 8265069185507607035956) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16980599027) (lf 1098953083653816328) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 105557411561507) (lf 1044942878038065208) (lf 14161240211)) (node (lf 138001260109979) (lf 6862972507520915324956) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 9150485886046581620800) (lf 15101304993) (lf 15101304993)) (node (lf 17249018049) (lf 108856348934156) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 900827140072210486) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 963869282075574312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266859) (lf 9298276025712291807322) (lf 8255266859) (lf 8255266859)) (node (lf 3408175) (lf 91266713174036) (lf 3408175) (lf 3408175))) (node (node (lf 31338833174537) (lf 1135017070347386952) (lf 31338833174537) (lf 31338833174537)) (node (lf 1974479) (lf 9297969756748374245422) (lf 1974479) (lf 1974479)) (node (lf 68727329300533) (lf 127554489671718) (lf 68727329300533) (lf 68727329300533)) (node (lf 3178841) (lf 107756703268900) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 990893079265738788) (lf 1106053)) (node (lf 11745419407) (lf 1135024764781297750) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668972421186) (lf 9298059828740921819182) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147507) (lf 107758515585092) (lf 8121147507) (lf 8121147507))) (node (node (lf 5033517067) (lf 900827137522073616) (lf 891813885987192874) (lf 5033517067)) (node (lf 93696104730989123407757334) (lf 8265006115321614434320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 9150422830154240180278) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599029) (lf 6789149491433807593480) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159239) (lf 138546787147816) (lf 891820484265033796) (lf 12282159239)) (node (lf 516151) (lf 9150404801462079504412) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 9150666030031676768320) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 1098969576328445964) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 1008908582051905594) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147973) (lf 1080966172666970152) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194343) (lf 107764957872140) (lf 16175194343) (lf 16175194343)) (node (lf 3522875) (lf 882806686598234132) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 945866977925742628) (lf 1409359877)) (node (lf 32439150206995) (lf 1117024662070427760) (lf 32439150206995) (lf 32439150206995)) (node (lf 14765670596) (lf 7084369478396991160372) (lf 14765670596) (lf 14765670596)) (node (lf 9150697582724241866934) (lf 127558315753546) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154239495) (lf 89620666974236) (lf 127558113525802) (lf 3154239495)) (node (lf 66524279136309) (lf 8265105194513416765456) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 9150512902146787754038) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 828737104132898824) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 1116988376039227438) (lf 1098986069003436100) (lf 6107127819)) (node (lf 1597507) (lf 8043681221830785957916) (lf 1597507) (lf 1597507)) (node (lf 7986798663) (lf 9298140907827865796680) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 127556636950540) (lf 3522845) (lf 3522845))) (node (node (lf 352291) (lf 981890282822516800) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 1135017065582231592) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194345) (lf 97862910623764) (lf 16175194345) (lf 16175194345)) (node (lf 3211591) (lf 127556636950548) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 801731996492840998) (lf 2617434119)) (node (lf 1482805) (lf 837748699420753936) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 8265006135112823734324) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956185273) (lf 15570821228) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1224996691971768328) (lf 981891931620196380) (lf 9002920932959310135346) (lf 1224996691971768328)) (node (lf 16711622837) (lf 819740897712603164) (lf 16711622837) (lf 16711622837)) (node (lf 778319) (lf 8855337977568157040698) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 127552476348424) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 1008913530995081268) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369576645) (lf 9150593952646429409308) (lf 15369576645) (lf 15369576645)) (node (lf 136904835899593) (lf 9298239990318203011150) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375401) (lf 120952453365780) (lf 3375401) (lf 3375401))) (node (node (lf 56628003266567) (lf 927851487487967304) (lf 56628003266567) (lf 56628003266567)) (node (lf 43435743043599) (lf 1117015860944044072) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 111057050353700) (lf 16577880275) (lf 16577880275)) (node (lf 3408207) (lf 801731996492808228) (lf 3408207) (lf 3408207)))) (node (node (node (lf 22541129293829) (lf 105564055560256) (lf 828753598149492774) (lf 22541129293829)) (node (lf 16443154611) (lf 7379508356586416799760) (lf 16443154611) (lf 16443154611)) (node (lf 67626206978123) (lf 8043744285419708792884) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 828737101985120264) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004465157) (lf 109955994943523) (lf 1044943977549709368) (lf 29139004465157)) (node (lf 1532085) (lf 9150368772665060474908) (lf 1532085) (lf 1532085)) (node (lf 942181) (lf 8265069192104676802624) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 134148203380748) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 963877534855512118) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 1116991671687872552) (lf 127008023109831) (lf 127008023109831)) (node (lf 137454927306954) (lf 9298276037806919712880) (lf 137454927306954) (lf 137454927306954)) (node (lf 3162419) (lf 107756703268884) (lf 3162419) (lf 3162419))) (node (node (lf 1333088032240467976) (lf 1008919577168183374) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16175079631) (lf 9150404811357684154414) (lf 16175079631) (lf 16175079631)) (node (lf 13724918087124272316468) (lf 107764957872170) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3342681) (lf 5905924132) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 891820483057057828) (lf 1597573)) (node (lf 1071961176664227982) (lf 1080983768276009050) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 9298086850338686091310) (lf 14698602707) (lf 14698602707)) (node (lf 7986896983) (lf 127558315704388) (lf 7986896983) (lf 7986896983))) (node (node (lf 15944059559947) (lf 981874338628845584) (lf 101162317971498) (lf 15944059559947)) (node (lf 101717107859607) (lf 7896107262643771342864) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 8043645207327418089526) (lf 1810525) (lf 1810525)) (node (lf 16980549853) (lf 1044926382142177288) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416458889) (lf 837765199141748782) (lf 909834882774548548) (lf 12416458889)) (node (lf 1564855) (lf 8264979100320919928860) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 8043708267617806041160) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 1098976173398310924) (lf 3326221) (lf 3326221))) (node (node (lf 6510092321) (lf 1116994973108994106) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147913) (lf 963875879145439272) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 115461539381260) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 101160975794196) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 1098989367538040868) (lf 2483134469)) (node (lf 63225878437907) (lf 702640709391581200) (lf 63225878437907) (lf 63225878437907)) (node (lf 16376365252) (lf 8855256909476329340980) (lf 16376365252) (lf 16376365252)) (node (lf 13872528070710259515480) (lf 127557443248210) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 11745239183) (lf 810737553593761820) (lf 1044936280565547058) (lf 11745239183)) (node (lf 35737953542185) (lf 8265123208911926280208) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766813) (lf 9150548930943806783542) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 8117450172732132589576) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 864790088797028387) (lf 108858899628102) (lf 12550643867)) (node (lf 680003) (lf 9298059818845317169180) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 9150666034429723279432) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 127558113525772) (lf 3490079) (lf 3490079))) (node (node (lf 29139809902597) (lf 1008911880586788928) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893197963) (lf 1080977167783411752) (lf 13893197963) (lf 13893197963)) (node (lf 2105585) (lf 111057050353684) (lf 2105585) (lf 2105585)) (node (lf 3342663) (lf 127556905418772) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 1098969576328478758) (lf 10134560903)) (node (lf 29140480991253) (lf 963849490866176016) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 7600959377255090946100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521933496) (lf 134155988795487) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1543675923) (lf 1080971123422527516) (lf 1044956071775141938) (lf 1543675923)) (node (lf 32439015923739) (lf 927827290380107804) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 8265069188806141919290) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 127552476512264) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832345243) (lf 1080971125033140276) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 837765192095219752) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 9150566962934502342742) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522857) (lf 91262283989012) (lf 3522857) (lf 3522857))) (node (node (lf 127005875364007) (lf 1008916278633300040) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 1135043453861691432) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 134148203995172) (lf 16309182643) (lf 16309182643)) (node (lf 3539279) (lf 945847186716147748) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9740061023700435124228) (lf 878287698908119056) (lf 9002893904764476096550) (lf 9740061023700435124228)) (node (lf 31339772796967) (lf 8855247882485865283600) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 9298122882434240004148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846119099) (lf 74774038609928) (lf 16846119099) (lf 16846119099))) (node (node (lf 1243022085866012676) (lf 113260637044776) (lf 909828287046959160) (lf 1243022085866012676)) (node (lf 1581237) (lf 7600869292068403839004) (lf 1581237) (lf 1581237)) (node (lf 1892581) (lf 8043744292016778559552) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 107756703219724) (lf 3227907) (lf 3227907))) (node (node (lf 1564833) (lf 1008913531129298998) (lf 1564833) (lf 1564833)) (node (lf 8486466154191170060422) (lf 900819985864507432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639371844329750628) (lf 127556167729160) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359031) (lf 15569600532) (lf 3359031) (lf 3359031))) (node (node (lf 58827831894059) (lf 1117005968225271886) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646737) (lf 9150422825756193669166) (lf 1646737) (lf 1646737)) (node (lf 16980549875) (lf 15570821162) (lf 16980549875) (lf 16980549875)) (node (lf 3473755) (lf 828760191729549348) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 990889780730806308) (lf 155653)) (node (lf 90068884532267569981440010) (lf 981902379597906006) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101141137) (lf 8855301942174068244526) (lf 15101141137) (lf 15101141137)) (node (lf 16712114357) (lf 882810542673657912) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731907717) (lf 819744752043212816) (lf 127554489778214) (lf 9731907717)) (node (lf 65424767508503) (lf 9150404794865009737744) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003542139091) (lf 8855446060660679245876) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 891787497707962376) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838921751) (lf 123151745089571) (lf 101162318233656) (lf 5838921751)) (node (lf 1482909) (lf 9150395794262824747036) (lf 1482909) (lf 1482909)) (node (lf 1925351) (lf 8265123235300205346880) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 15569551372) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 1135014320695902262) (lf 1826971) (lf 1826971)) (node (lf 48933166964745) (lf 1135007169977434152) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211051) (lf 12817956876) (lf 7584211051) (lf 7584211051)) (node (lf 3522871) (lf 909824986230177812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3342701) (lf 107759387836452) (lf 1204363)) (node (lf 1581201) (lf 1080987066810892384) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 9150566940944269787182) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 127556637941830) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206980094170578948) (lf 1008913528579162128) (lf 107758045659178) (lf 1206980094170578948)) (node (lf 9076653869361651925158) (lf 9298059812248247402512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846489067610) (lf 8043681236124437119030) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1056863) (lf 1098953083654062088) (lf 1056863) (lf 1056863))) (node (node (lf 101165808402568) (lf 927837191689322542) (lf 990899676335767620) (lf 101165808402568)) (node (lf 11806492703664705568800) (lf 8043645193033766928412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 8043744296414825070664) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 101162317971468) (lf 3178773) (lf 3178773))) (node (node (lf 1581217) (lf 927847081589604387) (lf 1581217) (lf 1581217)) (node (lf 1044945627757707400) (lf 1135012667535654952) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 15570034700) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 891820483057057812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 7248478244) (lf 13221568645)) (node (lf 102816619585683) (lf 8043483056850111528976) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426915254343) (lf 8264979113515059462196) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872528070710125068344) (lf 15571083352) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 13892968591) (lf 864780749122306076) (lf 882803389405626418) (lf 13892968591)) (node (lf 94300641436780481776877608) (lf 9150593946049359642640) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15101304989) (lf 7896071256936496496698) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 8117459179931387346952) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 927840490224205876) (lf 127556905697354) (lf 14698111115)) (node (lf 1613893) (lf 8043744272225569259548) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 8855401038958056620110) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 97859890610196) (lf 3260709) (lf 3260709))) (node (node (lf 10773348927598900822020) (lf 1080969471201927232) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663173) (lf 1117010363385823272) (lf 1663173) (lf 1663173)) (node (lf 7852679219) (lf 15570034708) (lf 7852679219) (lf 7852679219)) (node (lf 3162443) (lf 134148203937812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 8117369124431514189862) (lf 11208417415)) (node (lf 64325255864341) (lf 1134986279256391696) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900407449987498056) (lf 9150485879449511854132) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389615707) (lf 747672307484426248) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 98966985670696) (lf 7305793459875714990136) (lf 12013723795)) (node (lf 12550824091) (lf 1116978477548240924) (lf 12550824091) (lf 12550824091)) (node (lf 106390194929471084095537184) (lf 8043681241621995257920) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 97859890479116) (lf 17249050849) (lf 17249050849))) (node (node (lf 270351) (lf 864791188510081078) (lf 270351) (lf 270351)) (node (lf 98530627489893313900199942) (lf 864790088797028392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742795) (lf 8855446081551400173658) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 91265370996756) (lf 3309867) (lf 3309867))) (node (node (lf 8486322024707295297670) (lf 1080973874818842696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 8043591159733843034158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 882796792805621798) (lf 68727597867109) (lf 68727597867109)) (node (lf 3424599) (lf 1098969576328445988) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 882806686598234148) (lf 155659)) (node (lf 61026049810447) (lf 1080981571400237142) (lf 61026049810447) (lf 61026049810447)) (node (lf 63228026216531) (lf 8043681231726390607918) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443547829) (lf 945863686705791044) (lf 16443547829) (lf 16443547829))) (node (node (lf 1138699) (lf 864780748316999696) (lf 909824986230177834) (lf 1138699)) (node (lf 65424633159703) (lf 7600923328666862616592) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 9298239976024551850036) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227553884) (lf 1098953083654012936) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1761431) (lf 131954482479144) (lf 127555697737784) (lf 1761431)) (node (lf 1564735) (lf 8043600157037493141532) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 8855446067257749012544) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 882796790993436684) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627507527822) (lf 927843788759089210) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477229061188665352) (lf 963872580610506792) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7449927727) (lf 6375686156) (lf 7449927727) (lf 7449927727)) (node (lf 3440955) (lf 127555294609428) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 990900775847247908) (lf 7158066364012550996100)) (node (lf 1466419) (lf 1135030262339436640) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 9150666020136072118318) (lf 16443400389) (lf 16443400389)) (node (lf 16577781975) (lf 1098987168514957382) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 1116999919636250640) (lf 120952453791786) (lf 1140973575)) (node (lf 1515577) (lf 9150512881256066826256) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 9298059833138968330294) (lf 15101305051) (lf 15101305051)) (node (lf 909407) (lf 8117369107938839773192) (lf 909407) (lf 909407))) (node (node (lf 3959660571) (lf 1008901984982138926) (lf 1044956072983101508) (lf 3959660571)) (node (lf 1581217) (lf 9298023790048298139676) (lf 1581217) (lf 1581217)) (node (lf 134155989721284) (lf 8265123239698251857992) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391773) (lf 107758045659148) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 963875884313002048) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063694914) (lf 1008916274136809512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 202318730371182) (lf 134148203995148) (lf 202318730371182) (lf 202318730371182)) (node (lf 3293509) (lf 107759387836436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 15570141220) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 9297861653864642740240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 7600923348458071916596) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283625) (lf 127558114336860) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1224988445433233416) (lf 927848736091652124) (lf 7748524321546269409330) (lf 1224988445433233416)) (node (lf 136902151184567) (lf 9298275985030361579536) (lf 136902151184567) (lf 136902151184567)) (node (lf 794719) (lf 9150449853951027707962) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 1044946173351772168) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 981883685752750132) (lf 127558113656924) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 8265123215508996046876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 8855446074954330406990) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 111055640756244) (lf 3211559) (lf 3211559))) (node (node (lf 30239321546759) (lf 1116999922857476160) (lf 30239321546759) (lf 30239321546759)) (node (lf 14765605060) (lf 1117012562409111592) (lf 14765605060) (lf 14765605060)) (node (lf 16846332147) (lf 105014500835364) (lf 16846332147) (lf 16846332147)) (node (lf 3293515) (lf 134155988795412) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 95668450910254) (lf 7231952430489609371686) (lf 1122313)) (node (lf 11363716797751741530132) (lf 6715425569931664982032) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1549304248956297288) (lf 8855364995867386429492) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 16980599019) (lf 74769206771720) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 105564055535656) (lf 9002893914660080746552) (lf 14161436819)) (node (lf 1126004372998078618) (lf 7084333436405832597532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821409) (lf 9298059838636526469184) (lf 17248821409) (lf 17248821409)) (node (lf 17248952545) (lf 111055640625164) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 927841589735833654) (lf 188431) (lf 188431)) (node (lf 118211393167559) (lf 981883680853491752) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 9150666047623862812768) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 1098969576328445972) (lf 3457327) (lf 3457327))) (node (node (lf 31338833158153) (lf 963883580894396494) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695889) (lf 7379517380278345973806) (lf 1695889) (lf 1695889)) (node (lf 13724936103172250681444) (lf 105014501408806) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3211609) (lf 108856349114404) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 127555697311780) (lf 1138821)) (node (lf 16040452263) (lf 1135024766928781398) (lf 16040452263) (lf 16040452263)) (node (lf 12470404365078690807826) (lf 7896134300734210031662) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147495) (lf 990899676537126980) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624270987) (lf 927831143100301328) (lf 945857082320945194) (lf 13624270987)) (node (lf 101717107957927) (lf 8855301925681393827856) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 7379562420672666271798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 7231871349203642138632) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642887) (lf 138551552344104) (lf 1044943978355015748) (lf 14429642887)) (node (lf 516143) (lf 7379535384781250838556) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 9298239982621621616704) (lf 1597603) (lf 1597603)) (node (lf 3244301) (lf 828760191729549324) (lf 3244301) (lf 3244301))) (node (node (lf 6509830173) (lf 1008913531397734458) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 1116994970222805032) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194319) (lf 107758515421196) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 891813885987192852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 111056580591652) (lf 2483101701)) (node (lf 63225878454323) (lf 1135039058432458864) (lf 63225878454323) (lf 63225878454323)) (node (lf 16376365266) (lf 7379517383576880857140) (lf 16376365266) (lf 16376365266)) (node (lf 2039929) (lf 111057922941002) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 85766403588124) (lf 7305739413381651562546) (lf 5301985295)) (node (lf 35737953558569) (lf 8855401004873196158992) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853149) (lf 8043744286519220420662) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 1044936277746974728) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 1135002774548742190) (lf 909835982286176326) (lf 6107389979)) (node (lf 565315) (lf 8265042150715703230492) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 8855446071655795523656) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 127556905418764) (lf 3359007) (lf 3359007))) (node (node (lf 417827) (lf 981890277923381312) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 963883575726948392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974511) (lf 107764957872148) (lf 1974511) (lf 1974511)) (node (lf 3227975) (lf 1098987168514752532) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 828753594659717158) (lf 4765048839)) (node (lf 31339638579237) (lf 864770297587630096) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917328870719638) (lf 8855301945472603127860) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284712) (lf 15570141279) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956873) (lf 1008895937198424092) (lf 990889780731117618) (lf 9731956873)) (node (lf 16711688377) (lf 837755296490520604) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 9150485882748046737466) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 1098953083654438920) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 1080962874132037667) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13490495621) (lf 9150666010240467468316) (lf 13490495621) (lf 13490495621)) (node (lf 136905372803273) (lf 9298276019115222040654) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424553) (lf 15569551380) (lf 3424553) (lf 3424553))) (node (node (lf 88859811120682653817520134) (lf 963880282359513160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339946054) (lf 1135030259721961512) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 120952655151140) (lf 16577880243) (lf 16577880243)) (node (lf 3440975) (lf 828753594659684388) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40133315338245) (lf 109964249595939) (lf 882796792335859750) (lf 40133315338245)) (node (lf 16443187381) (lf 7896017190651223769104) (lf 16443187381) (lf 16443187381)) (node (lf 51133398212635) (lf 8265105214304626065460) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 882780298318872584) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931262867980292) (lf 109962102112296) (lf 7748542339243313807416) (lf 10182836931262867980292)) (node (lf 1532061) (lf 6715425576528734748700) (lf 1532061) (lf 1532061)) (node (lf 942187) (lf 8855365002464456196160) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 91262015537164) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 981884785264377910) (lf 1319067) (lf 1319067)) (node (lf 8486466157489772093634) (lf 1135006070465789992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930667) (lf 107764958093380) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227955) (lf 108856349114388) (lf 3227955) (lf 3227955))) (node (node (lf 1333096278779019272) (lf 1008919579315667022) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 15101190289) (lf 7379535394676855488558) (lf 15101190289) (lf 15101190289)) (node (lf 13724936101522781798452) (lf 107758515421226) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3359067) (lf 15569600548) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 909834881834975268) (lf 1138823)) (node (lf 1581231) (lf 1080983770423492698) (lf 1581231) (lf 1581231)) (node (lf 16309215443) (lf 8265105211006091182126) (lf 16309215443) (lf 16309215443)) (node (lf 7986798647) (lf 107764958199876) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944059559941) (lf 981891930814890000) (lf 1098979471933243434) (lf 15944059559941)) (node (lf 135802102669479) (lf 8043681215233716191248) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 8265006136212335362102) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 747672312182259720) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 101165808402568) (lf 864786796906020910) (lf 1044946177378304068) (lf 101165808402568)) (node (lf 1564847) (lf 8855274910680699322396) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 8265069196502723313736) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 891813885987192844) (lf 3375377) (lf 3375377))) (node (node (lf 1319069) (lf 1135009371618508858) (lf 1319069) (lf 1319069)) (node (lf 15638012101) (lf 981890277923356712) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 115455096930316) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 990893079265738772) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3342709) (lf 115454627168292) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 6641530507245635469328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 9150404814656219037748) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 127558315819090) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222795) (lf 878300893853155356) (lf 828760195219259442) (lf 11745222795)) (node (lf 66524816023605) (lf 8855419019271705673744) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843421) (lf 9150593966940080570422) (lf 1843421) (lf 1843421)) (node (lf 2056383) (lf 1044942874816839688) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 864790095440904244) (lf 1098987168514900038) (lf 14698127515)) (node (lf 1614019) (lf 7896134290838605381660) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 9298239987019668127816) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 15570141196) (lf 3522847) (lf 3522847))) (node (node (lf 55528894308389) (lf 1008911876090257472) (lf 55528894308389) (lf 55528894308389)) (node (lf 15772377291) (lf 1117005965339246632) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 115455096930324) (lf 1990771) (lf 1990771)) (node (lf 3375433) (lf 1098989367538040852) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 6789203551122010554406) (lf 11208302727)) (node (lf 64324987412517) (lf 981863889644093456) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348809) (lf 7896107282434980642868) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315186360) (lf 134155989672052) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422724115) (lf 1116982328255512604) (lf 9003001997752602951730) (lf 3422724115)) (node (lf 67623924949035) (lf 963856087935942684) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843297) (lf 9150566947541339553850) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 1099005861554978824) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832378013) (lf 1135006073083625524) (lf 14832378013) (lf 14832378013)) (node (lf 47834058006599) (lf 864786790262095912) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 8855446079352376918102) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162411) (lf 801731996492808212) (lf 3162411) (lf 3162411))) (node (node (lf 819750800901554310) (lf 1008916280780783688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 6715425586424339398702) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 105014500868134) (lf 2007157) (lf 2007157)) (node (lf 3162451) (lf 91265370996772) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740205152082650513412) (lf 89619861667856) (lf 1044943976341749798) (lf 9740205152082650513412)) (node (lf 31339772796951) (lf 9150395787665754980368) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 8265123228703135580212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 1098953083653881864) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931262867980292) (lf 113262784528424) (lf 9002920936257845018680) (lf 10182836931262867980292)) (node (lf 12953493661) (lf 7896017197248293535772) (lf 12953493661) (lf 12953493661)) (node (lf 1925349) (lf 8265105220901695832128) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 108856349065228) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 1080963977066709046) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 963870381587218472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868458) (lf 127552476405768) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408183) (lf 134148203560980) (lf 3408183) (lf 3408183))) (node (node (lf 10994520702000933650442) (lf 1117005965339246659) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1974497) (lf 7379562416274619760686) (lf 1974497) (lf 1974497)) (node (lf 16980582645) (lf 15571083306) (lf 16980582645) (lf 16980582645)) (node (lf 3490139) (lf 882803388063301668) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 127555294609444) (lf 548869)) (node (lf 1433647) (lf 1008923975214694486) (lf 1433647) (lf 1433647)) (node (lf 16175079569) (lf 9150449847353957941294) (lf 16175079569) (lf 16175079569)) (node (lf 16980549861) (lf 882806688410271800) (lf 16980549861) (lf 16980549861))) (node (node (lf 13490004101) (lf 878301992559493136) (lf 1099005863568244774) (lf 13490004101)) (node (lf 30239992635415) (lf 7084387473004291375120) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139083) (lf 9150593965840568942644) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 74772696563720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237139) (lf 123156241842216) (lf 1098979471933505592) (lf 1237139)) (node (lf 2072757) (lf 9297969746852769595420) (lf 2072757) (lf 2072757)) (node (lf 1990887) (lf 8855419045659984740416) (lf 1990887) (lf 1990887)) (node (lf 3408135) (lf 134148203511820) (lf 3408135) (lf 3408135))) (node (node (lf 1237135) (lf 864793393975787578) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 864793387331960872) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211047) (lf 6375505932) (lf 7584211047) (lf 7584211047)) (node (lf 3277113) (lf 945853783786012692) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1098986069003108388) (lf 1335435)) (node (lf 1974465) (lf 1080987068958376032) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 8855446057362144362542) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 127556637155398) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206980094371930116) (lf 1080953530431176720) (lf 127556502716458) (lf 1206980094371930116)) (node (lf 9076653869361651925142) (lf 7896134284241535614992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567305453124927516) (lf 8265042165009354391606) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1007735) (lf 7231925392399170682888) (lf 1007735) (lf 1007735))) (node (node (lf 12349341832) (lf 927848737299611694) (lf 127556502880324) (lf 12349341832)) (node (lf 1441222253865320480) (lf 8265006121918684200988) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443580645) (lf 8265105225299742343240) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 1098979471933243404) (lf 3277077) (lf 3277077))) (node (node (lf 1843361) (lf 927847087293972544) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 927851479636181032) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 15571083276) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195205) (lf 945863679390810132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13154451589) (lf 3449251) (lf 134148203937828) (lf 13154451589)) (node (lf 133603213631667) (lf 8264843985735028801552) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106488855) (lf 8855274923874838855732) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554793) (lf 7248478271) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7600842263877932630150) (lf 878307490923020316) (lf 1044942877635412018) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 9298167898639304491024) (lf 12416639157) (lf 12416639157)) (node (lf 2072797) (lf 8043645209526441345082) (lf 2072797) (lf 2072797)) (node (lf 1958079) (lf 1044943974328483848) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 927848737702264884) (lf 127558113525848) (lf 14698373275)) (node (lf 1459221259681833026) (lf 8265105201110486532124) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16577781927) (lf 9298122896727891165262) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 101158828146708) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 1080971125838446656) (lf 1368103) (lf 1368103)) (node (lf 1810635) (lf 1135024762163740712) (lf 1810635) (lf 1810635)) (node (lf 7986896947) (lf 15571083284) (lf 7986896947) (lf 7986896947)) (node (lf 3195211) (lf 127558113525780) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 3473791) (lf 1044932981225308198) (lf 13355901063)) (node (lf 64324987297813) (lf 6641611572038928285712) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549291054346977352) (lf 9298059832039456702516) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8389615675) (lf 882780298318807048) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 100066497314856) (lf 7748515317645549535288) (lf 14161207443)) (node (lf 16845856947) (lf 1134992876326158364) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450695200) (lf 8265042170506912530496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 101158828015628) (lf 17249018097) (lf 17249018097))) (node (node (lf 778273) (lf 878307492667850806) (lf 778273) (lf 778273)) (node (lf 98531217785703672605851654) (lf 900818886352863272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 9150593986731289870426) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 990883183660941332) (lf 3326251) (lf 3326251))) (node (node (lf 31338833174565) (lf 1117002669690388552) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695945) (lf 8264952088618760306734) (lf 1695945) (lf 1695945)) (node (lf 68727597867061) (lf 945860936248999974) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473751) (lf 97859890659364) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 945857082320945188) (lf 548883)) (node (lf 11142328850567594852366) (lf 1117010366271782998) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618214931) (lf 8265042160611307880494) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 945863680263340100) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 2885787659) (lf 864770297789153296) (lf 127555294609450) (lf 2885787659)) (node (lf 93696104730989123407855654) (lf 7896071233846752313360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407790235) (lf 9298276004821570879540) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020088513050675347548) (lf 747672307753074696) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282159251) (lf 136350381572136) (lf 1099005864776204344) (lf 12282159251)) (node (lf 532543) (lf 8264961085922410414108) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 9150593972437638709312) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 990883183660941324) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 963877535123947578) (lf 1318945) (lf 1318945)) (node (lf 1477229061188648968) (lf 981886979388424232) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7449731119) (lf 105015306240012) (lf 7449731119) (lf 7449731119)) (node (lf 3473723) (lf 97863783038996) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3457393) (lf 127556636950564) (lf 1089541)) (node (lf 32439284441139) (lf 1135030264486920288) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482309) (lf 9298276001523035996206) (lf 16443482309) (lf 16443482309)) (node (lf 16577781943) (lf 945866978798223434) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 1134996725959720976) (lf 15569977386) (lf 3154255887)) (node (lf 35737953558581) (lf 9298086833846011674640) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709890977949) (lf 8043708257722201391158) (lf 123709890977949) (lf 123709890977949)) (node (lf 909375) (lf 1044932979212042248) (lf 909375) (lf 909375))) (node (node (lf 6107144219) (lf 1008913530592428078) (lf 127556503044164) (lf 6107144219)) (node (lf 2105537) (lf 7600959364060951412764) (lf 2105537) (lf 2105537)) (node (lf 1892455) (lf 8855419050058031251528) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 127556502716428) (lf 3473693) (lf 3473693))) (node (node (lf 303139) (lf 963877535526600768) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 1080973869248479272) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 202318730371180) (lf 6375637012) (lf 202318730371180) (lf 202318730371180)) (node (lf 3342661) (lf 1098986069003108372) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 134155988795428) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 810727101253877776) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215151126) (lf 7896071253637961613364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283577) (lf 127558315901020) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1224996691971784716) (lf 963877533110681628) (lf 891810588660383794) (lf 1224996691971784716)) (node (lf 16711622839) (lf 783712100156768284) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 8043681238323460374586) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 945830694444744712) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069837) (lf 981891933230809140) (lf 134155988795500) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 8855419025868775440412) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915977) (lf 9150593980134220103758) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309863) (lf 115454224138260) (lf 3309863) (lf 3309863))) (node (node (lf 56628540153895) (lf 1135012670153392192) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 1135026961187029032) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 107764957872164) (lf 16443662547) (lf 16443662547)) (node (lf 3342667) (lf 134148204101652) (lf 3342667) (lf 3342667)))) (node (node (node (lf 22541129293831) (lf 107214463729699) (lf 828753596807315494) (lf 22541129293831)) (node (lf 12416622771) (lf 6862999522521609830416) (lf 12416622771) (lf 12416622771)) (node (lf 1794139) (lf 9150512901047276126260) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 74769609424904) (lf 16980599003) (lf 16980599003))) (node (node (lf 945853788618670227) (lf 105557613084712) (lf 7453376419664914595896) (lf 945853788618670227)) (node (lf 1581243) (lf 7379481341585722294300) (lf 1581243) (lf 1581243)) (node (lf 1153045214564941984) (lf 7896134310629814681664) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248821441) (lf 115454224007180) (lf 17248821441) (lf 17248821441))) (node (node (lf 516111) (lf 927848737836482614) (lf 516111) (lf 516111)) (node (lf 127008023060679) (lf 1008905279020367912) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 9298240000213807661152) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 97859890659348) (lf 3506479) (lf 3506479))) (node (node (lf 10920724715757726105608) (lf 981897979403911246) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15101190345) (lf 8043600166933097791534) (lf 15101190345) (lf 15101190345)) (node (lf 112434676557187077582389300) (lf 1098983323579875366) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3277145) (lf 111055640805412) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 101162317971492) (lf 1204357)) (node (lf 16040452239) (lf 1008926174237950042) (lf 16040452239) (lf 16040452239)) (node (lf 12470512451469747699730) (lf 8265069182209072152622) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 127556503724100) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 927848735286345744) (lf 101160975794218) (lf 13624369291)) (node (lf 101717107957911) (lf 9150449830861283524624) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 7600923349557583544374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050869) (lf 7305658325498614562824) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429905047) (lf 810743601377476654) (lf 9002902928456405270596) (lf 14429905047)) (node (lf 1581247) (lf 7600896313666168111132) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 9298276011418640646208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260685) (lf 882803388063301644) (lf 3260685) (lf 3260685))) (node (node (lf 4362346513) (lf 1080966176089964602) (lf 4362346513) (lf 4362346513)) (node (lf 15638012103) (lf 900825483422728232) (lf 15638012103) (lf 15638012103)) (node (lf 16175194287) (lf 108858027065356) (lf 16175194287) (lf 16175194287)) (node (lf 3375425) (lf 909828284765110292) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3178869) (lf 127556905418788) (lf 4630585349)) (node (lf 32439284424723) (lf 1135039060579942512) (lf 32439284424723) (lf 32439284424723)) (node (lf 16376283332) (lf 7600878312461798129716) (lf 16376283332) (lf 16376283332)) (node (lf 66528440164409) (lf 1098989367538212938) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 9731956875) (lf 107212853018652) (lf 7748461271151486107698) (lf 9731956875)) (node (lf 66524816023607) (lf 9150548910053085855760) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 8265105215404137693238) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 828737105475076104) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 819754099167117364) (lf 990900775847395398) (lf 10537361555)) (node (lf 581699) (lf 8855337961075482624028) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 9150593976835685220424) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 120952453791756) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 981891934036115520) (lf 1368227) (lf 1368227)) (node (lf 14698537163) (lf 981897974504865832) (lf 14698537163) (lf 14698537163)) (node (lf 17248952553) (lf 107758515421204) (lf 17248952553) (lf 17248952553)) (node (lf 3260743) (lf 945866977925742612) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79187223900077411688054791) (lf 3416479) (lf 882796790993469478) (lf 79187223900077411688054791)) (node (lf 31339638579221) (lf 900799095143464976) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 9150449850652492824628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812360888) (lf 15571083372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187977) (lf 1008913529384468508) (lf 127555294920754) (lf 1187977)) (node (lf 1116998273120780468) (lf 864776894657396764) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827035) (lf 9298059835337991585850) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 1044956068956569608) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164982626875818004) (lf 1080962877555081268) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1876165) (lf 9298275991627431346204) (lf 1876165) (lf 1876165)) (node (lf 9150666052579048063176) (lf 8265123247394833252438) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457321) (lf 7248052244) (lf 3457321) (lf 3457321))) (node (node (lf 88859811120685952352403462) (lf 963880284506996808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12322848423038629232654) (lf 1117024657037197352) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315731) (lf 15570821156) (lf 16846315731) (lf 16846315731)) (node (lf 3457359) (lf 882796790993436708) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40134925950981) (lf 131952334995523) (lf 1044942876830105638) (lf 40134925950981)) (node (lf 134152768102578) (lf 8043591143241168617488) (lf 134152768102578) (lf 134152768102578)) (node (lf 67626072694859) (lf 8855401024664405458996) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 74772696432648) (lf 16846250203) (lf 16846250203))) (node (node (lf 1243008891726479364) (lf 109955995164712) (lf 909828285704781880) (lf 1243008891726479364)) (node (lf 2072763) (lf 7084360458003596869660) (lf 2072763) (lf 2072763)) (node (lf 942147) (lf 9150512907644345892928) (lf 942147) (lf 942147)) (node (lf 3195139) (lf 97859890610188) (lf 3195139) (lf 3195139))) (node (node (lf 1319063) (lf 981891933365026870) (lf 1319063) (lf 1319063)) (node (lf 7896134315035445444742) (lf 837769590141796392) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930661) (lf 74773166129160) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326259) (lf 115454224187412) (lf 3326259) (lf 3326259))) (node (node (lf 1333096278779002888) (lf 1080977171206242382) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1843401) (lf 8043618181331607306286) (lf 1843401) (lf 1843401)) (node (lf 13724936103172250566708) (lf 111057050353706) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3391835) (lf 7248101412) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 945863679390810148) (lf 1204359)) (node (lf 1433745) (lf 1117012562409111619) (lf 1433745) (lf 1433745)) (node (lf 14430134419) (lf 8855401021365870575662) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 107759388057668) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887580933094851559428) (lf 1008885487810928656) (lf 891820483057057834) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 8265042144118633463824) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 8855301946572114755638) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 801715503818424328) (lf 1056891) (lf 1056891))) (node (node (lf 10738647176) (lf 878307492130979886) (lf 909834884116725828) (lf 10738647176)) (node (lf 1581121) (lf 7379562406379015110684) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8855365006862502707272) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 945857082320945164) (lf 3457297) (lf 3457297))) (node (node (lf 10805813393) (lf 900825483422728227) (lf 10805813393) (lf 10805813393)) (node (lf 13490495625) (lf 1008911876090232872) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 5906096140) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 127555697311764) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 990907372917112868) (lf 2483200005)) (node (lf 92487031319405306755432466) (lf 7084252365015470014480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 9297978767246163886132) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 115455969452114) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 9002839868166017318962) (lf 13892706443)) (node (lf 66524279119913) (lf 9150566924451595370512) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980386013) (lf 9298167919530025418806) (lf 16980386013) (lf 16980386013)) (node (lf 2023663) (lf 882780301003620360) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 864790088998453300) (lf 1044956073117319238) (lf 12550627475)) (node (lf 1630403) (lf 8265069172313467502620) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 9298276015816687157320) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 134155988795404) (lf 3178789) (lf 3178789))) (node (node (lf 10773132748219717271556) (lf 1008913531800387648) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14698504331) (lf 1135020364117164072) (lf 14698504331) (lf 14698504331)) (node (lf 7986913395) (lf 6376062996) (lf 7986913395) (lf 7986913395)) (node (lf 3424585) (lf 115454627168276) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 7231925408891845099558) (lf 13355786375)) (node (lf 64324987412501) (lf 1008885487810969616) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769431) (lf 8043681235024925491252) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410180968632) (lf 134148204101727) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5570207763) (lf 1134996726765027356) (lf 127555295084594) (lf 5570207763)) (node (lf 11584834533905444192282) (lf 981870486713860124) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332555800609) (lf 9150593969139103825978) (lf 53332555800609) (lf 53332555800609)) (node (lf 8657838145) (lf 1098953083654602760) (lf 8657838145) (lf 8657838145))) (node (node (lf 120957017759898) (lf 1135014320561684532) (lf 120957017759898) (lf 120957017759898)) (node (lf 56630687948871) (lf 1008901980485435432) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465800) (lf 9298167937122211463254) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195179) (lf 828753594659684372) (lf 3195179) (lf 3195179))) (node (node (lf 1035927981531652258) (lf 1080973869248479267) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714443) (lf 6862999539014284247086) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867123) (lf 860285396503117862) (lf 68727597867123) (lf 68727597867123)) (node (lf 3227987) (lf 990883183660941348) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9740205152083120300036) (lf 107212047712272) (lf 127554489614374) (lf 9740205152083120300036)) (node (lf 65424767508531) (lf 9297969740255699828752) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357895706) (lf 8855419039062914973748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 747672307484622856) (lf 2072701) (lf 2072701))) (node (node (lf 1243022086335799300) (lf 117658683621416) (lf 1044950574619574328) (lf 1243022086335799300)) (node (lf 16980123829) (lf 8043591149838238384156) (lf 16980123829) (lf 16980123829)) (node (lf 1990885) (lf 8855401031261475225664) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 115454224138252) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 1080971125167358006) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 1008906378532012072) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517284) (lf 127558315212808) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424567) (lf 828760191729549332) (lf 3424567) (lf 3424567))) (node (node (lf 10994736881380318601250) (lf 1135020366734786638) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1843345) (lf 7896071250339426730030) (lf 1843345) (lf 1843345)) (node (lf 139104933028021) (lf 882810542271004722) (lf 139104933028021) (lf 139104933028021)) (node (lf 3178845) (lf 891810587452260388) (lf 3178845) (lf 3178845)))))))
set_option maxRecDepth 524288 in
private def p33545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b490251df8bb6477a8c7c335231d468e28f91a2a36b06848da518d837246328dcc31123710da619b83688843135c210421b863a086a1f2c4db07c9124626b849087870d041e142a586360a92154c31b05510aae18d82aa85db0c6417641e3836e078a0efc1b703bd09260dc8248849b06e412644278686109a0eec1b703b90dee19f837a88b7136422d445989b2116222bc4d908ad0a8e18d82a2854f0c6c153425183720942125c1b90495093e0dc824e86fb0cfc1be4379867e0de21bac33f06e90dde19f837688a71364229445589b21152277c4d509dd126626b8498892b135c24a449389ae124a24bc4d7092d497619f9262a46b0b3c92e45158a2a48d28c4c4d9231146c60dc91b0a3330c6c8cc4581836e160293acca103c614fc1d252738942128c6408c8709ae48c2938c10b023d49be020834ca4db149c2ac926b8a0e183a3aac8470ea949a6086923d023d1dfe423877ea487037492152678e5220ea932c5470a7e195a10cc6c904320632931c0690a920df2930c0c1017a00b21a6c3350699497e284802303c1497618d862702160a9a92dc4cd0dbe139292cc4bf09dd495e086923ea4ab064c929c12d02ad49460a280b70319493e0ca881502ae1cce3d18732a46f066c91b44e9899a13a22c8c5930b22145a926c31b02160a8a925c80d108b211c422524991e248dc48552478a7e1562922c6b50d721a72921c335008203ec8fe834ca4830d0c19e8436a47f1364316836f08b148f626c8ca1245618b422c523b834e048291cc3a507ba0df291bc4cd0dbe13948df8326a46b142401181e2a46713540d386e509dd48c60d384eea45f159c04784f90402206c3b3c7950ecd48b6914922b80ba078a914c5470a861b2211ec1b5047904760ce811c8e1f201c3875227836e14fc0ef5173815e0c4c2c586db238616b43b4d1730ed148960578210a44714d42e3828909f20754382881aa4431b342f3868aa43f484490b521d8366023c0fe521b8b3e166c28b5219887e11aa90bc1b3011e080a909d213224d48568ab83a4a4270e0c89c43df87be0f0a908c7c70e25483e35c86b30cb94836367868aa417043422b5169867215b48b49204a41300f41a7520782ea05fc08f52058366024c101434f8a3a0d3a37ac51d0ace0cd40d9808f007a1bd23d6c8070f59480e0ba817f0249480606f803f04ce462c8c0d18101f51ca64038728a3ff06e408480e503c6141c12651fd8f5e1cae3ca872aa3f71414283867ca3f313f427f867c9943152465051f78b160c54057820ea3eb1b4c19251f3899a1b6c27351f18a3e159c0d9808f234608048f7c7c70e7d47b62e280dd01f608f48f5c7730e4947a68e586e10d91479e19f84db09b20df28f2c64b0ca61b228f1c09304011dce4278772a3c347840f681eb1fad478683681e92019049e09385230a3e44ca093d0250a36409a091c12302ee049a8efc0ed084d0a461898290a2a30c3c8a8434b806e0d2a8eec2951941476e3cb91d990c21da28ebc80b23ab215c39651d3821a04928dec6192379474636d84cd0b120f6c8e7c5ad239b45cc3e851cb8cda19ac28b41e1836e0782650c1b71941472629386510ab1471e097847ea38b162c2d651c38b16072410844218ce6108424a51c1899a066c8a884e7237f1e7c408c813102146f618981c90b1608440b68292a377042c0d282cb024946e6334813505c146de18c86790b221b228dac4d5098213ba8d9c4d7063219ec36451b18bb603b412651a789f2469c2bf43698a6e01541b4470d90a21c328d7c3a301151c0688185290a4e43a43808f208cbf19c4364465b8cbe1ad432d51ad903e1d0a8d5c6870afd46a63d887a4868f0cd41a351a7903a213c40b51a58d0e17d28d1c1af007607128d0c5650af5467e19a834ea33b159c2bd519b833a04828cac34b0afe441e3d4881f907e207a3aed1950eb91bf637e88390be91c06808803b220e06bc380918b1f351bd6101875d0dea1e941a74701866a14643a387010f5a0d3a8ccc631022e0a9a8cbc0d701151f163e29195909e1e928c9c0df01f546463e2884f0e7d463e2908041069d46362ec867b049d462e291826703894626318811708ad461e0ca817309ca1cd44308808a30b0cec2e180df0831460e07e91818e8a1c9e41387268e6f05cc3fb88570e6d45fe052917d8f8a213c389517b8c8e193436451798cde12522c0c53f053601940f1457d8b0213c42be516d8aca15fa3a8c4db0b420f92003c007000645b2382c7050ea145de3a787b9900e1ee28bac6b10b5a217c8b9c861105145c642787c48f631bd43d8516f8ace15947f747c7909e1d7237cc6f90f8d4286086818c8fc3159c2b290a08f671bf43f046f98df21eca8b6c565076145ae3e4883f0fbd45a61d891678ebe1d928b2c57f22c71f14427881c8f9b1b3c2d647758b72156a3afc7010f991d363a688510ebd1d2e427874a8ec31dd441f8760a2c3034c8afc80f0e3f20c438f515d82220454016410f8226043c016515b8212041c0165159815e0342650c06903c50c9e18783269707328415e82af05762e0a650d15919420ac45d1515985660afc5bc515786f60f9c1be5155833a042c09241e5836e008c28481e4838306bc0e04349866a0d228a9d15322aa00c401a8ee0a2ab454c736803b1cc1454e0198039007e398a8a8c19b0649) (ReplayFast.packedGroup 6 0xc9c5f4c0d1080f1c843cf43d5880e0c242038b73160a4aac64381952572126c24f8c8107aa29f496183f918ca01e45f480d1016231225f4c1950e3e1e745f492c58dbe0c9a961cb7314fa19bc643819519161b6c9618c6500f2102436d83b7092e12440c0841b18f21174274880d101e1efc417838d0b5a0d6c2c183e4a5870d4496183e718dd4b0e6458a7d25831624058830318ae0c9c3cf87d907b24afe1d383cc87ab08a420392b909362c149558c87093e32040ca8c8b07f60f5463252b38c0e1a721eac6db0cde0fb49598c6f08ba162463c85ad021a106c419849108aa1f641d3835b07a94ae658292ab190e065495c8406a57b475c0ac52bb90221dba95ccbe925071b7c94152b78246042c16b52b581620f62959c40107da322c63786db0b124ac694285aca55f20bc2d652ad8b120d741ed52ab834e13bc25f8406a4eb1e8441a4be98606315a203cc8f080e2fa424d9275190e127464092a9827a4a860ce815ea50b4964274527597d2126c203922f834213ba5f4c40717d2315c64786d3236a4a146434c3da4ea022a5f4c301080f323c582922f160a30f46478b7317d2315c3698193064e1e7c3ce88110e4220bc2738c872542101c53e80d101620fa463752a180f24a8453e4407880e0fd46458c6f254f16242d652a589ce4966408883297d32dcc6478b05187a089453e819100f208741138be9191602bc36791c524b20342951c7d10e394a86114821f191647145f4529f900e08845f4529d8b1e084294dc53f24554a660689297a4b216b2397c15901a61c7c39752958f661eaa949c2ef049d4a46332847ca51f02c438340fd81fa0034052528d830e0492945c4e525131a34943c839101549f693b9251a2be034261ecc65191e30f462b927d033a0fdc6439251191e1b4c942c19b250549f661e8c5724fa3192941c3270f3e204427352818f5a1ce293fc7670e7549f66478b05245e1b4c0c983270f3e20441fb84e7190d30f61808c3ca4eb016402d818ca4471bfc39c4c4987d631ba61ed223034a323c6328b0507ee321c3688195024613340448a7d02420404085810d187a31e4189861f189145868b0927698930bbc10e822718922fa4645812d0cce02bc2c5927382e62062934c0cf0b5649663918834a45b126c21d5225833a047a911cc650652315c1568c8f0da60c8c3cf872105ae48b40ce923d00da022453e81972446321c912925189361274640813d02bd489636991b5244948f60ce9270a45b319462b8c8f160a48bc916523986da1162917c49b24e548b61568c8f0da60fdc912c865190d488e1f78c6f240302c406851ff822e18c48c4841d055603b412751f58da2128c27251ed8f2620528f1c0ed0bb6093a8e3c68b0a361a3210cc31d043147061a09238a37b06cc91743df86820f7a8c3c4cd230d465619a9194a35706dc93a51a5836e49a28c5c1b1244545a60db922ca2b306d48f65157857246f2435c1b7247921a628d91a490cf146c8d54865861e4702431c4d524b1218626b925090af024c8b44855862a4892428c10b23fd213e18791f4908f06bc900434f866a0d3a1a5c335069520fe2b691e29063133c8e34813807e462a0dfc1af037d083e18a820e83ff06cc0ff42038366080a102c1b3040908060d98200876b0ce41da4807832e4562273c4cd09cd0a4e189829283ab06c40ea41d78362075a108c31504210ec619c83b0851f0c4c14741c3835e070a0fec1b303f907160d781c4847f06d411f4325861e0c92191c30f06450c8618783208ffb0cfc8ab47a380820d2220bc33b082d0d9619b836486cf0cdc1b3436b866e0daa209c33b0825105619d841488ff133c23f43d989a60f6223dc4cf08f51c263d187088f431e8c3d047938f461e4a3c2c7a30f091dc63d187708eb71e8c3ad47238f461c8a0b9c81302e5015e40980568e63204c39847d990261f623cac8130ff91c86409872080231e5400847498f2a1d2238dc7950e351c463ca87108eef1e543bb46ff900e1bfa402c80710091fc640387f08e33201c38c482f906220ba3ebc8310fad1f0641887c08edb20c43b6475790621d5a3bcc8470ef11f9642387e48f7f211c3df483990ae21523fbc8570fed1e2e42b878a8e7b218439e470790c21c1a3fac8610fe91f8e43087e28fa321843e8478990c21e223bdc8610ef5209e41388389007209c40147ef904e1fba3c3c8270f0d200641f88008f9320fc3e44715907e1c523f6c8510fd913e642784f88de7213c37947dd909e1f72358c8670d61217e43586b09037218c358481990d21ac240bc8650d611cf642f86b089f3205c27c473b903613e239cc81909f105ce39d81728e6b1ce40b947098e7a05ca383c73502e5015e38480568e071c1c02b40118e06004237fc6ff00211bee37d80108def1bdc00846f38de60042396c195099a139c40588570e5a04b40ab88550cce1a2c40488610f12097c170527b87ba0f0a16fc31105bd0b8618882e085c70c441714481899e120223ec4cf08f9113e268844e88a3134422843d789a60f5a1eac4d307a90f6e26983da875f0ce41d743b386720eca1d6c3390759106619d841889cb133427244e1899a1382271c4cd09c5496e0cd925aa2f3135c8bc523189aa48c2915c1b72455482e26c920aa4f314a481251dd8a92477293bc19923e5498e36f9150a40b)) (q (ReplayFast.packedGroup 6 0x45663b8885e8be703ec93385f29bdf17441254de9811e02926f1c567242d377638a87429b17010c9cc4c318a7a0dea5eec5c901c6105a0fcc319063637340fc8ddf049646c42e88de71b62211c6f741fb807e45620fccdcd27c60c6c6f1831d17ba0c646188dcd1bd2362c6f68ddd0076468c0fd81f90e8e1d0c38c881f06320c5c2bf80a50cfe052c18553dd8e5203ea6f4cdcd0a3e37b26f1cde31b9a4f949ee85231bd14f766d893ed1b9a00fc9ee93f181f61c9c3a281c4a7df17142f953ed86320c6c06c80dd0492377a9f5c5230b8a20f62f9883d27d31d240e253e78b7208aa9f2c18902f604826f1d3dd06360c5c1ea82d71bc60adc15c8b64a7c7096c6d853e18bfa0c2a9eed3dd1bbe36c412d8dcca7bb0c6418d93dca7bf06240bd811e9bd337a43288deea7bb092c2e88db11bde099c6e653db85a604829ecc31b063a4f5e02e81dca7ab162c2d553d38622199c39e53d1820a187c11782af0522213c3bd8796a79f1b7462bc19718ad4f36021834725ea07022eac5d90ba94f2e333868ca79300fc0df53c78bf6181c90d53c5834e043427793c38d6a11629e0c61708c218ea991c0b526454efe086811ea77b05ac068536590221e54273816108fd4c3e24e86650da206549b2930ea6eb0664058937509d11f9e05887e70fc61f5c40483db0d464e8a9ddc1470cf612529dcc6e10bfa19629b3c6d126cd02e63748658816f02dc05c802ca76f1304374922ea76b0214040802ca767101c19253b1825a4ebe33382e0a75b18bc15553ab8da2127427353a98dd24e9e25e84eea74b1b7c9d1533183324cc29d1c19909d14e8630f810505254e7e2518158a73b1dfc3c6539b8f16206a9ccc52506994e5e9438690a57b4af427253958c320a4a9c9d10d0c72453a6b1cd632726117c698849d1a7d4e4e59884a31a55358e231845d1ab612746b1445b822e116a9c8c66525114e3e30b863e81cf03ac073818ca71b106c229538b8746157a9c4c19d26ba047a1ddc4c902bd02fe05f83baa6b304149ac538785c64e163c58798a5fb476c10752c583364b12974c66925d1158625b92fc8abf157c27d8560a70702c40c8930f2703457c067537f8836115a9bbd377028209229bec42308654dde8d8937704954dee0ca930ea6f31994346534da69a055a9bbc5d909294dd61ec93738fae203a9b8c13702bd4dbe11791b8a6db08bc1705363820a4d8a9b5c11708b14da60868458a6cf13949b2d2870d154d8e26883110c3e08bc14887858f0a217a9b0c42708714a263689288a6af4d5c20d86b909294d7e1a1834109254d76264935b82fe4a829acc61f05214d5e20d849308ae0efc8ae52ff877e051424b47d5a5fe1f529aac1050c3e49ca9a9c14103194a8e95180d0a6a3199c3328cdca69f12c4963534d8e621e42396c4a30e594d2e0869238a6931ca43b25347883646229a2c0a126871c6c3d753418dfe1d92095c0f102554cfe3e486faa67b4a1c27252cf8cde4b3a99dc795025e19940b9844308f94ce63fb880aa66f101c9315335864e0564999c7310f3d4cc605880cea65f4bd41a65309825a4c22996c7690b554cae09b813900594ca637784eea64f01e494c48258e362092992c6290d914c8e2c783d88bab175436453218b1e083a98fd27b07994c763cf881109d14c6e01e80a4a633106c24a86b908ad4c5e0d3931582160482934c0af0b1649a2989c1910c3a4c3a988c6bf04354c3e251930d8da2139a985c80f105e4712984c66705c5428626c90a0a60f1b4c982c3270d1a4c0e41c8798a6031f0440752ff8fca114297ec66f25f704f496752f983364a0a942d2850b554bde20d920a96e71b745b952e18cde4b8297ac7490f5d4bce8af84e8a5e3476438e52ef816a0f6a976c19325d94b7633d8498825704ac0ab52d788ba4ad61ae929f8c3e0414228461d8cce04b418884a30da20654266880910161e248ea883905c60b840ab81590d1a1a2c8e3808f0ace171406e857b103a1f1c3b984f9040208f430e858d0e79323e08582a6990f0e9c637c589256931960578c57864e101c0674b73a5722c1693a85aa8e671ccc42e43d598de0c241ea4a7d826a19a417143d587aa4b5c6438b73160a06541fc8c65045229f403c92dd18ae4b143cf8721253d32062fd869c98df2dcc1ea92d7190e4b7462b819b258a1e7c3908c8118de29f2640d2ef25ae321c64792dd18ae066c941849d190204f424d819e98df0fe41f58c6518de01e490052efa5ae321c96e8c570336323c58292ed89464a0a975c35108614ba609a847ea5cf05e40c3811ea5cb042c15452e380ba0782944d28909cd4b0629f81e098f31b4c19343d5a5ba4b5c1ea8c7906121bc2645c13d092d31e696b8c8707aa1acc3658c8b160a065496e8c570de24ae434c879f0f3a204441792c118ca16b494184e90b12127c22e8c6f190231e41db92e188361242960cb05032a0d4496052df8b120f62960c3fb07ce29f49608c6ea5bb0cbc1ea52db80f2034296bc3d50d962dcc3778c5707ee4b5c63252d98a920dea96bc3ff07d229f4637819700f2312296ac12f09424b4e332847ea5a31e5442d52cf876e125a966c51f23464b2e8d6857e833f067c0af43bb87760262964c8330b594b1e1db85af828e19ec24b45a98b5e1a8c2d452c3832a139a95cc19325571b741934c498162) (ReplayFast.packedGroup 6 0x4d0c1a7436380aa14dc1b3418b8df61f24a1a417da496190a003cdc7000e386c0be8e4f031638f41b18e331cae1594020834f0f4a45c40e98da6831705f47278e57000e386c26c84d70686477c7018dc7008203741a787af0e5603dc0a98da682fb062c0be8dc7106e38f472286c1023d20de0038e1b008220dc3d7872b09b2135c1a191df0856380c8f38e5c8d831b0426c84db087e38a41cc941a906f395c0038e1b0a3a0d1c6bf8e4487a745fc1d94007800e38f4360818b02fa391408f843f07a638a2003ce571bfa397428d833d06c638cc2b283390d82062c26c817d09ae477c7018dc7036a171406e825f0852393c08f886907a620dc41d8e2922e213e4394835f000e03ea1e9c4d909b60f4a6bfcd7f070238a28f3c0dd04be03ea6fec6c1031613640be84db085a38f4722811f087e38a41e9c05f072a0dda1b1c3631b8d0f26286842686c7395c6d380391bfa023c26c84d706820f4c71e91df1c0603741b18e1b0792393c0a980a50e2e1c9c07b43639b4e00e426c84d706820f4c71e91df1c06037426d833506c60f0c01284270b9e3974904825f22a350b43d743638a3a0cd46fe85671b4e00e404784d909ae0d041e98e3d23be380c06e81b30d8214142868427003e482437a91e70f4a1ebc71486f30e560d8c07d823509f1376616c830a9ab31744127444b8072037c19d8d5924110f4e360818b02fa391408f843f1c520e646ec43d1889a112c1e983d124e535fe26c84db06fe0e1c1bb805f1afd376626c84d709b60dd41bb8505003a0f0a6e6c0431b99351e17a824e997302d499046c1831605f43608120969706545a2d45309cd1b066a386c10b4a395c8a88e4f030a369c9508b451972395c2d2857d10461c6426c8b4b060e2bf456e8dfd1bb206ec6f44b4589b2135c24e84a31689351e36085a51cae351c8a8c3c7079638cc70d8da7007a4b626acd1fd01ed351e72784d509b206146d392a1168e32e60a98dc68fdb119c3d3c7ed0f4d307e05a858f25f9305606f85c3244528360c5817d023d0226044811e8d83136460a82ad0d820ca467f46c189b2136c6a284d51aba062c0be86df033645443cf87210d822ad405880d100da047a360c4d509b2357436f91510f2e47643cf87d909ae356450684db1a8a062c360821f1786307c05a858f0422071c0e48cb90556477c71e886508e24c8a60ac2ad09b2136c194945b0db65134677819b22a21e7c3ce8811105e351c553821f182a16b26a3c4d709b613646a092772756127c6a383091679513636d8329055a13642c485ad106a1e84931945d151e515424d944ca8bb0ab42c486db0b5a20d43d092631052476419484d9043e035c5cd8bff1afe02d410881e91bb1516e19484d509b233f426d84d509b2350c15686dd0b1205f40c285ad106a1e84192819307762d1aa2cc6dd0b12065ca2bd44b0649305626c84db0b16162460a54558db649dca29d2590b59514638a86faa73719a49cd936ea89f1b74191544d89b2061426b926319f6127c9508b22a8974abc3ce544983361b7c332849d109e1d06981868a80ff1d0403f544788c2118c5e054458686477aa0dc05f06ed4c16369866526094b662b28e418a3a39028f5c25f23713a0603492d88e071b9c32e465f8dc6197a11fc0dd0b8a097c07d91eb047d106629f943083a70244a0d410389f2023c0d987c7242e080419d87dd0de6106420b81030166074c1b191b90f161c0a3b0c23f0ec2378a738ce7104ba097c7364e719ce2099c740544385b2378aa20c4f5083150fe29e8378a87b1c9c38b543b8cde1242a1cd183038950de04880a0a86b0244a19c565076150c614a81e2a85f0a54126542d8e5603ea8c0d181234550ae1c0834c88b718c422d5165812215948b283b0a7e300ec01a8e669b2313cc0e24d8f8dbe139a6c4c525008607126c2cd891b2614940218d911b1e361406e825b27e107360d881cd039e488a99ac193266950a607185c90831509e9fd8818a7d3149402193e8a8471e84426541f904e20829e4c84d0f420c926d5c6d9064936466c4822d03f236442928523280a388412982711c0a36d40f3803f1b5646049e44e41a33e441c2bd4d9b8ba209cc1254d919b0a36446cd8d929b5703647204d9b83f2010c0f3826103861d1c3949399283d36466c98d8503f2010c9cc81b11b363644a128dab04ce508c409542586320c6c2e882710495508e06f9180a84308a42ad541fa326366a6e6c1c11b9a1d1aa0ec56710cd506e23883b2a35b46b42bd5419863a0c5c115541781220ec26fdc5671bf550563b287191bd1390606f831906364e6412885d11c81504e0478df2a4ff15b493f9204a7ff00dc9ff54118eba0d32a07c7c704054f569ea876910a9503618d831705ad502e286860ea813096c6da532f80864cbc0e1540780a201f2a02c319063638846f78dfea807023c05053ffa7fe0d32a00c03527f14ffe3d7871100f94ff62b683b083f307e49ec93dea7f7134c05a8172a7f301f43a0c70d0e8207029fbc5231cb14fd637f87469b63147c0e291ad22d907e60fc8db0a7d3467c9f487aea7e74ccc0ab53ed81221d1c38c80a4a7c7017c1bd4ded812615b41d94de7812202926efc03f230137363d6919e83f3377c6e6803f03f2094c6f6851f27e1377e06f80dd1bce377c9ccc3190636499e07685db04a1))) (q (q (ReplayFast.packedGroup 6 0x44f61c1913c9cbb12c472e5505a3c610caa72c5672329320635d86b7190152d63668d10a1b700eca8246c58d8e1b1435f82ab031a436ca5a4c8b8946322a86dc6c70d8a0394a724fc79f8e412412d90daaab735648f18436a95752ac1c65559808600fc7d445a38a16143c2d155578a820df2aaacf5704be4022aa9c5d10499554636b86d91a19553e24f8d08aa9b09747c754b98db252e2aa5c01f06f955266338c61093a317aaa3caff1602127458355458a820dd2a9fcb2d093e342a350d50d0d41542e2e8950a945728aca9ed53d2a8a117c4eb4a2baa7e28aaaa2c4632a79550e36c86dd1a75550622e8b48aa7f284422e89e8aa7b282423089dcaa77118c22f8ce2aa73181c9a953338326547c9998154aa6f03a41728248a9d7185c1ae94eb08a154d625b9352aa6708bc9ac4bc597a611745e254afa93252baa76d25929d93586a998d6108ba34eaa99c46308be34a2a98c343067a10c2a85d50b086d54be0dc89b3297a261aa96c4b1092151de0a3952ca30f127c0979186a73f128ca3b939eaa5b12c4210552b84b6437aa94c1c92741549e3ec879e87c715041f1552386ba548c27455258a72156aa91d37325dd54860108378aa3f064c1924243858e090a153d3d30f2d044e15382a502260782a8cc6bb0d7e091ca8c82aaaa3b1e44170463f8d9a065431f551b86a210eaa8cc17f05d918fe25185e70c7e1392a8bd3d30cce214c34555158a7215629a6d3b1025a4d32a36c59d28d9544e2ee8436aa23543428b550f88ae114c08a8378aa1b0d0c19f8452aa1706e41a185db0a2d090e1218c8eaa13097c80155078cd204d423e55058a3e0702a81c5db086d1a868ae84588c8b107490546418c8a1a84320533d8bce1b5c99e5501832a28faa7fc4b7092d53f60e4822f20c94cf6270863f901a202c42288390c7e1a9c9104e8d9d1a138a3eac0b5020a1f52399c665025e1a2c399815699174cf49e547d586ba187c3ea44bb8976322aa28d45101494e6e267939aa9f71b5c27454f984824662a7bc11705554e5e36b85e7272d53ce082844ea72f128c9cb937aa8f31adc35f8654a7370c4c9cd524fa49e139aa3bd1d709c9517ea3b947929e6413a746d1d728bd39c67388e8ca9eb094413b54f384be099c80347858626187c3c293a0a9e305d424a47d58faa0f6a386c4a31c511bde38686f6908720e442154ef8db613a2a76c6db09c151e6a3b8f54a06351e481854eb82da0f6a909d2131da553a6021919e8c1b1834296407f806a01faa73c60d06ae14b2a72c0e903191f063e0838ea9c71f1c90b54e18a6e0daaa6fc117055147be8f7948ca9bb1f641ed54db9eba09747b654d981d252d2a6bc193109d53563fb8798a9a7132495054d1878a0f2c24b4e719ce239f412d8eb0a32346441d954cf84ce4fa2a66c4bd26511cb6368872ca9970ae464f54c997420adc5c054c780ca078aa62c2d50abd530e12f8f42a06340c47a5825f1ffd53068f182aa82fb1b5c0be54bf896e1a72a5ec14705d952ee03481e09d1b39c474654b9864a508c32154b798aa4c7464254b585ca093aa59c4b1083610c2a58c6cd0bce18fa3dcc25f1fa51d3e3a787b906d152b6a5694b11d060e0474254b1870a0e1c80d54af8232116298ec19b26390f8e1f1806906f152b67439021070640aaa55d30109d11f063e08848a95352343ae9208a94f0d7422854a58336118c98ec6df263a498aa51c0e7084d05f623180a782fa13a2051c0a70006028aa50c39b00be50faa4fd24b09d15276422882ca9370394126549980be0de2a4bc4ff09f60a54a18801f04a104de09b80eea30300ec8c0527f867249fa1efc56f07bd465628e9194a3b7065c8ed45ed8a3617b2a4ac041233d50ae01e942aa72312749c853d58b164f529cfc195273d4f66163931498cb065c6325169a7b245a2a49c51d068d51ae0cc946aa8cb127ca3254918076070232fc3190cbd523e01e919ea7f70c549fd52b3898e4aca941c1992505470e18a91c2a7e3010c9f84c79832631e2967c4b7259d4bee25c92faa4130cd4904483f836620fa409c1af10255236047948b8ace08029b5c63126d5522629c853b0d91521e30c8290a90b139c9b983daa90704f424a548180ce0ddaa3fc54106f151f6031818ca8f702c41eb51db8642476c42a5479a8f2097412d8fb4a8f33e0c13390d0a8ef51dc87082671f1951de12e825b1f99445e88b825d218151d62ea824ea8bb117ca2e480190021f7aa39cc29015e2b12a38c22f04d951be2c4944aa8db166428b546b815e4e0493b48658dbe21929dac0b10b120f6a994c1ab26514d4e35b86bb0d392186370865489af068c43093b509ae4d4aa34c6050cb5519e2c49454a8cb04bca2f5463832a055aa30c1992755517e0ca8158a8bb1b5c9c7545b8b8a08f2a26c271049951061658120a7f3173c21353438ba2183a990c03f2306070a97ec2730c1d074e238944103a54bce2158654968f12845a3525b80020d328f3c1af102647bc41f51df852a0b5a8bfc3910811458639491929cbb109c21b4e57809e4fe2727c19922c117b634385ec9c8b0b6437a4e3d8f5e1c6ca014837906e467a719d171286938a60cd86df064a46fc92d4e1ba6860d32701cb39093e34da6fec0b10332371e97980d09b4f11d423992729aff035c20448378f5e1c6c05246c19bd2) (ReplayFast.packedGroup 6 0xc6418d92671c1a037c6da565f87ba5282b2ec51f235a436a3eac58f0fa9543e2ff950eacb7159c2bf5659904a37a2b2bc1b3011e1bcab2ad43d01f54bd60d892f4a68b4d141a55487808601047a24841856608bc30c86670d9a179ca4388410c79521e3bd8789290d4d9e251819526cd594e2dc865caca318042fc8516ac9f0c742cf86c8ac9b0ca480852bd832a4af2b25c53d06e958f625b92fe828b0514b1e5649821a4892a41c68b260636aa2e7c6730a2e0f0424b45cd8b9a173ca41564790ba1e8419356458a7a4f8ab21d4230c79590640e919ca2d745acb14563f85aa08aab1ec141005958ee1698122aa1f1b841698658884b1094314950eaa5b0ef4a9645958b2a549296ec14725b919ce33986770a2d4a562909294ac7314ec3148516ac6f00f4b1487c506990ed626984cf012615b41da5623875a588cb1756358dce57eab19c045072a572ab14c4d3099e58a294ac34d252a58c62e184cf09a2104ab17c4cf099a1a1c252562d89a2133423384152c571f743f543ad89a6133c2b283acac5302441d7480182a6105440084a6ac4f054c2534415899e134406f8414ac4b0ebcb11d1710ffd5886312920aac3f094c6c443b38aca0ecab0ec6e92461586e18d86270d91586636e95e4ac2f01a4b0b5611ac22099c12e8f80ac2f15241bc56158c5a1162b09c343083e4982b08cf4904be3ff2b07c5d5049520f6291883cac1b3aac75483811d4d174e2eb85d30d91582e29f81e29087210c91045cb8b9a172c364538f832e1b649c78324a5b7065c96d529d816a4a72b04c58f03922152b03c6230c42145a9d9c1972765581608581a7059e0482b01c19701621b74b00c589253157fe169855eabfb0b3c97255fb8c4a1952afcc5550e0557dea1b917d28694ece9d980d0a397153c8e555f58db64e8a9e4c6d7057a4f24a2e51cb8aa6472aaf9c6e10d3957c636a80af0ed347143b491c2abdf043409055ed8daa4e8c406880f108a20bc31d95eb8d5616b2a61cee104be3bda7f3d4c31fcd57a6ac48578abcf189422c55e58b1602bc99355e386ea5514af0c5450d9144f6903815e9dab44ac89e8ed4a9d71184a7555df836e086aaeec0190042022aaedc1972b39576698882aa898b576426281a1236a53349db83f726e24a8435a86b726b6060409e920707d20ffc090830505ae086c02e81db011652bc1ac93f988764fe421955d9898a0ff499483ff0455018e0318376abaf065c1934ddd9bba37a2aeac19728df1b74a378326aba71b542d6515989a60c542c79159042153ae2c486d50b5a20b441987e529d557469d980cea9d71f64a7555218a165482ae7c2ad28b1529e30b8461294d5736a4e85acab97017c04541698f361e5c3bf878902d20a42ae4c6b30d721962958c6d52561530608b936b231252eca604c1f8bfa2182582c5510a9a472a07fcc1f258903e636e8b050645001607f800501f14fd629e839b0ab506fe0d781e9009e4fd40df4b4b8db62d2aae3c0df01ba430aae2c6db0da23452ae1cb272b5334442508d04ab2f2f542508ae0a8571474a1555798a4a565aa5ac6d72969554636a955090c7069c43152ef8b1e4bba121c62b048512ee33784ba8c8b18a432254df8c62537aa5dc5492975369e2678da687a3134c1e8533b899e4cea9abd35f26ad4856abc9214ab0f561ca774cabab5232ac15c82c119295706263860b0875511e5e29446995732ac15a8ceaab7f34d4697849f166d56f682181e720fd56ee83a81e7204138f671e834c8a7314e4294855aab7307d4adbc7550f3551fe02f947eab6b0db49b5559380ba564a24ac17f09294cbe292932e83af01540eb55a1ab4232f615a82c1197956ce67e84611a1d56c676b904903d24202ad7ccf72646301aad6c0b5238556ae2a181dea54b1b6c95285aaab532e5c5d882b716f5569e5cb886517593ade75b90172b4e3a2a75bceb72b4e079c74e4eb79d6e07a483955a783da07ac7f1518181ba4602ad2d0852b4741340f48edaab3b567495555a19a1e0ae464e559f973e2dfc15b8bd2ab3b49d4ac053fd81264ff2acdcf0503d23c4297ac055244540ee81d883f1ff136266c492f51b154926924890b033623c23b1c8270ec53a6eacc8e891d6a079c74d5599ab3207ac0f68fe0ab3340540f49070ab2f147482655958a3e149489755938a860782ac8c5c50be93a360ca8e8cab1f3acc80881e920dd2d1636d8b44a88f2ec45d6845f17512f16a238bc4ab1b3fd40f49058ab17147c0e14db1807e36c2ac4c51d024d1826304852cab0f1b6ca29544b8dba512c95c5335825a4cd2ab8c6d92ae20c92a31c12f093e518aac2c8d9093e286aac1c6dd06494f3629293ccab031b742d55259a4b216a2942c6db250955fe0cd957d8dbe13a48dfd1bf258955ee93a92aa96932c4c9ac8b48aaf30cfc19e83a4aaef03b421b55758cca04bc250847ca3db4dec8f69308aa231914a88549f8dae117ca4f945caae705fc0c3809922b5521ea43816982d20b82943d287244155c6a118640aadf1e2c9d8556da3c6116a0eac05503a955ae2559328a96b1b64a5a4c17816202bc60b55698bce1b340cb82bd109e4e3ea11938ea74f069c9d355678cca331aab2c49d1649558e0cd84e8814f1b5c30b845f014d558642285e70c8153d617994f4a9c30154a70555f8da25212aaec19902f9)) (q (ReplayFast.packedGroup 6 0xc548c3950d06860d044c492dd136e133c40b87e5134626fca539460a80b4ac48c383430682262496e89b7094204bc39b89cd0d9a5434261891f062a271c26788190f2a11f496987d910be5a4438492d7280a26ba96bc1012d054ac64d189bf13570fa44d5518786820d0c33392d69347271c39b89cd0d9a5434261891f062a0d041a184cd032a128c4d184e51012204440c93d325ad271e261891f0b16163c4e383eb1355268e22f89419da226ba39bd6910986247c18a968f137e133436881950946218c4d78941136e04bc332918725624cec4d183e71356163c40c844108921cdc23e518790c626bc261891f062a461c08289672bfb189c92f95fcad23130c48f80af016a22441f689aa92835a3c4df833d06820d0c96e84b112821814218494193121cb44a0568f8dd24e9a261c21f09855a3619e834107995a2e2b292f4ad131b54b00c0b12c015a1e14e81e2ad0b06649525683867e0d0c22a498b86820d0c4c592dd13b1130e10e84c2933328dc4ad89990e5a289ab40c589250959fe9bd872d0c3954c6376922eaa1b0cfcb3f44c38442130a958c34308c611744e69621135d499623192b09da30cfc1a188f1821a1152261c4c311e1218e312950c89874d7c4d589c70b12224405884c313a21b3c4319265137e3b44993946187ee268a768c191098a231a431c89100f2268c1fb8891138e4d7c4d589bf067a0d041e6849b28cd130e1a0834309865a044db44c3a8c2271c448935f13560cf419f84c300f2268c37289bf074a03d4a33849b2a611b9637288628987271c9af89ab0b1202c494c89bf0dca130c96f87db0e4603440c891b5118d130e28085090686130c1fb855b1dae11c47685461938e22449af89ab0b1202c4011801b00da022ca30929983321b6c94c55318bfa54c2b40c66f096e1242b3fc6110c2e4da44d7535f8b424d7aa30c3f7137d4b5e4c4866525ba26da932c0b10332034438f880f24ee51849bd849b136e499446347e786ba4b5c22e87e6a6bf0cfc1a080c507c9499609e935e8ea303143a841138c4e0a949328112acfb1554b1a5315859e4c52b3dc1350af143b681390ed04c23eba9cec12d273959e623182bd263959deb3a82a88e1b1c3456c56758a8a18c49f1567385964932b38c143013159be56c872d171159b65c48841176559ae0ca849f249d584623194aaa513128c0ca92888917151431293e28873122c21c4103ac22040a9abc4b126ad59a63868a3aaccf3f147a8825d1f11599631393b88c07180c296540b89fa502ab31d2f101da46228bcc4b722f159860889414ab2b1afc35b865caaf35654abc9022850f1bac14355eb8d6a115aaf4c627055555b652a82b714a153ee5cf82b716fd53de78281531ea913c601e808f01421c4c38d87c70f5e0804278834ca82b189422b54138cca50360978d74a81302c422e92ad26e657d2a02c31507a24bba9e7c195093e139a8d4d1a91b154e763348d74a70f0ae46195339a9de20343df838ca64b0664a7d53218216531a978c63129ed040e0819026a54750546f152678cf20bb292cc22f26de4e749ac409f813e4972244c4890291462e1ad83a4802b007400a808aa2c71c44a034e218b72157a70ec53f0ee9385e00e8015232d38361ee83789c0b1ca40024dff8c4e57f26f9d1630765373e20380cc9b6b185c23086429b2704b40ac4d85aada46626bac195093e47cc99c847c9227094c9f448b5a31e097c06e87878082454226cc4d926491dce2ea82508be7170c06f85f281a705042118492819b03340b280d28d131b543cd879d108a20bcaf586428d0b17942bb86888bdf02c49e745c781624a8c9da457989ce4ce423f44f7a57204b49c3430d8d4e0b8216dc0b123a10b160f586428587496493b42a78582498a144c1c9015e162c42a92f101a10a1e16686270cb908f62c581d18db6514cafa41bf8d7e564c1544103ac22432c12d8fae81eb1424280855881c3142c2818558813f46246504053a6d652eca6f400f862e0c6c18681f91aea06c46e780f504a60c141838df31b263874a09803b0ace468c8f8873f0e8e082c3e387730406014c710809f001e36d406e945b051207440e486ff116a23bc489815106421a14153400f8ace468c39f87c704061d0c40f87450f0e1d1c38c877323e20824105851f0076079c007409f80a638846e78d9301ea094c70e91a30e7e147c6f985670076504c0fc81b106320c6c6ff92672cc2383419d85c3037e040a007c56705b60b742e2827b047a003c00580e123160a1c04f81930585027e04f81971611014e6f98e1d0ace364ca098dcf01ea094c8d1873f0f8e080c3a1881f0e8a1e1c3b981f923e20824105851f00760c1c0d88d75061a0c6c18b827304ea37fc6da8e0505b60b7406e81e704f608f427b85c70de6014c143815126410a1e0b9879f10320a1c65192ab0af10a1e36986cd058903d607a94051b9e37cc6c98e1d1bc61f1c39f9409234503d6a028dcf1b2600eca0494051b9e07e418d80f51c420a1c70281e704f62d8a143d40d0ca2385a07ad4051b6a03746c28dcf1aea07e418c830d062e177429185c510261cfc3a387450e861f1c3b98729104e207c11e8289050e03d40a58151029a0c2c6f98e1d0cfe0b742b3948d2bd217bc10582090daa49caa02cdcf06320c6c6ff940524ce38344238db4acc3) (q (ReplayFast.packedGroup 6 0xac6a34863867e0d0c431886f04c242d421f90b690df0cfc1a19001087e3ffa431c33f06863e1c21f8f8289d7132425e84b1119e28249878a0480af015c9204333a70a4ec202bc511005614042ee869b1216183c47c824d049e0b3c4af834306824b744a7866505b2218c4a5886f09360ccc19f84eb087e110c207890d27d23bf47a590291fda00f404886f50ada464c3478725024637fc42d87c70de601b40e3805701660812486c33d067e0d04794901b213e44447d2803b01f64d2490244eb92be0d0c1a092dd129e199416c849b067a13ac88c90a31e56407c90282ef0f8e4c540b1873f031e468c98344eb92be1994313849b068613ac4a195f912b648346c4885b1dfe3d3c3ca803d069211f43d78131285913ae431894b08ba254c2759314921709cc47cc33d0686242c486843f11f23ff478b8f810076571c8c987250e4e1f743a28d91082d23e6485890d290e0e0447c8d891e8923e61c088f8921b0cf419f90c11ffe3e0ca438525292a47f48c9490b867a0cfc1a190c3200243341c08d88830b061436442a58c4e0a9247ed4350e1345c43d2948e88ef1f1cb2040f58a4a3732049c09306fe03d406b80f50046006c0454271a76e183a049c709012609c423b48bd85aa058a23bc33d068211dc2e1c4c7079911de19e834308661444280833d068611dc307843688ef12f4258851100560cf41a083430b86446c89092410bba3ea423b825b04c243141b090e888ef22f44af894f12a611dc9b345c3867a0d0c6c593e90f4a1f1c21b85c311fa095412d8f9b0ca23f0a47ecf8904c242e432890d68b8714440158341049e093416c82cf0b8609847dc92051ef1170e87b9205212d14568c6849086c30b3c12640939fe60cfc8158343207a0d0481a833d204209c4288802b066606cc049856d0a2a1d9490282d9049e400c2e180e306921e948b887dd0de60ec41b08bdc8b870cf4810803d1e01145619e90210f5a170c1a342718a2a3c0428a8343207a09c4129803d1ea223e606f91510691170e28e90448a2b587c138c33d05f64084129851504e21cfc2e195590389170e19e85c3204122de1d1855a84e30cf481082710b87147c8944271867a0d0488d88b7204206bc1a19121067e444c19988f924be41d4add853721d213e42e185c9225609c486248f98f8e081c43fc83f214914560b180f500da14549af8221043e23f4486960310fd22de2b291288a2b23e428a822b08060c1c182890b122a22dc25192488a2b035c07a41e58da24e7a07ac0f50a020cf4284833f03ca1dd490944318f8e48120f2c0f50a0214240f2851508621dd447c8875a0fe07a482141e583ca10c62188ed288b75044a46443181ea1404284877483cb079416380f5086214042848775220510c647c85010a1207b43ba904283cb03d419e81e52042116c2184471886e1a6c219445b867a26648934431867a250c288802b049a431412d8fa883cb03d44a1851100560d041a1845b206a40f4218896b049a400c117898b08e241040f290110652251c0b141e5855e09ec26181e51fb910c607a845b128610c443a82bb11f121d68dd816288630d0c19e901110ea177421889670936251a4b3c5010a12058c166855d208521d6823901106861444280833d08661a6c167860e88b703d443a894312ce268c4b7825504ba23e40f48999220641fc194925f02c63ce4857820709e20cfc1a1845b13ae0b3c9c789e8934703d443a8967279a07b40f4899922060a5483f49998a0214242ad855d044257f24b7c5010a124f340f490d720c6156c110925e92cf1444015824d12ce23e40f4851520c5259e4b5894306820d0c12a825b045e262c7dc8f9b1f7e0ca423881631f82251e71484bd13b921d607a89430a2200ac7438875049a25ba43ace8712ce3acc292894701ea250c43a896f9d56096c73b487581ea0cfc1a1845b13ae0d047658ecf1d8621d4288802b06660a541278e9905b201544c5840f069a1e943d886f307560d8a4b3c0f51286098473b4947806e010c74348c78a3a15ec883834a81eb0fdc19f833d074a16e407a88c702c60c0418182fb05de266446d48c7867e0cf41d285b901ea55fc51340f5867e0cf41d285b9118e251c1f88225043e27d40b180f524be242c49780b50dba471441491d9238637fc4bd4947918e251c36e86cf02c60c0c5174947918e229448f831f114a0cfc19e83a50b7208ac9af89f528b225061568122923f130c0b1892f0b1602bc48585ad105247648e191bb12f5231e36d88c72ac657d42748163032a0894180887a918f1b6c19f833d074a203c41785ad0b12162c40a87a10b720fec1f38897124e0664261958301ea23f415682bb056a251c4b7862722aa543c448c8cd18f228023c5c6db2bea1624a2941d58a6e07520b1c16313a2131cb4647378332033a0b1c163118e1c26264968c889b06649c084e682c7268c4df816303220ffc448416382c61cdc4e686cd230e271c261891f062a54344d189bf1282206c3c593b1045a217c096969106820d0c384810125ae26bc0828967089a26dc25684910d72497c155444d8986247c18a8737139a54343669187138e268c4df894110be058c09696910e124b5c4d788190f2a0cfc250847d2676113425e913693131adc9d3494189a626aa0b1c941280a058c9588737139a1b344e384c3123e) (ReplayFast.packedGroup 6 0x17742fe947112662464a2e92f11251232644e83ed1249230695c88be917b166c10d48b18db24eca456c6e925e65872348c10d034a0b54090468f8d221a7c34748a994c6296c22f8a5e914b006c2fe86b92396218244ec19b112f162428048939a722cd42508d2c91233a042cbd67525c906fe2cb81be910f099c409803f230521ee6718c9519ca49646604863808a022a3a0c6d30e820c8a41ac6df27651e9e25188648e6714dc97a46f78efe54ca357c1950326064454945c98cde53fa288c1b90cf60bb2284c41b2c41140636e945689d714841a644c3870643ca23cc0b11b8d11b68df93a484f73a7c13d8e8e8127134c04944438dee01f2218c721100d105e15c955c8803066c9e443619e863dbc12e8f7c8693066492843438e8231e21a0c58f2a45024e2c794268037006c049433f856254a219ec49f032a1b44399401b80365a3217ec2cf2cc9058e0bf812081c7486421f80e30b9258ac20b405788da1e9c1a4402b8da64eca00dc05707f200ac0b1845d00ae12f4268843d003608b45159235098e1324258896b13d623244ec8313020a1b44097819507d610049e789d306c2224a0b1c057097a00ac21e801b045a058c4ee8a2b246a1324258897b11ae2864082812f05fa13441f5840113ea22941ae819101621cd43eb92ef044224ba0b1c3f900af12f4015801b08f20d0402b816305fa1444268843d045a126c515953d246a131c26484b112f628bc46b8a190c3e1b3c09786651032206c3988795107211f4906833d0bba064c45e865a867b1b3c8e3815902ae483401c825f0be5058e25e84790682015c19e833f074a0fec1f3806d114a27d41a184bd005610c4058819102c6130c5f48c7882c7064436780b10a22134449780d10e3a1c7c3e8879d25de31e4222816327a60bbc4ca42fd861e0c54261892e80af12f4015801b045a126c19e833f08ba015c1d283fb07ce01b4275819924ee203c40a871f0f42034405880af0886131c26488910985015e36d845d09a210f45159235098e1324258896b13d623244ec83130c3e4dec0ca866510120bf402b873c88f312f401584d1003608b4513845f08ba28cc4f284c7099212c491a8a3711b628744bf812f062604140ca83fb07ce4dec45489f906c34a3c4044341897a00ac1b08341125e1abc41988350fb21e8423c85090a022292284c3fb07da27744fa835d25dd140636e95d688f312f41b085010a12058c23c8225114a156c1d1891e8d5f144423c85ac89331b742d644798d9e0d0e2638a2e868312f41b0802b0a0214241a088a507f6156a1a0c4c30dba0c3c9af89f50a2213441a083430192065ca2c80b1081216b415683a3106620a43ec93b525be480c222844722ea1c1c330847909322862288c5890b1627d49af892e86c300ac00d822d09360d84275819924ee2024a2a858b28ce1174288844326be1324466451188ba126c5a5858b00ae110c9af84b113e1110e49383e71245015e2c585830d5e1aa4268849b067e0d040978d7508861c1c05483e5098e28044938057098513ae22e845f09a2224c4569235098e13242588887116221ec44e83130c3e199417e83e7112d0bf636d858905f90d861fd836080573b4401544318992235a17ec431103100ae24d85110a02230450a802b14221b3425e8a0909d6233c25a9241140a1774307866505fa058c480819b0582520a275c4b11412126c275402b80565a3c504402b8036230419e834311a6218c0b1822d067a0d0c4a5802b2a26281450a9449246a0abc4b948d3867a0d0c46988631295234e116923512e608bc177898e91830cf41a1869b086d13ae2758a0490c7181421b44eb8dae0cf41a18437142a19942ee868b10b610c640893ce86c31404284942085e34fccaeb40578dbe0654273880b248220e42ee820280373b4402b82530a22140400d863524821a6c3074023832604bc0ab401b80360ab402b82530a221404920869b0c1e008c91a82f10652058c0158a05144625dc9ac877b0f2e498ca6b8a190982234a178c057003649042ee869b04a61444280860f004648d415682d502c60d842188a1505e24d62218c49b2892080c42c885d0efe1e849ac94d714121304467436189362614a24820312f6217426087a129ae2302178c49b0efa1dec41c879724c6080c51784c111c2064c19042038cca1b4c345402b86820d0c96e84b50615008e12992410a22140434d860f00560d8200dc05704a61444015834106860bc4275824d049e4b7400d8a11119e2814b328a1524824c542ee81a7261e282200dc51104a600ac12782d9067e10c400d80230406218c47c8f1d04c23baa431c33f06823ec413090ee8407424c1308f7480470cf419f90e504c23e9200dc023067a006c19f83411e96406c8148fed1dfa0104048856d04061d9438c87ad01420d24064837f011652b2218c33d06820d0c21f88631216407c7a790331fe20e0421887a292170cf41a0834304c23bbc7d38fb71eee23e6048803b0a4a15b48cf940f0f4910c621887a490c70cf41a0834321ea403c78f909521ce02442b6820307021d746c544eb80ae218c275486f83224d32275d2410d3628542ee84ea85e3015c129849b0a2214040ae84c1096a132c920860f0bba21bc4318a151412281436893150cca25cc34588530f124dbc4c782f102c60abca24486f8a22))))) (q (q (q (ReplayFast.packedGroup 6 0x240609288db109e073c1a185ef11a610244e18351039e0d0c4d380b1074a0d6c8e848e38bfa196a470c6db0b124a5c99848db824a213c44648d79eae095c804484f843a073a092c8d3109e073c962879d105e1b7c09280a92bbe160c2d648cf888a2262092c8d3109e073c1a185ef08124b143cf87d925f2126c092889525be219e1d3885386a20f32092d2c50f3a20bc3cf87210f36211497c86df0336073c1a18503036e142c62b80d111ae4a9c092855913f6563416085010b521aac2c2948d0c7a1f1c40e8866824b01b4962879d105e4be424d879f0dbe066c18781cf0686009c28781b71bfe25b415a85ad0d561aa42c1821b02f2061c46d8125119e0b4c1e189450a22214c4c648db836e37fc4b6849b099a06040c395e713da04140b992a1029e232a46bc1cf06864a9c47d48d38442073a427d2c50f3e1c8497c87970dbe066c18781cf068606dc4fb88a701624804036884f0b061792467c3910799213e0e7834313ee1f6426685ef036e0f6c1ec835b074e234c10d8181109e1ae433093690e7a1114505484f893606e41768497132e286c467884e91a70e9c1ad849b0d7e1aec9b48a0b088e11140b98da70252125c50d48cf80da133409a8173119b040491248c9893e4be245cc309145922060cb850090db02c49d94853845e05a2427d585144917be1ff85ee8def065cac145ef839e0fdc00c8021011606dc4c485e5a5ce086a2d3c2c10a0115ae03c88b08ad3566c73442718a26140c138447783024a821a1c0c50b42577a134c5892b0108e6201808a839f1bdc48e82691172064c0e78239126a0bdc37183071236245c09688cf06421e6c3cf87970ef22114398878908ee24b426383430ad21a74330866f05c224ac12f825b093e412a2b4c6f7123a1b7c48b88cf037206dc2ee85fd1266517449492f11232186431e4343919e06e40db9463125619bc466869c8473073c13488b90b4a1bdc48e867f04720bcc48d8477125a128c333812d0da6064c63c9335260e1e5c3cc878910720d0c171447787fa073a1a1d1c705bf11dca464239926a22e437b823884d3073c16f892d04d2126ca9842df84d2126c1848901126909a617a891b039e0c241828935122e09a4114888084d3233c33386f7123a065c46d87991072488449993b710ca24b20e7c1cf04d20c2445c4269839e0c1c0e786f7123a064c49886dd122e233c192879f10221b9449691f3039e245c13486e5125a233c37b891d068624c424d8153093e24ac337869d0dc224cc16f88810bde2494a5283e712410b7e49886f711922472134c6f7123a245c0c989310dba233c192879d105e1e5c3c4879b0ef2073c17b891b025a19fc2b4933305c209a413682df0d5215ac291808f04021f1c40e965b2b0115a637b891d122e064c49886dd119e0c943cf873124aa08bc48c81b9036e126c0e783430216491415541cf8dee24d442988b9039e08e648b82391256144418542398dee24740c988db0f3220e43cf87950e621e6c3bf88cf036e04bc2508665121a48840ab847d1266097c2058dff2c4224649ac8928839f24d437b891d10a622e40c988d3109e1e7441787970f121e7c398879b108a094c1a189310dba21b40d681b705e6246c09693b12612235c16382d311c6038448c8933046e08e430c863d0bca15a42d38587039e37ac9e945a78e721cec39487670402000c04780fb02a915a62b485750b4d234e1a181b9055a09da429c853119e0c1448b48cf8dee233c48e485390a61e6c4228935060a1bdc48e82f5123624c4469888111c224b4485928291c3245c37b891d0dba06e40db93b71266210448c92f1125236d41fb892091a7214c3cf8811126a1bdc48e83ff125a1324470885d83364eaa429c6f7123a513c49843439262214c4698343060a22e21a1c853126a177437b891d068624ac42e890c86871bdc48e893110a6234c49a85dd0dba144448d8667122a0d0a42ec85d0f4231e248ac5111236199c37b891d03261b7418784a3125a0fa430289251266134c2c489151232186415b873d0f2e213a48ac6f7123a0c3c0dc81b725e224a430b873d0f2e535c156924c91a724d42ee86f7123a144c0dc8503036e245c30788d3125a1ba49db88b90326236c3cb87990f1220e4486892b0a2212ac48d84ef276208bc0bb95e912312436250820291a71bdc48e8935122e17740cd88d311720bd448d866711b61e6441c920d1217126c480c49d11c34aa449548db8dee24740dc81b7109e0ab4157924d1231234e37b891d25da24d2467c2bb11c5214e2ee86f7123a24c436e8853061222e40c983070d361a5c48b84ef125a233c49088e305764ae43cd88450bfa24cc44e93c90c7a249449486112695233e37b891d2cf2234a429c93110a624b4467819d1171234e2fe8932919f05d437b891d03462204941849f257224ac3cf866f259e53fc3ec8c871249214e37b81a904551bde0dc81b70dee59cc48c46f791a61bdc177891b045e0c0c1138301126a24c445c86670d9e4ec43c48853119e1a2a469c2fb122d1bde37b830111711bde37b830312690c3618682908def234c177891b0cce17740db8dff12320b5437582ef123604b432c86251252235c48b822f05c2238c3c682b10ded235e0dc827691a717740dc89330bce245c1688276919f126c2519329125914460a38510919b) (ReplayFast.packedGroup 6 0x88c2dc806f00e60e5c1ce822b122e3f648f082fb05de0cdca1589390f4a08dc379427b8192072c1648089037206dc0f6856b1d223a6c13d8eb7080a088c1cb839d1d323a5ca158e948ad70b2404481b9004206dc00c808b074656f48339059210a0e7c1cc840520ee50ac83e42c9811200840db80191dea07b473291af1e210a2e2b383150076147c8d192cd0e7e1d1c3a187c70e32207c6f18de90af6199c096858b0d9e470c3b5828b2add072e0648089004206dc00c81cb0592022a202c7a50f5e1f1c3a484039bc608bc8d142c9874641c20e5c089036e41cc82a85671e163f5401d8125015e3a4c74d807904460e748369195118e1b3c3b4408981120bcc09281c90112072c104c3070809072e0e58209011204940e48229060a082e2d28253035a24042018871117e2584442931312f1072e044812503920c1417d81cb055a24044b188bf12fa064c2c5850083970494103808905f608ac18283070392140c285820b0ab20d0c0e5897912c6260c97688be84170494103808905f625dc11542098412088c04481250392081c18282fb0456035c105890112c5082e092896d0416072448088bf289625f2104c223011204940e481b703523a6c48a896d055a0824114890105a625a44b1856b1109088e281850b0ee9072e0dc81b705920a920d4c021003208a404540898112072c19481a9024a081c11141a98112217408581a9106b035c08f408983960ca404489bb106a08a44e186db024a162c0db81b910ba4bc44d682ad021637fc15589cb0c22117cae68642906b072c1948089137606dc0dc885d25e226b4156888d033237fc05389ca8113072c0928089036e06e442e92f1055a37fc4c5898f015e20d44588a28931f2284455889908be55fa4c5c85d036e06e40e5832901120494103822b02160aac35c86b50c2237fc97882ad131e262c450498f80da065c190879b0f3e1e5c42287310f12262c4a88a290db218f42ee85e7145a489417b895b0d3a23544c98a17093647ac92a498baafe0fe44bd4089845206dc0dc885d25e2072c156810b1bfe068c4c2808912f725ec4f389db08be27524c2d57f144a28a44bfc689289d25ee4bd846308ba283a4bdca2908c2281a42ec1cb06520ab409281c912c625ec42e49758f3a20bc24c812490bb072c19481250392258c16b82ad040e2214115819706421e7c408897f0612260c1fe897929a604f442e897492ff258c45f86e7274e25e436f897f26f6260a4bfc6e70bfa256c9e78974839704940e488e1126e25fc44281cb0576258c1808227060622fc4be89830b1653344bc8925894651520e5c8e1024a07244bf888510e224dc0e581b9004206b40db8019124a566474d808b130a22fc4c590171fd23fec77c808f013a0d44806834f0dea1e9411986f2931706e485d825b1f3d26160928885015e0c0418489630056260a492c9250b72140c28583f70ab5249609281c912f226144b18301044e0bbc18188bf124a1cb44c14985824a081c18f93e692ff238409281c9044a258c49b82bb044a258c4bdc22912fa1b74191879d105e47140924977836e25ba4b9c22901c225be06b8e9a92db06dc4b5d58d1d45259e3128702830b060c0c24931832a24c2497c4ff125d07960ca81e4913b0b0444e44998b16126220bc619082d257e36a8db4884b141c212495b8cde52fa4a9c1972c31253e05892da929711743ea49478dbe558a4a2c6df2b89250e00d8207024a498249ace5d087524ce0ca924e92631b44645492f8a0e542a1a0c45d06811e162688784925b06cc93f492b893a26ca494c49d25a503fe0928951127a03fc4a246a3832e1c7438f91d90f3a215435183248ad715ac4c049278c4a307a492c12513262224474899722e62582491c2070455248615a886485171dbc3b6817305161ac248fc627183d205e08582aa841b083440b491d893e20c248cc25d27d5236e2c586db265a47da469c8c5094626ea43ec8d3094621f2469c8d1093a235243ec4a1142d213e33086650cce54ba2f7c6d32bae31e443c4479827a12d495043438452140c2858342880b24044c14343880a156a11cc3ff04470ff411541cf8042006411c4125839e17bc0928223043a26ea111c5ef039e0d0c09289f3043e22840cb822128de2892092c1cf043e088c43e8199024a213cabe88ec8447049446d822308f216e4abf8125039e0d0c4468919134d11e609288db044606dc23c8e9b055a4c7444681cf0686269c46989198f16270a23cc12511b6088c0e78343036e01b4ade931d111a269c0cc847911a61b6c4e142238bde073c1a181b70446102448c83a305aa246eade9102923306dc48b8e991d0e0ca40f3958e922f06dc48b964d03d63f7248bc1b703da0ca4ac748db922e213c09281b9036e236c476890f263a0ab415b924d11cd245e281850b0b72156246dc84f024a073c1a181b7122e3a6c156931d111a269c4e586d7264a203c41792a711b5245e42781250bde073c1a181b700da56f498e888d134e272c0cc88d32aa211e248ac1b706523a6a480c2c711c306e40db924c91b708844e141258bde073c1a1812511b6066442789a711a610244e186db11c22404036960091c3270c2c486db0162066426681b701c20e5c47094670b5a37fc24d882912c60c4c48589ad020a1c1c094814f25422312485c10d2bcd)) (q (ReplayFast.packedGroup 6 0x7ee13a85dd055a073c0fd82f504e2261c4ce8993289211e44c841fb8616231446f851111a2512433288d50e82126cb0e41cf85ee0c2446140ff84ea03fc0e785fd05b209d42ee82ad061609c40fd822f12ba2544333874109361274954894c83f706e40db8f0920d2414c01c8de90d821c5c82f8727085a03dc06f9060839f09d40dc81b7127a2314117830904e2273c4dd84c9255224ac83240ff85b2052c9f040e1816609e400c832903f60b5c12982ad011204940dc81ad036e038407f8f6b1e823d747718f5b0ace146c20291a306861714904873f0e8a1d0c7b087c70fba209c40f8de30bea507433386cd1ece10a411c8f6281ff006419480b304f20b5c1798307055a02240db80ff041a272c51c899b039e1e6c3cb87550f124ec411f81f0841b03fc059827900320ca416b8253055a02240928315037206dc30c82a51e1241a47e98de120a60a3c0a88567259a0a2c3bf86cd0d020832152c0dd054a377c40942a581ba171409281ad036e3f4477a8fe300721d840a985670a3603ec16e8fdf0e4a1c9c39487dd0f5620ec90485f51fae1b342148fdb04730cec5ee84f90b1a1e1207fc0b304f2006419482d705e60c141568089118a237446182a50db20c8c11b879b110e03fa070c1b701c107ee04481b70c6a08e40a581fb01c303847b641fb836e0a942e2823f1fa23bd47f18f410072146c1f881fb0be61b047ef8fdb08523f5a11fc919047e0b22152c1b9036e3c247e990531eba00e46ee8812847302240dc81b704720a947ae8635036e0d0c7a043f1a83a507c2f64343836e2464164c03b1dc50a9604481b71ed908e6059801901120b4c0fd863506520ab40dc81b7127a22ec0c983210f361e7c3bf879527422524312810d2c424dfc205894d01c208e477a8f09047f00fc48c4239825e00e40a9847d0d4e19a411f828e81c307ec0dc81b71fca41ac7899181211102ce00c808901660b3c1698937047207ec07042398166006404481b70ca23f8405980190ca20b4c1678937011206e40db823904b6419a11cc0b30032194404481b71ed1082601d81b9036e096c82992a30dea054c82f842f20c907ee0dc81b703523f9412d906a835306e40db82670f7103860dc81b729b63d02059c0b3130206a40708089036e06e47848ef512020f540e5c25b1dc506a60598089036e06e44c08fe320d224041ea825b1ed503860598981039604940448019055a0ca44e581cf0f2e476494e89fb036e06e497880e1045207ec1fa898481c306dc0dc890125e206a407041fb87ea0fc44bd41cb80320ab405983291396072c0e7d44f064228c40cb82291155072e00c82ad01121e6c07fc75503e102ce00c8329055a0224059896305ae1b64191825304ea1e6c0e581cf0eaa0d0c0f840b38166240407f41cf837206dc77a8f091dc607ec78941cb837206dc7f190691ed607ec84440ff836e06e49788089035203fc7f041a980320ca4092820727cd03fe04481b703964214070c01906520494103822b011206e40db80e10352414c4b681cf01fe096c7ad41cb811206dc78841a980320ca4092820704560fe401d851f00320ca409282070456169404481b72bba08e48ce897b10461c643d68de903520f2cad881531ec906a604481b7233e41da070c0190652049410383eb045502ce08580d70346047a00cc019011206dc0598fd5039603840d482c104120bec4708936841306e40db924d12c506a61ea89011301038600c8089036e02cc7ea81cb057e23844c040b3803202240dc81b7035202cc0e5905d059202240db8019035202cc0e590730a3e3c2c8d18743103e08240709070841306dc2b5905483970ac415c82b507aa0bec4e541a9803206dc4b940b391c2006404485130372140c0db89810166089c17d830301c224dc307906704ba0afc88740b3824a221400c8981011206e40db89630582065c19086d920ba3c2c83991db0f360d0c355884504ba18f200cc089024a081c0dc8021036e006415281cb016608240d481ed0ed21bec7848e650e2a3c423b4c125040e06e401081b7003241a474e90850e2b095404589370aaa082e17d822a841308a4112897d12c60aec49b830512ea23020d4c089024a081c0db88850e2a258c11582bb126e082418282f3041606a44b480791cfd1c560db81b901123f4c17d893704ae3d0237dc089037200840db801903da0d0c12a82bb1d22419c4b18225235d0d0e28f803b126e468c183830505f60bcc3a38743130622fc4b189610e32207c63c87970f124c241a180c928050d0e09282070ad608aa059c1cb036e06e41528089024a081c7ea90551e1641cc28f80b301920d0c49b91a305f61d0c115881f0ad716948ce4343811206dc0dc905d1faa0b2612d8f5e816706dc7859055011e3f5401d9073037241744388125035a22141148225068625f44b187130e321c542c5944f0f8e1d1c3cb8de323464764119821101661bea0e5c089037206dc0e582c91faa417482a8f0b20e600eca0184038e261c643e3874708050d0e0db8fd50076500c82a42c983960ac415a827b044a24f41838305139e06dc4b78225118a049411489c30b160d0c4698b4b137509ee44182fb1119072e0448021036e006406481cb05620b2413d856b01160e8c7f0456b836e02247e8808f1fc606e47e980c9024a081c0d68e9b1cfe) (q (ReplayFast.packedGroup 6 0x269a067c199015e1c8406780d10db6204427395f5099a0c5463793b501220e140e7844702e6053c25487ff22e20ecc6f688da839f02bc2c591c5105247648fb82111bda1be41b441ab812622bc0d58303111906b620d84548127008401386db099a04942c58315012622540d692f92afe4b140cd959d093a1a0c3cf879711361cf43ec861125de0d6c222938d113106b6446830110f2075413d872d1111024e01080270db604942c580af033206ac10585ab250a49a49c8883310521c843ec91d901a200c404980190359024e09289a70a6a024c4b141ad804e00840d581990db604941059269015e162c2d588330e420344018882923b21f6495284a327224a149ea84dd099a0c040e781ad27a64ed40498445070a100a105c20b024a1b6c985937a87a71cb4474420b824a162c05786db035a4b242ba819910221c843ec93ab01a2033c0188c6f01220f4a0d6c8cb0602269a0d5c1250042009c0d4d2c50f3a20bc24c40f3860608aa013c027003253344834027804204942d289228043008401381ab035a06a428781cf0416089c0cc84cd024a02bc18a8873134e261c2c7851105ee0bcc4d989cf0df604bc24f937b0da2213c07993908417049497c92c50936128c24f879f0fb2082c4c6899d13224c8c371866f12b60e9c1e6842d0921082e28882f71441073e46181cf0a220bbc46f88c510fa4be2079d55f261e20242b5966b0aca1cf42f580f2835306b40d5802110f222840ea888881e7178c0d483ab01e603c429992f483ab144444d849f025e0bbc17b82f3111a22bc44186df10ca4c3c132966a835b06ac0138021024a0c540ea8879112a22840ca812d044e134c05a888d2afe4b1497c879f0936128c24f87d902e622bc44d932325de111c33783a703590756013822703aa06ac25c8199024a02bc36f957f258a4be4632879f0f2e1c843ec91d901a2006401888b311f604b424f92ef253a4fec0498385088e100a0eac0210a1d06b6248841b113106ae1808021024a06ac44a88a1111a134c2c786df2afe4b1497c879f0f2e126c3ec932325de0e9c18488af093a226c09e85110926222420d88cf27a506ae0d5820b117206b418489fe835b049436f8c65258a1e7c390880700621e5c8ec87d925f255fc2c7932325de32e494e8091035a11cc04981d4835b0e14028833900da4b143d087970dbe06642668125015e0c540d6885f088a0da43dd87b500221f246f68131119a1c1a105c309139d06ae105850f035612e229ac1b703724bc44d688e108be0b3c4e541aba58a4be43cf8797093a1f648ec81ab03ab049499192ef19724a746f687cf0e0a00640ea450f8032241a105c125041626ec4f986d32bae1e5c8ec9609120d082e09286d1097255fc96292f918ca1e7c3cb849d0e421f648ec88070062024c0d5c47913dd024e99192ef197258241c28ded22c61f3a013c021004e236404983011385024e5128309146a4be424e84791435009e09288a7004228944fb8027146a0c0c4e1957f258a4be43cf849b0e421f64403932325de0e141d3885313c1009e25192f913860bec17789570e5a265a010c027024a081c01080c7098a0ff42d189f70dca024c09282070415024e51a88a711b206442698125015e135418a85130052009c28789570a6a0c5c0d586ef05de265c333812d2ad6286c0a4867d031a1b24080861102e6024c3c886cd26de28c4b0d897c8a6b255c51a88a711b20644092858f09a621dc18a830b1386144436985ef143631943cf87970f321994250809b013a1cc43ca87d923b220e439e868b0d1a04ac8e392d525de4a7429a85bf2d151c560d3811e8df704942c784d3117606444ae8315061624f416c85110da631e44a6879f0f2e1e6433284a1260a1e543ec91d90e7a20e4345851b25aa4bbc65c85330b7e24b2347c3811e6512e600c88ec841b083408f419f897204f40cf406780ce51f2340c5530a9e07ea339c6db258518a615e88808bdb13242ebc33b02bd173e95b922481c305ac0b680e08b2348a429f80068b1b04bc94894d529ad15ae09781950af115060cc927c8017114c9b5862904990006000800b01f5142e285853f0a7a145e035802c85d30ba41854503a5b240d226bcbe11896313461987d5189d12166c2961729bd101625584ef02ee4dfa201c74f03a90fd629f88b6806700cc03e43f38a82578200dc01b2ca10fc600d85ce8687006c339433d803658e20a2c01b02890cee00d932a861b006c58242dd8036581a164c01b2ae50a9600d946c851f006c26b428b80364f1a05bc01b016d09c600d921a847f006c2c84239803647a2087c01b021d083600d915a8413006c8ae402d803600b20fdc01b0a2d03fe981868e81c31e6c3cb877f0f120c32059d4c31e0d02262eb8485084d00660dc81b7011200641568329016609e4070827505ae192432880ff0bfa07ec7b58f411eba3b8c7ad8403007637a20fdc5dd02960c2c288820d139e26cc250833d047226ec9d088ad2c4226b207fc0ff03f617f40a582750bba0ab41858511041a273c4d984a1047224f49d08209135a10acb104239909e04943be878110721db4906868b253a270c36889a707e626ea104c1b71e1e3f7c1049082841b1774013850f03260c843cd87990efe20e49d08239121a08345094239804e143c501820d92165884216842b263d) (ReplayFast.packedGroup 6 0x115a4cac23f132928065cb8bfd039232524ffcb1516762104585478599c62ff464a8ce10da2163c3c240e78866039c9fc49fba61e339226cc4d90d9127e6186876881774c840d18065017607824fbd0310702040a4fac2e7049527ce12982d693e301940f04421884207ea4f7c2e704de1f524f6c35b25dd27ae15d82c107a927a630b82c5253921d643a8ed293cf1b6419149e5a97659da4ecd53913b127760e381df0b2307e42c849d9990208fa460d48129764eb41ba41118636230408892f09127224c0a18b3b093e34ca4ebd5fb085a50524eacbb3175a128c56c410f82fe026408740b5816a45624e9cced19f2328c681894b18112746368928a92df09044b748b7916e118c22e8cbb056a34024e7c0431df127360208ee0939718b42a549c783ce421a4e1c3190319019e5c18066937f17f4af949bb81ce10da4dbc273268526ce1b8802c935f2e9c1608d208e670cdc39949ad972e55fc5d649ab972e4c745d647b98dce195436187b8934f2dac5b18b5916de252c5b449a397aa55fc5d247b98dce1954b1a86b90f712676b0b837529024eb2319d2f12c2e4daa033c06707aa0b049c3453b8a7618ca4cdc387070a445a4ccc8b902060e1c7384997830e05e409049958ae607ea4c9c3b90ae526461a88436931f1dd48e4498d9722199c5ea498b8daa190a4c3c6d70d9a35ba4a6c5210a4a5624828467585da19d44a64985825e331a4b0c6bf0d6e19623a7c3190d921d3c4b0497d8d7225f24c1c2dd0ca92606251956492fb15cc49e497b8cf652f24bccc530bce343a4bbc00706f525d603281dc92e71ae417382aa92931a544a44971927a1b2212fd0191ff6097c7a3470da88e2e5c5d9870d175924e680b89391f4125be1638c8e92db16440f14969832a064452f4963853a1b22005d1b10015258633a81fa89b3136431681fa92af255c821495da192096c7d648b9acce22e4a8490468d1f1a3c7974957a0460e04817495199a2329c69c88411a6d253633c81fa92931a64364493d8c5e18ac0fd459f840e04942cf859b003651e22b8c5710d9124e612d90bc926f192432786c8925b151cb43492b8d721acc32b49239746117c5cd4917833a428211cc2dd0471245608d81190319240690f940281df06040c380ee91d31624a2548e5ac3a1022470c42d08a903f63a380390e521c6407e48df8d0e36c246ec2530499236e28f85231f9d236601d94368df71bec1ea472780361c9a46ac5652321108621083c291a7175412648d1980633ccad68c9c891f123c467c5710785233611382d6919756e419246a38d46253a463cb6b16d22d8c5b38b6f0fce293a1d0c3a10796035c2dc88c708110016048815300720294a1e8004918f0ff4b0e855e918b478c2d79444918700e4b2a94368df71bec231846118e923062e98434917f05141df809891770b5437586589173599c133825b21b122de65e95b291670f14164414389461274599413f828604fc01648af8cb21884126459588ba313a061c5290742165402283c507da0f94061808a8d470ad40e486a28fd34ad415b87e90f4236aa456c179251922ae18d810b0319229e36b819900f2584205dc1a301760632450c41b2a59226e20d84b1277522669bc92d125212256255937f111b1ad42774889a9920b04a654887834e57ba442c52529d1220e4a1821a80cb0194030818c9103096c9f4487d81da176ca1748798cce4d9a43bc0b10b124c9a439c2671b1121c6312865c90bb20bc0d5406797062d8c1ea82b716c9001e003806687e7001c1f9484f800e583a3b9c0070ee520ee003964e8fab001ca3a45cb800e172a3dcc0072bc51e1e0038c3c8efb001cb0d4775800e522232fc0070cbd175600385d481cf001c0734219800e08623b5c00722d11da600391e48473001c11c4761800e45ea3a7c007236d1b2600386c8831b001c0c645d3800e174ca51472785ba196225cc00700ce0de2003ca0d000e16e425c461b881a186c22747258b7257fa38bc05d25811c1628384ff0ab51bee630845f18b91be627f85588d07148434146ef8b72491a346c03503d2395a341c25f2485074e8b887dd03a5009e01384a3093a2bfa2f7c2ed061517ae29f855a87930f241e145ab8ca238822d1c49d15bd0da621f83688b1b148c12e95908a6b118c22f8d2a89b7102c21a40d981b2136a299ca4d148a127452345118b8a21a226dc787231d135610d822a8973135426d83a31afd121e0278032888f20440b9844709d111d630b86d522e911ce5ea85e717a5111626385fd248910e615482ab058e093a201c48708710f4e30f94f2851b5554133954c822352ec9b5400b8016044422a40279602128463e40218032009c472830511660c1c48882fb11da31e43cf881100424dec1f4890684f7185c23094b88417099c7bf41d58c4a1962013c02107d6009c00c891100420494103822b07d20c04177890707a622ca0e7c19d02c64a820d5c6db0b5906a6036812281e702bc2a0409389421632013c125040e03ca010c1250042009c06781a90125033e36d858b239d024e01080930356073c0138c6f276a033ca33847308ea066409280af047a0d6c36d84cd024a162c18a81b9036e16b48ba88331052184422293fb23b20404108828d055611644b840cf835600840498027024a1b6c2c592c9024a033c0e7c9ff0606)))) (q (q (ReplayFast.packedGroup 6 0x427eaa78b2aa12b2cc424f8d24a12712842518bc89fa33f44562508396ca4be45b7507f95222a4c24e8a9893032604a9f4e61810e00b2720c3bd03f5107e4b585671c823c7c8114209807a3982012c025083e0822005d36b0015400e3328d0491a7400c4694e2994e238a453c5075898e10ea102cf431dc23d34047856d040941ce24f8c7ea0db25ec14c91b2a0d30cd419b91108e4f1c9c1ea5067899a13442698d42a0cb020c106506384ea1944936503da07a314a510c1df2b5647ec510472794f2117c53a454f85ba19742a7872681df086c0778882a0c30e8c091505d9f4a54424f7c6b313dd415636d91c4939716744e5498789ba261a438c6e910e1123e04b848e93c3008411489e08fd311843f4485d8b122172223c4cd088d11d6268847494170c1c5054a1d862628724f7c6bb13dd414ead0959ea09716142c384f89ad72f3424f8bd289e7209c2794b519ad62d4c5ab849d16a13d2e0478de9242208026b5cf4b0946127c6b541858b4203140c25047810e020c0164fa58d6a3e9281ec19914e140d60cc9500a0670b0415c8a80a057282412450299cc639841338e6aa03f0174431406199421d440304bddaaee2f72507d537141e092249ec93d05ad4066a1785072861402614c82e70d91400e18c82489ff30c2c18c8ff8a0033eac7ffc25b218d0cae19586f09ff758348628383219d3fe60c682e90d91230697888c09d4f3b0412e8ea6867b0cf49b44c7788be31da7f8cbb32cde2eb27a5cf4b1ae13fb60ca84e89fcf2f6c5e984a315c93f968f3911a927b24f440b4fe3a36210da7efc5a9293a262a7eec6cf2bc93f6e1c3838521810bae14b8299030b0bac0c2818c9fb33b740f490869fab0b5c0d3927080c352ec0ee95ab00c20f927e9c2cf194102d60e480b49fa3128c5664987930e1b4436d8d729f830b2408f4817902e0b5a4e5c373139501ae1cb806a9f7f07a475042eb831a0bac73f4aff95fe07827dccf8904553e9e7d395829f6f58848c482d689b3043422b86b50d721afc26c4fb1897a10ea7d3d2750b513e9635c86bf0d861362074c0e904993e267658ca10ea13d3e95d929c96273d3c2bd48fb91f60b0415a8b129f0f31e45cc4f838c723cfa7c0ca99094628fa7bfc6690ad530c600f8c309ef724f49724f79a53e2e6a7bbcf391cd20e1c79744c3a1d6130c75a4f75974a4c745ea4eff8c463bfa7b7c5671e3d3d9e52a931d14bd3d9652a8a5f2cd229927b1c03d1c813d762b38e409e9f441c1a6410f830e043a3a7c54b0e9d3d2e2508d668b47128c2d14f41844252ea799c5fb0c0e07ea795c85503d60342794cbad172e2b645d5849f10c93c7e28f91ad03893c7667382c11a6d2ec67758b9716ce0af45d84f0f97a62e7c15e8b6e8a2f0264164851693e316444f84ecfac2e3b3a785c4632afd3bfe35c862113293bf65d88b7b05662d9a77ad56d14c50dc61b8806a9ddf2dac1ea845f16dd3bae4f58ceb057e312a30ec61d11413b460b589328a1b14341e383bd26c13b3ea6f8375290215141544ecb8b423b0e062821a9d6f132421d45f78a3a44322f8c5270ab113ce2fb84f30be13aae8e693b49d3f12749d58541101205ac3fa92909d3b49741d24e99845a466274bc58328a93a567af81e91ce53a4e2508aba9d233a04229d1891942114c22a8547298d3a3e313870280a7014c0ee94bb03be0454b0a4e878a7a156a73fca09049d39de12691b12cc139c68d88434890710dc241843a9ccb560c19289f7aaa235b21b0c36113ee096c13390909cbb43547e0825b208135fe32785cb1afd395e39092009bdb44b49f490489bd7449c9f490429bc3345424e8d069bbf33b4673849d19c9377659a8d2d012634e26e6cc17276536d6138821a9b6326ec49a4da781262f226c8c523229d22f6282922b117935fe33e89369aeb061c10d4d47852e0b940c64cd184361684aab415d82ba056c0c64cbd8c0a10ea4bec6bf12f932ee27d926a9413039450445938b26152a65ccb7b2cda2ec2651c6270ca927de7f38ff8917327dc45c4c8b98ae440a640cf9f202a096c85d4c7596ca4c745b74c658b5e478a4e1d5530ba203a607480e51386092a2b8c1530d8115be2b785709203159c4804c5d8efa25b262bd0eb070243ca5c6c043171930f60bc83e492e30c6c4b8462f8c5e4b8a619c50509fa156a5eed5031269273601e89cc971b00ec01f8ee897071ae435986548e67159c39946f98a0e1be25b1cb8d17160d045ad4b05a24a36248204affa3f61642522c43b086e12ac2134a399b12449a51bd08f04b63dea51ac83f22ce37b2519c34512ad28c61c294068ad7127c2b54439821610e2517c51f2cb528b625a937c94571b549e04a298dba4a9a360c03d0d8124be286892e93eb17644fa49878daa261a450c19523e919de33b88a08187030c1d04a278ba25132512c39b2c89288e10f80208b23071c2c84a218a8e1b2250ec4d126a90bc60c882f0943700dc9a24a198dae584250bc6d5254d1a1636a8684942b18c4a604a13833a44f24cac22900422652508c437087612d42134a0f802e1e1a506c6d71a2d25e64bc8d1094170bdc8f18470941303a40c648b7916e511a4a5d437104a468247dcb2b05722c22473c8f511ce23ec4a588fe940f2dfc5ea8b6f17a621045c849ff93fe2ce2502c6cd1407179c31e42098412) (ReplayFast.packedGroup 6 0x35d637386589ad7006411548379bf6394a3bbcefb08523c0a2f6c03d106d030616482d30eee067498a82f50c9e0c240608423244a17b42cf8d748bdb0b242ebc0192c7d108e00c8021010e020c0aec19d0bd903066f781c703f20574043922b0ed604dc9eb894323f6108c060415d9942284c21783a4826f067400c8021010e020c08c815d0bad030600c8021030e4b9c06080bd026e3982164c019004206740908123010e4d6c1e382c88eef0064010819d1ad6194409193150c9a1ddc2a98301045622f42a74d6ba7121ddc0ce9315253635ac4b08301003213526b5c0190042021c041833b033a0464a0c818c8eef0e8c97345d59f7e415a074c5d501d11cee01d9402839b17140da81cd0e761ddca2d4d5b9302570a62ec6b90d6a16446ad4a9b8d6a0a6446947438dae118c03c8dc689e7483caca8c5c87372a8c54d845f153d0aa68c7826509e61eaa087c10f12fa0aa21c9c53d0726156a050c0d70736572a042c0a120d6402c3a181e703d242fc75890e101ae16e41d190d921c65314042851f1f2208ac865803f040e35ac849834d0f4a1f1c84a8f1a9ad7402c050906b0e8643840f48eb1074616e40f390bf01ae4244a62965f1f7252823a1d00b1ad61d1c3d68743110a432a3a1cf1b21c6402c28f8d6b0e86207c39f9171078a0f2c86990dd012245b46f484a1076535ae8058f1b21b6438a05bc0691ad5028605b8eb101423c6a05bc0b721c2088494d83a3212348d42af40a1814243823aec75d291902de05b90e094630e7c43140b79e361c5c75880a1a01600d487180a1297602dc86890bf03da436c3a3870f14624362050d00b21c600d485190910eca1f1c04787190f5a1cfc05090db0b7201e46c590cb0b030e7476340b7816e4f9c29f82cb03bd02de2c0900b21c6147c0db821f258252ec86890d9070a02dc0479090816f007c00e80130192286c05b90caa147081c84ad48d2121030eb1980c2a12743441c090e10186432a76ecedd22620e1c8a5406580ca582a840c667251108261a6834b0411373e6e786f6a0bf537ca5d8d848cdb19b42b94fe1970e4c745c849b38d4200944d94f798db218f2764c07b0ea13b1e29485ea9d5f27348cf4ea992561a726f4c03b27da5242412cde9104a596a743d3a9081130662c4858b18310bae80a8639209d03a617580e89d0b46c49dd93768a1f143c4784e1b8d121bda285c45f264902de05b822901ae142c294839d0ab538361cb943e9c0700f470d931a939b2e344e64ddd97aa2e445708333866631e224cd57b093136466c88ae117aa2f0420d90929b233644251849f178e106c5e74d9195ba2b9c20d85a29ad714f41cb8e0c880b12ac20d840509de1ae4a78484f8d920a64427408b802e007c04540c780b2031a6b1c37308b135761c38d5c9abf0dcc82e4d5d87023b1a6adc29d03bd355e7bc8b789307260c744435586aa011a63bd141070a3b72460d4bb1181307e12e905e82fb1aac0be4b478816269e6ee889310c9266e1c8852c93070e1481749638c4a21824a6d3cd1d4d1a9e353863c8c5f0a8c3178c8e922314b44c149078a3e4b2c86d43f38326225a1bdc3f306f5240e1c38e8891ff4bc49d6837c91eb141ca6c93ac838752b44cd81c291db35ac57248e78a3e109a45fc699065522ce925898a8c83094c185460b81220eca146c28d21c6414412d8fce824f25340934595836e01a4016455796ca48dc5b74517808e0b2226bc21512c5111663b83d483875834a568ea7038609741c08ed487ff06cc26b43c983ce41da111c4452771006606b80188347111460f407b9d02086c76595448033068c08f83fb277e0fb4a4083ff00f6011c1e480190446241c47a88ff08ba484a1e4c20d023e042408392e7277e3f0445f83c727f103ae1e6809781d6025c24683c88a2744247cf81531e4502ee05d910880f7035c03d450fa8365264316920a80f701ec0914427a09a146c82741c383863a12147cc5510ca32120eec8650365070e754825d1d9106ce2ca8c4a833f269c5b3408190ca33b203dc07b01ae068c08f8019051d01ee1a8819f0346035c08f810925ce481c455821f03ba09bc12993bf010208a406495ff07da0ddc8a981c3209a3fd4817904f200e3f84744856703660cdc29b851b0b8a01ec39c41c383861d1c03d8edb1cf23abc8c08e68851f0d64459407b8e521c3c03d805100023eca0e1c1c32b1636420cfc351033d089676e8e7904ce3a220cfc1a301ae4b9c90388ab06520b5c0d18359023e041c90393bf01020f2c1e284351f82144c11184271706125a042c529010902ee82481e72101020604080d70245021674380c2810310bc05d8a130176182c156842f0a5617740d18081010a0ffc0cf85d704ea144c28780190c1e244448182d5289223b205dc0d706b2068c08f8109020e481c973842f017658742169621059e0d4410f83ed03ba0f141bb8517024a143c00c88e6817709d4305852b0c1e19141a8842f07fe08a42958cbb0aae183c289940b26860ab42ee83450346089416b893d0636042c05d811f030201b414786410df63f1c4498b511ac611846af8b471aad190641a88930c822d4241ac55f228d182e2fe81a30c16089416b810b106934c669a8d5d08c235b23e0cd5b1a6119063e086409ab7118c22f90949a6334c4701849f2a8134c6698845d1ab5)) (q (ReplayFast.packedGroup 6 0x1c24b144d838dd2075205bc0b71cbd23f6a599066816f02dc6ed4383807a14741a640b791fa360c71180b71c5a0e0c8d48e1c816f36b46c18e2311fa147c72593cd2c6e07a471b8df1016e396a725c8fd1b06388c1c38e4a9c3b134c268805107060d926c1cdad11fa134c2688e5b073a14a46c18e2d00a2387439f87b106ca0e147254e1d91fa436c0f48e1d1be1360e72d81838b72060a47ecd831b5a147c2698e5b0186388c77983c711fa38da779c0c31c4636b426884cd079a597c7168e4b28560e043f64ec78fa21fd41ed86a908f922560d3810d112939fe33395669cb30e040f3907c8743418c34b83a09133477c10a8762803b04d444c4013802600748324e538dee549c9da4e4d807e50e271dc1972ba1389616982c89c03484c6aecd5d222a0e1475e4df3a9aa55d212fc5832895082e12f820b03da375e12d8084841709741054dc3825a0b8262dca7318b6312ca2c8c629b630a544fa4d9babaa2da22becdf30af935fe6b18f2287930f248754d7ba09a079c8424d639e0a079c788400f801e3e4214dc00f0535351e0078f7c922b003c48a4137801e04da5d5c00f1b6113ce00784f280cb003c032484f801e213a1bdc00f06f503a600780e89443003c6a344d7801e135a507c00f205528260079008830b003c0c249f9801e28824f8c00f141d136600784d89377003c4f8498f801e35fa4bbc00f1cfd25d600789ba92db003c504456f801e15ba4a4c00f13f1039e00780e6926f003c4a44917801e25da461c00f12d922060078936906f003c4ba4825801e245a11cc00f0471174e00785d28973003c25c4007801e001a3eac00f0fa9172e00785ca8f0f003c3c34775801e42823b4c00f0ee91d8e00787688ec3003c3b046c9801e1b22363c3b70ea112569bf841b09291b0e1778b888d7b126c24e92a9175517ee251819526f6475c6c9458d84aa09847c6454b84c607b21d0c00f131e1a4c831417d82fa49921cac10b2335073609382531de63d2480d8ffd0eee3f5c813901d204a037429b8565012207321c9c76327dd0ce6312937e863b17f421d431b876e0f9218bc3cb086908260a9820883f316e476341b1803258ca0c4c51d282220fa0c1c529072505662508665025e064c3cf87990e621e5441c802302b24b4c23e922101be230a0bdc03b0a3e2092035c2eb208500d61d1806a801f4f9400793df008a003c01a852b085e05ec0c1815f284a0c740fc81c70d7a1b1c361831700320e54a0c854b078a09d44ca85fb0bdd00d601a831d1cb100d644083a103120c740d883391af600d472981c10e8a209c18e831b1c9a1a1c2c68e01273210d218dc00f063a10a418d8dc283630c7400781f90362370c1ca88471026389471d873f066e14dc41b939909f217147004881863a375a1d0c31d27ed0ce618e81f903d235ea18dcd631c750626007818902f6011408f418b867202440c5431987420f141f2400f863a370c007831d1bae533c72c83191102380218cc3190636366a589c56716250c7618b831d1f4716e46b54f91830204f42e94f7d8eea19727b6c21b1d9651fa7acc6dd2a3d3d3e1a884089e3752349ee8764940328045fe8f4f19c13ac64c384e69437064c6d5486f8a3a17b21cac05f072a465a14dc29b12e91dee41491d90ef6455a155d675055508462c582108d4f1a7c35341e38a0e090c0f148618dea1b044379402869701147584151a48a218206dc08f0a3a0cd42b38151029a00c48ca8b130696286c36787a501961f1ca46858b0b5a20cc0b980db009a595a764c2731ab1358e3a3803f04ce45822acc51f0ab123d60628ec8804b05fc47a4017802e009254dc6bf153528c606b8a308ee70e643b9462d8c5a358a4e6c345139927be35e89ee9de70ce48344e658336006481a4db5a4c63992511ca231b6914361e2850c96271474589447b8cca127423d418d827a4bec35e8ef3033a4d740c64ef382f20eea749c3a725a932e665c8b6686f3115c22a854506f139f6767936a9b9718042a9865a9b8f371c36b86d919cd371e69b86df19d50f261e49022920f099c89848db8d6617ba166d20f2b2a15ca104c039069a1ebc3958e0301ef003407b41ed84120b347d78f59279a3f346e381ed1cf923561948d6a84133f141668faf070e3a4a0f6c1e903da3db41048fa28ee70f74a4c42cd9f9a0e747ac83c51f7a0f2c7e48fcf1de60b3446d85588b6f4ff48be873a859b3f346e38e7d0a520b340f485eb1ed9156604890db11aa15946f484a1120d0fee0ce95ee859b16e47e64209859a088410442cd9f9e16e47be8ef3011e3d6428f832929763ed46e38e7d059a08ac29480c91f5e0e0c50d42099b9608547be820905b216dc7e782071b8e39f47ac8ef311b647c4a4687650b021eb44cc834b1f5d08261048fce859b14fc0ef85590ab60b341fd822a84133df47798dc71cfa378c3b285b90f5a3f142c08faf0a3a0e1c10445b7852a1064a4b801f0ee6194c2db92469d6301748cb4e939cfa371c7e64e61808a465a061c0d70185371e06b8dc701863eba6e3c5b927160e8c38280d701160d146e3890b1269371e7e78dc71de537ee1e387509b8f035c1cc8fcd0b723884a50965f079e3ef4a1a848b0f9e22ec3b3822b040e52347be49d1a9ee412203dc665093a2742031ce811d96018c03d466d89463a4a2cdc59b0cd9) (q (ReplayFast.packedGroup 6 0x14dc0eb46b39012203c3c4871f277a0b8a358cdfb08111ab6a7681aa8d4b16e4336c60505a6196a32bc6571256189c4ee464390fe446a2e6c5b50d911646381848b024515ee89783871db5157648190228a973bec774825b1e2d14ce82280f52251148618b843689eb52d432144ebac1a3f6c7fd4337866a0cdc88944d387e2485a268c74509ea1bf20e9c1d30e26379a267c5330cda2b0424f8ac687c30f8406344cd84c2152a260cebb07023b12125c565223508fe1ea8b0108be2bf20dcd107145d039600c8a0b0d2e174413982f704961a4c29581b902e20a84427823f049e039409081a502f2288c11544af99fa54ec68041b98a56174411f81b9054a1b947a7423f8ba209cc17b852b037208fc0b8824b03720f144be44a78a4e1da42ad44258b220782138d15f2be9036e103812504e1010602080da882b01049394413808245d2202c0412a2d0fc602093d287db010439a4173808205ca1d6c0410e0d0dd602086b086e7010442f43658082206a10cc04110310686020873c82e31a5c34986c882cf08644dd40b78cee3e92019c5270b9607ea000c72b0e220004019404182e20f1c0b88365008236fc05b8381070e37146dc965f1af102de05b83ed02ce134c26783ac816f01046df83651b92147405b87091b7102de05b80411b8a149c1f6817107ba5484b25853d084a3902020c16700820dcc0b3804103420ff41f493290d5a134c2688b3d19de512c6a2404182ce0ff41f483ed06ea4ca435684d3099e33c46a5944b06ca010490487ab1006133c26684a70d8237e21f6c3f702cd0dd672a817106ca133c2668e511c92104c25387ff10061f743d584150f4638fc1c083751c5505c6020817107da58a48b887a506ca22142578dae87db05c41b28041099e13347188dbb02a6129c40187ab110a374a0b8c4bd02cf133c2668405098234b42698d490d5a059c0b886a507da0fac1f844c1899e133420284d307ce3522202c4b10809119600c8a46880b0d941a284050799104e2098040880b0edc20244139b92054c728440586ca0d146f8843287e3359455d932717910ebe00c840886e7101435a83f086cb01041b28413016e10bc1e2842d098211941b983ae8983133c2668e311b76200471743afac521f2c3d98daf075e105471c44af9baa0ebc6e944a580322aca24ac019157511966e48e35075e3942209c3650082386470f85b9016e149c1bf855b0b7202dc29385eb1bca157c29e8e0909d61eec3a480b70ca2381c6e881e721b50fc6359849487231da42ae437389a650d48b8881d0f9e1d2438d86ad02ce05c4352851f21b6236499391a086cb0dcc1b283911b6e0fdc26984cf099a0f9c6a48e13083658b4707439186ca0fdc23241a1895e04f40d0815e86cb0dcc6db804107220fc470a815306c90fc625e84cf099a12c469643ef80322a7a1c8c4cf099a0e4426084b51a590e4626984cf072206840af813d075b0fa468d4391899e13349548d2c86e702dc26984cf09a2133429583ad0826126c1e283ef072234b468e8d2713b6173409e83f1054a057c1b98c3c8723126c9ad80b707222384232c3e720cd0fbe1d6935b09a6133c26881a102be04f4232839107de48bc9e18d4088cb02dc26784d11a4a10b4af591b4882702dc21783ad029601046e08039078a38c4b1483b5a2fa379a1d6c041078a0f2c1da83ac86cb134c266836507ee0f9c59f43ad87960f146e08dbb2c521f2c3d987ef100602dc29584cf09a2133421684a51b7a36fc33f83ad082611946d985bd0c6a4bf21dac0b7085a0d441b281531c7238c48b58414875b133ca1487df0f920f14b148dba86cb134c2668b2f07d22cd2020cd871b420eb46ca84d1099a01043f687a2808336941d68d9500820e1c1c08d7706ca365a1d6c0b7085a367420a87df0f920f146cc83b51b190d96b2f8d990af636a205bc3651b52148405b83ad1b3a10a46d19623078a36621d6c0b7099e0d946c391850fbe1f241b28da90a420f141d68d988a43148421d470989a61344266838108ce1fac3f787b10f56376a2bdc3ad0f8a0d3a290c365016e0f1c6d48d951b320eb48b887a5231e361a07ec1531026099c07e43658a4202dc1b2851b0e1215ec3db83c71b751ede01e851b233e1eac401962f1b8115ee05b83650a4200f428d919f0f5e1d2440987ab100658bc2bd83c71ba915ee01e851b233e1ebc3a488130e12374a290c365016e14842bd83c5079638c4b178803104250746fb457b86ca02dc2bd8e152c5e200c410941d1be915ee29083c71c15148605b83650a361ab4269816702e21a9426884cd0aca50d43e787cb22e21c6c3a487ef103a14847098dd111b2468c86d91650f6e15ea290c3cb0a411ede2f3932708c9148626994350f96200cb178dd509a650d43e7874910263702275c4d309a253821d7c09109a6133cb128dac86cb0d9470f83c51c6a02441b28e1f016e134c26783af0f961ecc40196311c7e37246d684291ca10d961b280b70a4200f472487091caa38d42758e2b2cbe0dd46c08e3f070e4a52275c0b709a213341c087ed09d50dd626984cf2cbe14f41ee8d8106ea0e1c20d8d1a86cb0dfc47e8391073a0e7c26984d11c4e35f402883650f6e1fbc72184d1099a119a47ec4d3099e13341fb83e711fa35226f8c41b20cd376e92d83649b5b133c26696268e13) (ReplayFast.packedGroup 6 0x215e0cd8199152d213e1ee83cc8e8706643a1481f8cf215ca1f0c3a30039035606a83e0801f05d400743718daa471208ac11506e10a6e0bf829a9037188c6a347d5939a1f52399c6dd0e651cf62fe873c805303944db40178052005a28bc1190a2d20661a28eae8f8313743e04803863e36d2400c1991d3d1ffe6bd910c8fdb1b84754462f821618ba3f0cd611a611dde63b914a8a9f372c2a7455d8aba410a151c24105450a8646982a10a25096612c82651e8913e627c910e8d1f00cc7aa81e71ed1194e0f6808504ae082a326c22127ad08ae11587511e9d14661948f2289f3271c82742ed8032008409f82ec89d716344ab44d589aa2f4ca6684d517a61b9427c84d517a6131427544f98a32135632684f917b62b943298b9509aa1cb417d83d489ab2e8c32684dd09f21352329c64d09ba13e47f382ef25f22e8a27cc4f906062e8a27cc4f90032298a27cc4dd09f21934941957f258a126c476879d0cde1a3c1db83e70ca61242347cbd710ba2ef227cc64d09ba243c11486e314c6089c5d186df098e276496284f90f3e23b4408866f25661b2405b93a307f2511a329c41b288d1936180830917b62e8c97c849b093a4aa45e645818992073a28cc3fd17a513e697c8bd289d713ac00c8bd71746298caea83e9177913ae5d18bd309ab3f9c97c4469815a062a212c1c71d950cf62ee82058c2218f20eac68f1e71070e19392ab0e65035e19392ab13ed028634986971186135c212402f838613ac12e8ed4803b16e406b806d0186022c619870503aa1b2c35b86e90dc21bac326865308120f3c00e8997005e10ec21b893529660cf424d83c7081657bc28c818f01420814154ca7118aa314462c8e9f18a5081697c832719122c046f98c7c81430c2c11582d90436081c05080330b02099c876909d21fa23e479340a1899a02843b287ad0ebe3abc3bb9025286a4072050c4cd20760994102402f82c6265c0e78825078e28941f2401d83aa1934061843701ae075432985b90dd2102432686eb0d6e1b2c382808b018624d4af7818f018624d448583dd079a126c9fa8519014200bc29e835b087a102c12983cf00da18d426a92e3040e007415493e9038a1f8439f87471e3e1f1c3f8864308d611a41c5930123e50aa61548eaf0eee3fac80e948d22ce50d2154d16f0f4a1ebc3e3872b0552003407d8ee1291a3d0a154d1710f8e08041d88fee803b13e480b8f571fee414493c9039146a0aa400e885689f34fa47d6911f2266479c85444d5932e035c26a41d5a74e16e438280d70116030c20484f903aa0b3c16a843b078e3ee20eac1d5126913e62dc80d7081230cc04580c30c021944a9293f5067a265c27c83e48b27188c2a68592806f00dc9f88e8300623bea2cec3cb2c391666a3c85990b3a006a01cc0391ead1fae8a989cd0faa030c3f58f5500723c123f5c03f00763bc23efca791c52117453a47dd832e0c843cf87212402201c5f147d5971a3bec01c8f488e0320449d5455b8da6591c101452f8cce4db228ac12d26d913e61e383b727f1034e069851487eb042ca4d4337834a1bf44cb89c2827f020c043813e84a339943578b26847701745184055a0223c8401d81af03523acc380909701ae008488183a30b72030c04583f50ab61c146198f7b27ea43a4837852f21e20cdc2928055220a08ec3d288848477159c04787c709f21bcc6f1823b05b2094485c47cb8dd213ca3ddc15300651b1e36384088b033be47f482070442405ca4687650f5a48242c0900c8f6f0f141d247b38f660e649df47b3821a115622a8459085622323d4c1a7277d1e8e08693188ed329c462a8be1047a314a39ec6e112b51cce36c86d31ae51c5e57b8ae91606065c24c46478b8a0374399404384ce133402145f1944225da289c6c905ce1f52253d4bb2b6110a64c384e886d301a449641d39dea40cc5318a97056a2a12087d6592339037e06f80c31e45037e01980df085a010c08782670852030c40987470a263812087c0c32029037e01980c306d2148421785130a560f14022839f085e035c80f80c321f2008406f851f1bd202ec0458005021e094c12d95532175037e01c900f2026037c0e94369806600e41e583c51e4a43ec880910b01be054c0e9404383523ae4061910e8067010c01983cb1f2500ce7d08ee71f3e16e43238033068a4fd47a385270ed100ce7cd8f472716242c7ca80d70746022c1a28043070250ac6c487a50f8e1ec42f886eb0e7a00cc2538f5f01120da22f8c22b040e52347b840438e2e010c7ca8f9f035239ccb2f83cc80871c5c7c9804307023e6a021c7171f2606a473980d71e8e3e846c4873d1f3e1c5c7c98f471b161e943d885f10a4e010a38bcee70be23d1c7ce8fa10e2e15641e28f968e2f3e7c2dc85290bd6030c74a45f18be2191e0d48e728be30e8c7cf43638f5a2212021c5b90abe17ac2ad8f5f0a7a3e541b183cf11c900ce7a38d890086035c01083450e6a14fc38b82071ee206243238f970be219340194769a7d21cf63238f7086d30da47cc4735842a564a323c1ed1e8e3e4c021820b045a22143d787a90e36207c517868710c23b9a2b7c171197500ce323856f006500de01e80370086398a388c6df0da22832384c45f2be91c1e0cc817c82c705d40b1433d8032008482e853d06791bf60d2810b288114de1cb855e83af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce2140c0af06e610543b8828110a92b960c88197163d101e2039200944b29fc53c849d14ed270e1268e771861218e00c8f4e8a7314e4a3c431990c600642eb8351063248d41e5961d08120f147c4486390c6048c0098a3090c70064090812300b6218a46cc9f50d390c661e58ae3262a236418c82d31ce10c6609081230cb625840868a250631236698a86051385010e02180328a47148c46c4ae380320604973839f008a1e1a560cef104b63c6255dc0c302452ace01e8e3c950b0a5c4e14a63aaf616a23bdc77b06e129863028eb6948f11bcacb85a3093e2b9a51acae11b4e2e7a4c1c983208528be1a88892941b03744e649f781da478c8d889431441276e28f81c4939b023c9a0948c8e9b1d34a4647f398de4dcc93b400188ce00043f947738ee6141493d44578856115a46bc8d7202d1dbe13082551f1d1bb637089cc802b022c3c380150291192e1dc83e4842305cc3b782108b6719bcb1e45298b1602bc94c45278b66545227fccb3056a33da27ec4fd0742239409144fda0c20e862dc83a0897f1bb491843918dae18f492584e6863b3de4a118daa843f065c0c98a48836f02c4089c589239e4b7a05cc0b906063e8a05cc30701720c0c29484ff09fa06dc089868105ae0a7410a89370875044e05c811304420b3c2af4113860e02e4181852905ae192c10a8937063902e683085b90abe1b844e683070abe044c37086950722087c05c439199420f8c3be40b981720c1c2af86b1022502e62af84bf248a02e2089c4ff0dc24b049138113003e0bdc127430d8dc6149c186869307210c361148021061a1d824ebd1e3102d27369228658938f11749d149bb88ba4c724dbc3a706b651ea34fc69f0d5216b24c3c27502e20c2a4bccbfd263a303a4bbca3b14be128c532437b80be0dea49ecc9d0c3e33f248bd3e32406245a42dc6eb10b5149629291a31c9a1d1c006871926351db62c29194880302c42c49298855f10045d082af06022b8a157c40117420abc5ec876d17a224f439682ef172524f62008ba105f62dc2200c76d17a20abc5ec840115c61fa4432849d08f22f2a3f4c4c90f1f0ab40e74401855e2f643b692ed17a10abe3b68bd106062e8415785fd0dc20c24571895b1796127c4bb42af860e2dc4181876d17a22e84157840109362192200cba10eda2f443c78309055e498c3cf84d5127a0d44a8d84330bba106c2008bc28f1f1db426a8bd1175e0c1c5b8967906062e823b6c6e512f2126c3b6932917411db600c8a6112f20fa45dd83f7175e2f6424d831f032e131457184a10eda069cb0e878f09aa55a45b887e927b22e024bcc979098a2b8a4bcd4cd174200645308191097a069cb0e86e507ee13541f48bd9175e2eec63c879b0f3e1e64422872110724804036897916e24f649df8b810fd22f0a4bcc2bd0bce1a9e353922092ef0c1c5b886e517a22194157c2ad057a0abc26a9665170124f64088ae31796243c3728bd0921f064c24f8d8e9207162436d937491fb18bc9eb43658cce4b949268611045a55bc1b248f9825a199c20a48ed88c65502470c8e1229e23962dc885c91c30e8c8a748d98a3e453a44cc35b114d194e35d86e301ca1a72131d1e30c65096614a89f51131082e105865304c60962468cfd9209d216e16e865c90b34f5c150862e85170b042d383250d56590a092c207024a0a2c0b8478f8032126cb0e86e5265248c426a86ed08c21db424d92310dda13140d3932900321e3c2508a3b15ae2b8c56e95ef07d20ab4a2c8ada8f1f069c00c8a65174a2f645e383e92bde573c5df476d8eda2e745e58a5d07d257545db476d912a2e6c52d8bc32baa0fa45da475398f2535496a4651898e22944df44b5977e3e1c56d4481881658820aec309098a11e4682848111b20ab40ce8d1102ba339c1828c53096a32741678d0f12f252d40f682f51992216424d93710ea6096c3284753999246e4042878d049e211432293c119f9194626282cf1a1e339c5cf8019152601e462982ad033a07dc3a987570f1221248dc8a05278208b43088cfd102e4efc80f843a896b131446c830518a6344423c8d050902216c156819d098a210492c936f1a1e33f43c8810d277e5884af38795081606c4916950682bb131468884791a0a120446c82ad033a006401082f5060a3324629815d1a1e4c5464e8b9f24b24dbc67e878f0c4a04349df96212cfa1db491c8087026e584c4688d0c82bb131417a8cc9060a314c0ce8013003200844208c9d02164894043815c89031324262848106123442240c48111b209d433f940b096a06740af813b26e23b240c092a904ea00640108a1301ce04dc80f852b127912d626288d9033a057c09d8cc90902343c13a8c531082327433f940b255204e49b58fb7085a4c7a240c4c511b209d462982ad033a4c5417a85fd0ca2193c64e8cc91a22199c25a815f255204a4682852f24b21e4467e879526b63414a0a89d708164afc24044b5898a0bd4664819d262a327425a842b1a0a588492c8cfc91b313140ce95ef19fa073c25a8d050242042c64e830518a60bd4664925905622e7a42dc2f51991216668882530cd2343c4bc94b52442216442d88450f2a18f49e095070c2233f4205920a91871ae4248401380320084009488d827a1e8a43fc18129a52186054821a90bf30fc53f8beb2be2323242ec3e10abd) (ReplayFast.packedGroup 6 0x98a17cc6e305f216d4364866b021648940458439203e05c421d430d8dbe142c98e88650936032433f84dd00320c322a6c6df0a164c74432849b019219fc26e801902861534186c6bf0c624914186839b07d6111a2a6c14309361b8c64786530d9219bc5c087c08a170c7c156834383d6050e2dc8e8e8193050c3f4810b0286006436f819b09ba0c9498e83d70f3e2044912806d01920e6c43683eb0a1503260a180190dbe1024432849d09360f5c26e80c925520fac68d41438686006436f840925da137418f81eb082a219498e845f02864d1c598434380321b7c204834302864be21a1c3d7055a006436f840925da137401087e90a9a189c1a1454d863e275415a8b0a86871b9c32e8d750aa215342d883430ec10f5e37380190dbe10240cd88650f4e126c1eb92a90a12290459883eb165e21b4036963b111a189c1679652911b2be45858e8527a225ec58a43d790ca13740a1819d26ba4f6c98a83d72a9110264628aa487af066c36f83250f2e1e24432849d0286329417a94d3199e04a429740c980320f3c20486df063e07ac1eb822101910f5e432849b00322a943d3849d1119032606483cf081226ac493831f03d621b403683d706b64dac18382d7024526ae06483cf0812065c18f88c5021a26ac0f5832510da21943d3879700da12748ec92251666275457793472c122c2a4d5c10d032e242c1ad89ab055a0c9443687a70f3e01b43ec922525de2bba4d5c62512f31b9c32e83e10245249e2dc892687af04340588197063e07ac192886d10ca1e7c036849b10221f6491292ef07ae2bbc1d3890f25c230322bec31f03d6065c1928bad0afa251e1108c0e8afb1e5c8ec879f0fb24bbcb04835b26d6329a223c197063e07ac192879f10222314372850b088e0c244a3450b9a4234742858d18888f23140cb831f03d60c943cb91d90f3e1f643cd8845061e02c44368e3b00da026c1108979288e15f44d58d3718222194977814f829e111a2bec79723b21e7c3ec88110b4a349c605890f26464a742be95a2935716944f084c713b21e5c8ec879f0fb21b8c22f8617181e163c991960903420e9c65386610ae64acc4b84979863e07ac98e89ab12f234dc4f48d26936f088450a48c5936e0fac1fe8d231a7223144f18b9510ca01b424d8a131125278e4f18bb2918b2ecc1f58d2307fa34e44db8509118a278e15682bb056a319c65686270c0a35d2462cd2b0162065c1878325172a219471d879f00da126c3ec92a92c762cec0a78173088e0414a3d8cad074e48d446280d2936f065c18f81eb1a7e0c943cf88110fb2278c1f583fd1a4634e49d188650a6a126c08692f7083606b435c89b70921280e25887a293c70c7c0f583fd1a7221941fe831f03d6224c4f1964900da0fac4368d2293c70ff469c831f03d634fc29a931c93bf279c190819715452506295860e90e3066457284c519cd1cae943930c8bff13f443844ab8d560c720c6c5ff166e06342558d3506060bbc17d8d3d19a61cb463145ff860206362ff84ab1a6a06346978d3d093a4be467445ff895634d4674818d061256fc97c44ab9282533467484c5166e064c0c68d2f094231e42ad879f0bba1e54aba840b0a4106360c689410e5617fc59b8191031a0fa468f80b1112a34a425589df19d20c3c36995d70f361e7c3cb88450e42069cb0e8d3b2402185c03689e319a604b41d68101023d278e36982f318c60af450149dfa99a06322ffc4c5031b1cac0648409096217fc69e8d3513be278c0c692c7166e59fc66945ff8bfe0c0c67445ff9a6a55fc97c849b15422e8c69e83b72876106c2ff87e097472a843958d3503321b7c193879f10224dec0c68b3695431cac06484088e570064550451d81ea4052020c08f0a3a010470140f78f5e1cac07b85ec9743065c53141b983720d3a4eacbad172e275497c4b9583324cdc90044ff89fe0ae41608c96935707ac4d5441599d6105469b4b938dc6256a54ec48b0e0529865cf967b173926be2958028935b295497c8a5e81af0f54a5b817d0d12035c62946eda7464dcca3d45ff80322a8469a81990bfe318c3768b3705ea0c240ce8cd31a7a4be424e93151a5e32a428493d11a511bb669a814b25f2126c25195bf1a7a19bc4df45ff85a626b459b8d3525f2126c2518d3d0bfe1bb24d6c19d063229824a0c6e51a792236520888d15390fee1fd89408ee3161c8de43fb99560ab403683fb072a00640f5877119d62a2c6748ce115ca5a223b8c01903d61dc4aa18197064e1e7c3909201135d0fee655810b055a48ec65589ad268e0ab44d683fb172632ac15694f903d646242058b9519d22c7c672939d19812e565c992f9060e224a5c9cf1d17592e3600c8ecb08110cce1998b88928f2ce45988b3508be251a0f5ccab055a07ac5c0c63126d208a61f58ece83d708a40f587711702371c4a0806d171a0b045d694471bfa0fac5d34b8d976232ac08582ad170207ac69b8121033a10541838d3e970332ac08582ad247507ae655810b055a48ec6738dc719d632ac5cb83eb055a3b3c67081eb26d654ea0f5c229151606642748dfd101207ac8ec8b71a53a08845fe4b3d9e82537a4d6c3eb055a32ac4d68d6b00320fa43588751078a1b1c4a0808b27f126b676788911d020fac2af83e91d36511c4d6433397660ccc56c477194ae0b045514415a5da)) (q (ReplayFast.packedGroup 6 0x1732088c19d02be04a4954847706120c1417a8227055a044450982cf044201b44f88737036216d41f5890b098a066c1f783ff18a50fbe3ee83ef144a1f7a0cdc4c51216067437385d307d627e429085dd10f61b440cd852f24c626ec3cf8c210862194a297cbd50cbe32fc6a886a31855066e36983230f3e1e5c3908789033626ec6e68a7b0a5e27620cdc9412892066c6a09201136d250665b84a51a862f043518c1c8da313140ae89d30da211745ff8b9b19f6331424e94fd19311b463688e5d153e12746fe8cf090f721ec1f7c3d71a720fbc60b802a8e6f06740af81110b6a0fac1e6848f110210ea088c1110d6a0c1411385cf05ae4aa417a8221142a022c9fc834b0e6d0446182822705ae0bd41108a150b9e022c184819d08ee4aa49fc834b0e6e1afc14c862b1282044239bc81713ae3b2421a4283942e0d6c7554211862a0a0c142821084e309c439b42518d5e3994556825085430cbc10a82a0958b076c6b54349869257d2561cf231f063ce2285c6eb0a151a8631286a081a73194069447388e62dba186c30106192afe24d92a9153d2ae603682af064e1e744178ab9157b16240d54ab9a7122b6a048c091093a0ed41d94407855e101c51d8ae115b62b5c4a28c48880f2ae45d28939177e101c95c4ab9957229545cc8b9f0162128c2a04ab9a5724bb43cf8bb91cae2782005c00b17b9192e0fd82a50c9528d651a8bd4956f3d7484c4ab5857e574c3558a049563106c0d681b1086d2abe10a8d6a955b065c2324aab81922332554c3010b9d102689590a520423f947d440218042411a00cc0190811277e00c89de944b006451249ad803226b2463c019118d087e00c821e802b006400a49b3804226ca42dc02110b525de00c89768ca3008432848578032215a42fc01910bd1f7e00c87de855300641544911804224422ccc0210b312a9e00c8e86845700641154251803209423b4c0190ed104fe010813e8d63006435846c780321b1a267c019099d2a9600c8c5a816f008405b4aa3803245fa1cdc0190735022e00c808a954300846af40c78032031a28bc0210a2d2a7e00c907e953300647e8472780321c9a3a7c0210e9d2a5e00c903c8a9f00842a749f1803227c226cc02109b12a560108fc0952700847d24a9180323d920e9c01903a52a3e00c8f66951b00647c04a8b80423cca33ac0210ce925c60108970929300844a44421804210824bec02112f925a600c89688473008411c468180421a02106c0210419229601088a48d5f006435748a9803222a200dc0210035051601081448677008419d42dd80420b723c3c0190f0d2a2600c95ca950f008482e46a180421a82152c02105492a0e00c9472950300849ab48a38032228a44fc019113d223e00c888e911700644454a6f803229ba53fc01914fd29c600c8a7094e700645394a6d803229b253ac01914e929e600c8a78805b00840164a5b8032296a527c019149d294600c8a509477006451d4a558032295253dc019151129de00c8a8694a7006452941fb804207ea533c01914cd29a600c8a6894b3006452c4a6b80322aba532c019154d297e00c8aac94bb00645554a5780322aa2526c0191519292e00c8ac4949300645454a4780322a92521c01914ad290600c8ab6947f006455a4a3d80322b0a4f4c0191529278e00c8a7a93c3006452f49d980322a0a4dbc019156126ae00c8aa292f300645354947803228f249cc01914c9249e00c8acc923f006454048d7803228fa462c0191491223600c8a4a8fd3006456447c180322b2a3d3c019151d1dbe00c8a928ec3006454b46e38032290a335c0191499197e00c8ac68ca7006455c45ff80322a622f5c019157916c600c8a768b47006452e457d80322afa2adc0191521008600c802081ff03fca27455186b2011a2a6ca47179e168c5e4450b89fa197205cc5eb09fa02e2223c5ff1b050d0e49c876f11ad0c3617d8ad085fb09bc6d842f99f863eac1c08fb2858b34e4673855b1a59098e19a92810705050e15d82bd09a903261fe80c9055a089c1a140c98192050c1138263061233b2131c143044e03242c082c718960b3c6758019151621c467385e7293e338c2c082c705ea26da0a1c2270192339c58f81430e3e203c1318dc705f1098e064937b05fa33b20a1c30d02860fac18680c90032339c670825104c6371c73e80c9163e0be440491d9101a21146758b972a76338c30b82c516e10c360648b1f0032339c1f58ce104a20b3c6e38ceb04422ff417c88090fa24bbc1ad80a726d6338a17ccceb1fda4f3ca9d934719c9098e00c8a8b24020fac67040c987fa0be416382cf061a0ab40648b351a6e318450d879b0f3220e42238d390bce243469693471a4e185c131444785f20b3c064831f1b8e006454f83eb1a3a15f40648019153e0be4167831f1b8e0fac33f85b9088d0c361f580190192131454f831f05f20b3c6e3810b055a3474436806d24490be618f850b0c6a07ac17c80c900324b9418681c7032e36ac3cb91d907fa0fac68e929d128d142e17c80c912f2142a17cc0c90032189c18682f90a170ff469b430d87fa2a7a17cc3eb063e189c0f586d901920ff468e81a910d9098e4228a051a71032606485810a99032606482630b72247a131c50b263a219424d80c90032008418682f9058e2764371865f0d9219bc3e0918907d6) (ReplayFast.packedGroup 6 0x314a147c1d129de1aac45942338dca31620eec3fd046631645388c53152e08c457b83f918964dec407871f07d631340ee920084671b941198c5314e2055c1ea83eb189a02c43a18b6484670fe4625423182f6312c264822f839e11dc09b8a1283bb01e45b2417b81ae160208ec17b18a2312c6298a7102ae0f542318c552bda4c94407882f0b52146c54b817d055a285c34f871f1016475440487f50cfe04741848af722ca247208ecc5314e20334a32806d15ee4d7408e417b896648cc0bd847915ed05ee39e83d5152e314c2598c5502f6077462683e7076e312c3a884630ed1077636d8a71016216249328c4b10a60e9c089417b98aa06cc0bd8c4b03ba088e1f38c4c83bb0d6c5388c530db62a5c0588589276a52143e8849b093e2024628870906a2214c62783bd06de072654594b282f729c462a835b18a61b6c54b83d5039231340588589290a128c24f817a839306cc1f38c4a836706cc6298a7102ae0f541ad88a716c906ce1ad8c5314e22a5c5b28079143206cc1ea41b598a629c436d8a972bca2d920d9cc5314e231541bf835b0db62a5c5b28079295606ccb10840b08360aa20bdcc590e7a31420b4c30702af1b9411182cf06fe0c242fe816902ae2c9c56b8b0900f205ec594917308022bb459080c50b42086c650851f0d6210ea0bdc3090bfa16e41f5896316421f9c59141578e7a05a4184825104460b3c15685fd0392055c5bc8b65173a127c0bd8b9b12c658842dc840b055e2d2c354940c82f7127c22e84e3101a1dfc17b9533170d055e0e4816906fe0c241288223059e17f403c815718a2326c0bd849b0d2a06d44b18cfb0fce117467884e3101a1f943bf929f067e0d6c60083eb0d6106d62dc87631d2e341a0bdcc51055a17f437092450d3a4d4c32a86610ce225246638d070a2a14a4200878d180233c43aa817a82af01e40e486e102d20dfc184825104460b3c15685fd093e131c922869d26a6236432a86610ce2252414781b518aa055ca06848103b906d60da812f093e1cbc04e822f1922259464f8233058603cc33985410d6602b44e6422f836a027424f822f0462332c16194670db61504234856a851f035475641c982d20c2411182cf055a34145cf8c9d00f2314c12882f719924dbc3c687910eaa1c840fa9201038e07246798ecb180505a61848223059e0ab42fe86e10cfe1cf423684c70d3a4d4c330867104a20c843cb87890f3e20443cd875502d20a3c29795d50932157c2b6851516fe32c41248bf08adb2e445fc824919b5157e98e845d121e157c2b68515196a32bc2ab890a8adb2e3c1248cd88abf2fbc28a8bf68a5f0c843cf872110221e6c3aa82af00f207d440380d1038e02a410d8c27121e308a147c52f051e41cc642452f86421e7c408879b0eaa575424c852f121e2dbc635824917cd14be5b68c6917ca092603c817b884a07d20b4c25106421e5c3c4852f263a11742af817b02d22c0c57e82492baa242c2ab8afa82f70c843cb87890f3e1c843cd875516222b4c5868ba100f229f4066817b03ed157e58e8b192baa12644858b1715d6155e6508eca82d30c843cb878926de08bc5a781690aab1aac280452f96022c3c5a6936f163511b62dc81a2876317f43f6415784a21984337846d093e04bc2ab9237127e29c449d8c4100f2138c74686b31012202c407809b013a1e243fa91d50e3e370c23f815701a2480406e856d076202b499f446d8b6211b4628451f875e0f143a8451782360c62268c0c30e0512ae0cb887081ab0e8c4724095812a035214dc177053510c611394c487ff238476f42a9952e0aa2124c717128d08d613785f08277147c8d184d12599041e1828107074604ec91e82d68277041c0ce855506320e8c9128a13078e145a083c1110742067408340d7833a0dfc08880d70b56041e2af83190e0a21749129649020e284206bc37f0222035c6b5808b098a0674184813b059e0c6411a91a5171908d61bf80630d8e1ac49fc40d786fe08d41828111055a13140ce964901ae0c642eb80631c01035e1bf86fb01ad08d61bf8111098a08d418485d70492517c43f82e108f20b8e17a82cf131e22f49c442e186fe0b82124c2f5059e0c140ce8a0f0492022c97342e18b420eba11ac30906fe04ea06bc3d5296e035caa8868906462a5a09dc30507de044415684c50276057439983230f361e74422882f046a0b8453c8a3d156a197a170c15d098a01e40cb88cb038e2e346b542358e660c8c3ce882f1ada292c4a98a2900f2065c6148d4f084a232a09dc30505ae0fbc08882ad128a0ffc42b813b1ae6345c49389530a0201e49d98c2f02bf160c465813d8152071c10d413b90ae067409d8d130ec2579403c8877180e33dc76580c5038e22ac0fa813d0eb21c04684413b90ae0f540ce926310ca1e7c3cb849b093a1c843c485cf02be4aa40368129027635a42be8a1f100e4d4466e85011f4e373c17082e30b0e15dc11a91bc87ff0c1408882ad294a0ffc68a87070bfd0ffe23194a5128a13141ff93a303322034ab080d687ff13145388abf26790fbe1828111055a0fbc18484c509aa0abc21883ff2b4e1af45d9443189aa13140ae847313c22dbc314819709550ffe231817d03322a3a1f7c4c502220ebc184819d06320bd42648479087616641e683b9131d038611780e082231324088419b8b76))) (q (q (ReplayFast.packedGroup 6 0x17f42ee802b07d60ff40e396171c0203242ca822103be0a6cb0a87410f0a339a05dc5b90dce195407a80950cb62e0c01580e90b6a24441bc83c70ae5025607a85b90dce022c04a86552c6a188449a40958b7216d404a83c701ea03a437385a50176483c265877d10361dac6bd846d1ac502ee2da86e70bfa02542dc83eb0c920b4c167811908ae506c300830b0c9a1d3a04ac02b01ea03a42dc85b507d61b9c1e6819f0176483c2478221012902ee3be88810ed602ea0cfc0f5079a16e41eb890b01161b9c253402b81ea16e4373849b079a067c04583d7121600ac253c50d122100ae0cf80f50b7203a437385b50b4a00ac907877d10361dac3ff8d7f08db0f247b18563003500ae24d85b902a200aa1ebce170b6a16e41f58a9d0916506c3dc888125ee233a0cfc5b9093605441f5819f0f72048c015c5b51102198432482ad0bba03a41f586e707fa09d418591b3044200aa0cfc5b901ea3804064849b079a0ff444983bd033e1814742897b0615067e2dc80f50dce244207ac5b90dce0f140cf80f486f317c4ad8419f86f2067c15685b90b6a0f2c1fe83eb078a03a42ee85fd110209d41858661044216bc01584a70a7a0ec615683fd04a20b142ca83d713f62c7a015c2511ab6133c2b683210f3e1c8401588072402306a015c6d30e8200ac4368dcd094602bc57843798b7216d4518819f0236016437382d302320f1407a85fd0c923fe20cfc5b90b6a0f14373837881d316e42da86e701d20f140cf83798cb6483c2e5852b103626520cfc46d01d21a940cf842d0b6a22042dc83cb07d60ff408882cf1f6e0c2c4fa88c70cf615347e3419f8b7203a41e286e701eb03d432a41518bfa054207ac3571dfd03a62dc866d06f216e41f583fd0442088c48580e91d1e067c47189d5076203a42dc808b06f203d437385b50b4a234c64581d512ae0954b2e8567211d03a62dc822107d60ec470b80c706f2242c11185b50dce0ff4167811b08da4f5c0cf80e906161804324874e8763048c1bc85b91c02194a1bbc377133a007c4f7437987d6585c07a85b90dce16d41fe8dff06f2506c2c888c706ee194c00f88d30b4a3ddc2ae965d0ace28da1bcc5b907fa58844b391b1022258d42fe843d2c423644841810d0c4a115c7e340f58b7216d41f586e70d4a15ec11180f5023211b41d884d10916017ca0d87b90d920de4174842b044202541e644d1876215ec04586e70d4a16d407a82cf11a6194c2dc83eb07fa242c82682f92a56231a1d8c6a50af6088c07a846d01161b9c2da82cf11a6046408d8e1707d60ff402281b115c61a847fc88c70c920a3207ac57b04461a942dc85b5153a03d41e283cb069613441d885930c420c2c40f854481eb16e482680f5225d15ee09186530af60ab423683fd0b6a3dd43528c750ca60fac3738111059e09445488671173e2e6456b8b7900f61f9c3968b9d17363f8431291b28ce30ff4156846d059e3dd41f5931d0da60c8c5dc8b7f0f361e7c3f287d9256a08845e08b5f13da242a329c2ad08da0ff45cb83d7175915ee23686a50b7215ec1e283cb229a194c21683fd0222481c249854c8ca716e41f586e707fa328cb1a88c71ce2517a00ccd3f19da1b6400c46339d7a4b647664629870e01e44a5911c8be3088462e45e9825a26122f0cbc509aa4dac23194fa8bb306042f7453d8a7a44fa2e9c9e706461b4c5ab4095812a24522e6c54725c516ae52a886513c1166605680d08913491417b848881d3094c074945e8b2b33b469c86df00311606319899c8adb224c03c84ce8a6727ac0ee45039d02005c2ca424b8b4a14cc28193e904963c7a281c5032041157e0ae8b268397072c784454586ae07ea29eced7070a451a297c2cf236114a6103821d1bb207fa28ac48501ef0f8c1a29579097e00cc8848f2302a603dc40c44cb890a0f8c2d284bf21f24b6488644bf807a273a242c0d502450f8e09180d506c743ac06fc0df02450616a4683630ec9059e8cc81170c62059c17385d9090a061482f4167a332045c31886c902ce0f8c1728d8489671b3425986ab0d52210c31e44b38d9a16b4416882b108a20e43534481809a013c9ca4469903e24421e8c5e904c50ea67658d6a86bf245c29e85450cb90cfeb0e84bf1069098e2f091a68463132c5094223822216020d9c0cf2769047611181b3097a04720d9c37f06a2088c25e8c5304622bdc0ee8c5514e206cc2588c51098e3164332940d0816126c2c4819101621b6ca42835b0fe60ea4097893b11e2313c1af840d087e0f447238d9f1c2215dc131422384460474429823115ee088c6298469093e31440d9811d067e31640da83d506a2077462a8a71074e0ef4481845f189e495c0e44469844604740ee8c5518a606cc1548a70867f088c08e8c5304622bdc0d98a7103ba315425182a990ce1fca08ecc5314e208c457b81dd18aa06cc08e8c590467128ca33422384660fdc0d981dd18aa29c41188af703221b3c625887716c906d645289be8367313411183e703ba31545388c4b02d231641188af707d2314c0d981b526f62f8440487510fea1b1c1d392d518a1088e626822314e208c457b819118960aa41ea81dd18aa0fa462992650d5208c457b80c50b42077462a8c4b0daa0fa462981b30d8e0f9462883a70ad50aa61ea81dd18aa29c45f0858b04622bdc0c8926507d2) (ReplayFast.packedGroup 6 0x2efc05893b5029e4cc22dac595174a0b241fb92f90931165e10d83fc89330abc1288b9f15c22f542fe81b50d32238c32c855305ba1264a258b5f0b12166c1dc8bb88b2b0b241fb82af0d9e19fc2cb8ad70b2a0f3c2b6cad715c209442b684068b2f0abc2cb92ed14aa08cc2d2c3e71731165e16483f7055e2e7c47485958b2a0f9c56d4595a5da0f9c5dc4593855e576c5b98a3a8b232d949768ad085c3102c478400380060b821d4c0030751145e00185168b1f000c55744078006101a2bdc003158915b60018ab88a3f000c28f40b9800602e20c6c003031914e600185388633000c18c421f8006087a2b2c00311a90abe00182ae8ac7000c42f41c38006070a2a2c003154d08ae001822a8a6f000c3994429800610a2299c0030d61147600186c68a2b000c29b45118006218a286c0031549141e001954289ff000c75840c180060302268c0031545133e00190908997000c45f44458006111225ac0030fc10cae001832a894f000c401448f80063782236c0030e09116600186f88873000c4a2441f80065542201c00311110ff60018d6a875f000c1d743f980061bc21f5c00316050f5e0018c3a8767000c62343b1800630121bcc00318d90dde0018d4a86cb000c67a434180063532155c0031a890a8e0018a3e8537000c51e424b800627a2120c00313c508a600188c4844f000c59442238006327a110c0031a2507ae0018c8483c3000c68641dd8006332a0dfc0031a0d067e0018c2c8337000c3f4414980061f02088c0031919043e0018b4081ef000c6b640f580062702074c0031389032600189548177000c4ac40b5800633fa04bc00316a902560018d1480a7000c6b7403b8006354a01cc0031ae500ae00185ea804b000c63f40198006175a002cd891f55000e1fc85b90032089c1fe8025060a0944183805307960fac0028003005601b401c81eb20a6074c01d871109ce4e8c45b846302c61e8c5a84053800a009401583fd07d6089c183830504a20064036803903d6414c388803b09d2139c45b8463093610cc20d8b508077074c40788150e3e1e8490084ff096900e600180f700060f1c2654005800a025c11182270076042c00180951122014c012802b03d60fac1e580b5054600e41e489571cb256f205ac03b016a08842e640b580a600ec2dd802512de088402e84b115fd00ee01d802b00a6089c0f583cb1c01025608b863108b2000c59e4053804a0064121800301160884317824100a60d2c21c83c506ae25f2029c0190442014c01280030c5e042c0df8243011609cc9b0852d0b760f341de840312e1014e001810b13ca4daa01dc003045100e61fe802b0006537ca2380c909aa1694113822104a252d44d180392afe2d8c56b88eb11de59fa01ccbb917222b845af83110b1e0d9200cc0030245001600184cb078e1452001c02504ea044400c825305e6025408d80c3008a005400184b1078a001481b803b007e3bb2001c3a7012a046c088802505e60064022801508de030c137827504a60f2c00180051e7a00ec01c40038b4a239c8d0881d22e2182c1d9800300a5025601282750032094c8a983cb078a16e400240538b4a46842b288211e3e209c77b8f070a223c0a002c053228a453479e80051f95014e2d288e700a63fd44e8810f1e09014e2d28f6f1e3e15948554019844e044401282f3003216ec2dc822100a602ec04b80b513f2009412980951c2e0fac07480c7818e245200cc02500561f5405d8097003202d4156825307fa135421d8437078e102c1258463146903a60ba818112ea052204bc307004900661fe82ad1e5200ac6e383eb04a2014c00c8893082a088404b88651402139a04bcca71a3a34b404b8c0e817702d4258843a816b09d401240978cca186405a4053858e00962dc822100a6089c012802b119a0a7414a82ad07d616ec2da8aab01d2025c971856f28bd025ea5d945f0b9605c4307852b1c01014e012802b0246022c02e834b0442078402988fd09f6141c0148934804b009409185b90056025c26a822307fa089c128806d004a088407a806703d63c3ca6f85970bc21b5c1f580bb2cf229546fe8b9881eb025c012851d07c5025e01280970b72246a04bc02501ea121404b40f5844e009401583fd0a6627ac77582bf00ce343ca6f845d095d025e3ff85a507c612fc55b40258b72044401588cd0192025c0128e01044200ac46683eb11820a642da85bb0336144cb318376812f0f1411080970056233414c82270b6a16ec504898713ae148204bc22700562334156881707d625f4295945f01d1009601588cd055a385c111808b0232089c1f580c90442031c074891501ea009440b86b90556517c3158097078a14ac4ca40978faa00ac4668e170446022c1f582270442031c07a891501920ab407485a526d6255c0ea82f91172096c04b83cd0d360c2c16c81dd033e437a0eec2f91ffe255a0cfc6f525b2423204bc3eb078e025c21940f5844e046c11a8a21122a17441858b93029103a601583fd07aa077436c94a516de29e403c8dcc81772d645b58b6906822dba015c227044600aa04ac0372b4a169420f402b81d216e42d280f500560254abc8037033e56c443a85692b4a0f1c05d86290c6502ee05d8095024619242fe85dd005616d43738275061646cc1d8419f8b6a02ec2dc80f5012a048c4408661055a)) (q (ReplayFast.packedGroup 6 0x2da0afc06b0db6066440887210fb213a42739201276a31bc24d8385074e214caa44157928e0fac6378afa80d701ac08e8a79032e07ac36e83270f3a20bc2d6806b14f207ac08e858918d60f9c5d0815f00d604745b789eb14f207ac15a8c391bfe071c13e86a90b1231ac3c4827f160248d4116828518c201e40ab8c8918f21e6c3cf87550e4207cc06691a30e7e45c4a1a8753269e31f2142cb011b86311213fc15f00d6047415a8c39055a0e5213eca7903d604740cb8797255501ae0af81eb14f209f41808b0106063224367827f05de311410e8667025a2f9c03582a7187109fe0f58a7916de09f40af83d5043a2f9c2c580af06e220cc414872123b23caa13eca7903220c0458041738cce04b4188827d050a09fc0b9951c84fb199c188837306ea1e4c13e93b082bf2dbc0af82cb0891057e53c81eb023a065c0af889707250b2e0f58a79043a0b54165846b17cd057e0f58b6f14f20fb4241811d07fa1b740cb93b302be1402241c32908910fb663083ed14f111ae61c95f107a911261f1848527d240521f6c07916dd0e4e1f38c6a86730a7c091417f88360ce40bf849286eb064447c428189924522108cecb0ac9082e7fa93cd214d061e0c38a848283050468b82210422343c23c8b2b26f61b6c105930b180d082e0a08d1704420844687847916564dec405883910121e2425186db040e12c41058ccd0e5a47b484086670bf6370ca46857707261a2a105c1411a2e084468784791656128c3b08221258e16bc67b83a70fe505061088d0f10ae1d8411084b702822cac2b084bb19ee0e9c63787db0e4648040368a1282830504337820b1a024bdc33b86b525662a4a105c2111a1e1d841108c07019e02bc25b820b19ee56bc95683a707d9082e3b08c07015e08842c582111a1e1b6c42b83e704150506140814b028216cc25b866f06ea340420d92f70cee124426c860709110dd61088d0f0ec2088421e8375089233aca0488f519ed112625b885287db214c6754375896e0844687876104420edc2468cf7281233ac1a88432850308841088d0f0db6215c3b085c922f24b3c1d38cf7016216244818c6f0fa21f5c41482f7083633346808311025a0fb4224869f06e909de2628b2a825316240588a1d0c3e04a410c84970fb2321a108c22107d233dc2c48761098a2cac0c886e51a2e1b3c05883f7041733ac99384d480d7162c057831504220a02005c58b124900161cf80050732094c005820a800b0e641cf800500d6196c1ea8277125e55dc5ee936b29e90fd67aa8265209d001614f800506fe0e7c26683f50c72362489843f5899a28e2002c29f099a0dfc002839f147100161cf83f5053e13341bf800487eb0a7c1bf839f007e133432d83d504ee148c0e28d890e7e1d1c8b887290fe2464c235843d225e448ca22846f090644743058f2e853f0fd41bf85d707463c94019806d07c6362c3d787490f4a1f1c9e688131b12426c3ff83ff04a60d0c047829f05b20bbc07081fc853f03946f7829f23361bf418543f586fe0f8c2eb8d8b0f5e1d2401988131b120e8c8878c812132159c07285d10bae0dfc1f18d8904a6362c3d287c7066e0fd41fe919b0a51175e1d190148b9b0d8c2fb926f0065172e617892701e635c22ddd07104c23da22dcc9071f55165699483e9149914d61f485448933065c5f4832087830854109922b0c463fe208bc05f1a7202046768117093258141e08cac8933020467681171a7e0b045d94117810233b45238117031912062408598822f5164691805f07d234e2070c20707f9020602f94cd1a71017e523808100da063402f80f31826045c24c405f8102017c26e849b01c214d444985530186058c90794d08a6b038424d81ce81c302040368117195a017c0c686db148e0ab416a82d30a6a33b463382f524c64ecc0708cd68a6b017c1698c670936137444985090a6a34aa040c0810936045c656805f09ba284c44985092c7634ac63385350245154e16d83cc8a6b017c523818d055a0b54676926328b21e6c691877f258e54cc66b408180be048c15682d501010f0615a8bb2822f017c167811702450b6e1db83ae822f017c153811719da042c167919b1676154c69992351bfe0d2c5d9808b0576319c1218273156224d2153c2cf0c4e142c45d41178216017c167919b1676291c0c68ced10ca048c03687bb1b9d017e0c68a47033234fc16d82a70a6a045c8c4936b083634cc2a98b3b244a01b402f96891cc20f0469142db9a7e32b416d82b917650b6e6568d3f148e06340cc8bb32be20a3c6098535021a0b6c036886b2d123b2c69142db821a291c0c692251676154c699937f035a1afc1ad8ca11d860b6c69142a7948e063469f9325102a1e8436d8bb326160a9c2ca8c128aa7291c0c6849f0b72304c2a98499893232b22dcc49f0b6b162ca2a4553825e127c0c686db148e06642da85530af116d60c686db279e203c2cdc82f0d3d154e0c6940d081646242a94595843a33b22a9c3a709ba018c3a883ae893308745d9892119d90f06264884e84731614966414f855e0b242ca83f704a2126436d814f0bfa06d434a869911c6258424d881b0aa608e44d6928328ce51545cc86a90b162d742cd82f7074e0f045308b86829f0abc164859507ee126436d8251174a24e4573830f0b6a15342848bc7258a1e7c39087d907ce) (q (ReplayFast.packedGroup 6 0x8f40cc867f0852203c417880b1072475440488ef24ca57b42d486ab0bce1a1c005830505e62b5c13f8b8680eb0f2c1d2407189aa23ac52a82af06da2e6c1b886db03320dcc5cb836f02d2271ca04806d00e201d45d2880910162e643fa91d506ea2b5c251963b00161cb40958b87269e2e7496a946503164e421bac0d702450dce1b8836d1736135452a82af029e0ab416782d316f2002c1b98ad7033a0bd40608319170e54cc3c18811245a49da1b9c5a509aa0dc41578a55046619445d24371973e0fdc26a8b9f034e14d21b6c4d5121658841b68b9f034e5814b0e95ef05a6002c8d887a907d25284215945e86db1354485835b2c42043421e8a55055e137436d819906e20db45cc80b10b12171ca42806d093648940da8d9086e30abc52a84d52c42102c0868625172e0dbc0b4806d174a48949bf8ad728262e721b7cb9714aa13540b48ba5055e0dbcb10840b1002106c5ce436f972e295426a8169174a0abc36d84dd173611744e39409069220344048b9902d602bc3f287f516ba0dbc1ad8e811bfe355a1b7c7510a3a0e9c4948b9c863f09d4137904f1eaa1a0c8034007800e0df2188c32906710b8e264885285733b640a98e6a856b13341fa42698f8a505a127c84f075d090624584eb191508fe76583ae83d713ec282853f0a86151c42d856e835b0b3400d41758ae614b40fd415f82be095c130900482bf3e2c12a8f5282af554c457413b8e5a04e617d800a823b0c1c00540d38992214c1d39364804b179c259400b80160094a66811c804b00941fb800a810317ccaba40278cce13da012c08101a6009c6cd802481a70abc013c025032e002c01389eb056a034c36e83e901a6002cb028025186a21dc61b40d3801658141eb408187d2002a013c00b2d1e00940cb831f00161b941ea85371b561e6c3cf87550e42009c03c894f03ea071c1fe83e906f2169c9d9806b8b062182013c31f00160fa42864025804a5a3c0054025804e01ac01283d50482002c3728a7f14ce0c542c5808105de29bc82f866708ea29d2040c329004901ae52783d5048229b4013877b14cd009e10e8025804a04744a383d50102002c12086e514fe535c3cd8159108a16c444a8a7512be0fdc5394025898a002e035800b004a251c013847906020c2451281390239009e0058025128e009c048c30107f90096005802500d6024408e821d14ce162c1818a7f09462d2a048c06b00160244069813981022192069c00b00d602441ea92ed14fe126c24f85b12afe1c9c231841b021a06b433b8a7325d60dbc5454091801601ac9768a7f0e7a23242d8408193d6293a013c309033a0c6426494d3079a11dc21d92a9039e04e41ef82e2801702441fe8301004e002c0358199004a1b6c1818b0716ea4c2caf29277279e020424d8c8301a60f5437582d50a9e0ef442940d380d6009436d802700160c0c5ba930b05de02442b18709142a31ea013c09100160c0c5f5400b8122002c012806b06022ba425182ef050a2f7a005c301001600942c5806b03321b6c56895e5004e4b22005c06b00160092013c02500d620443ec927726f6126c06980268123087404840d381a6214c57c40d3874e0edc0ab4091804a047415c849b00d6066436d813b0122052c976849f02be0c4464180d300be21dc63892c70615034e15c806b093e00949768c8309360f9c638945907ce0ab415a8dcb187e042c91a8dff01a6076c1de83bf024205d4210415f8e7a05a40da8c5e812304ec15c849b012205a40f54091823a04ec01282b9093601ac048954704d2127411f86f70f3e057c1278c7084d30ae408e813b004a126c11f86f70f3e057c634824f8b42039e23b819d27124d7410d8319262a21ac073423f89361e3a048c11d0276009415c849b00d61b6c23c8311160e142457e8091056a2bd491a80d3074e0edc0db8afa8123009415c806b03321bdc4dd879f0f3a2be439087d9105e0f9c57d815724024cc41348073012104ee1b8806b03320ae408e802507aa0c2433f849b0db60bdcabf92ab08c6117c3cb879d0f1220bc1b985a7051616a434f85850bba146c2bf9245104620843d68805104e0d1c2fa95910b7a0dd411f9369002e145412790c71e320d4409d89d115f108fe03583d508be08fc24f8c7286eb11bc97b84a91b86310a1b9c06b07aa118c5688eef16ce127c1a88b6d016f02dca59437186e2047403583d5057255fc231849b08f208bcaa4437187aa009408e82b900d6066436d831113d622741458fa7294a1a1c08b83e718e10c46035859116e90b2e90784fd2b910ae6035821d25060472153c66704fe364c9e591ed238e185430991bc850b49dc405883923aa20243c481990db6364c9e5925323da4ec404e80dd1e3509fe3c486db1b26199c9d893cb07e247b4342920d0b8a1dc213ec4c709b503262ba80c90db61ce43af827d27061134055943284fb519ca0b41eb861206d457c411180de1662064c587169502ee30c82b9131500960358025023a0c0c08880c901760bbc18083b32cfe0faa012c06b004a0444962879f102207aa012c27d00d60f5436f957f258a1114231879f021a0634408923f004a0c241f54025a79e009433b8351039109f618f824100d64b1497c879f093620440f5811102d206d40c641eb848206649d5937b004a11e41f5412581ae57ba05bc1250c0e) (ReplayFast.packedGroup 6 0x2b615f85ad156a1aac2c2858707a218f204cc19900ce0afc01f841f09ce203440787bf0eaa211438f882f015a026405b818d133e2684a2a8ab50d5616142c383d1072102de03c8463071d02b60cc803f083e139c407882f00ce16a48a6818d07fa226429940998332044415f80a7015a03340fa80d1240200f405780992aba229c20b861506d645dc0eb40ad80f201cc04cc18d28aa2ad43b6406199d60154038800b007e343c033819904421b6c43b80792bca301c67b809901ae06740a08d0906120bd41fc8d17199a4d4424e81350af23b2c1d3806102ce23d204cc1411a12088436d819913922cac84f93cf0a82393c5a582c3101602b404e86a923aa15ac095818a80e3015401f8067060a09440388d0f044205046758b2b0db6579443b8d09213e01e46038cf7279e15047278b4b05861684062880d0156027435487bf0ad60e9ca1983e522e20d6c3d2834f071501c601f830504a20154710806700e206346738b1f016e54ec086864501323254af88bfd075e18b40628ecb1942539c3254099858e026205bc18d07f60a3a04cc18d2a764d1ca7c918919ca3304205939c80e300fc20f830504a2094c02a8e2100ce01c40f08b272bca21dc6018cf301320d6c2ab82c705e6332405b8461095e4664a6f8123069609cc9c982eb15864fa40d840b783c201e41c687bd0f861efc3c487e30e4620b406895d30d3e05b4355845119fa46641168dc2813300fc0388067060a094402a841f03c221dc67995e5180603142d08b2704a638843a883a705b6147c68283b901323274ad080b708c2357462b84af023646944e594e7150d02de30c807901763f7c425884d10921c843ca875b105e033496a81f70472574a04cc24305e602dc1fc867d0c1a25c2038c05500ce00fc20f8305114e0d6c038822701320ec4057874281330ebc179851d0ea207740df83a71efd01c601f8e2100ce229c1ad846300f24c9440687bf071e0d141d7825104a60d2493280a90b060f9416d83c7060e26046f640558ec20154182824b007e1dbc524846304a253bc404880b101e475441c882f20aa0bcc1838a7711ae092c36d888f0bfe2a3415340558ec2292401f876f0496019c00582bf00e21d8400582bf14921dbc23180d700a901c6128817c807f131403883f70dca026424d961d24621b2c01f8a49022e2c7c67584a119ca0fa444a8ce119c616240db8a170c2e0e9c41485af07e2330201fc09909365874262803f00e21b94033807901f61d8444a87a729d6165204cd68f007e019c04c83f71c4201b425e853d07d2585cad84099807e01c41fb86e500ce045cb478e2119d602640058eeb004902660d3806d04a64b9c90384bd0aa237b410683c5013100feb47803f04ee0fdc01f8ceb00e21d843728d170d9e019c0c8887707d233da01fc3f700e200fc1f48264807f09fc01f834507ee385c0638895097a0db43b983cc818f0d141fb84c50116385c03886d51c421b9403384bd27f20fa4a0d8a3327d2221412982bf0f4a0c2c64587c705b2051c2d780c7122a0e9c0ea82070152487408990af08c233ba13fc3f71c4209fc25e8ed684ff0fdc7108ed31cf209fc0a98e6884ff13140d393bf163e11845914265949212ac675968919c103ee2ff855b0942235a01fd68f007e12f41fb834b07fa01140d3808b09de1adc441403f87ee09947108fab2046069c07d803f234a4f6414a8fff001500fe07d86451c423eac89781192046069c37283fd007e094c12d85b91976431c22a83a929b212e201fc207001b3eac01f800c81f738848118fab007e44bc372827f07fa081c19f800d93b61cfc3a387c70e5203ec006948b214d0cfe71083fd040e41dc897902304a616e465d82d727c609e488a8f2f214e1d340eb427f9f56408c045805d04fe094c12d9019218d09fe797912f0362408a132c3f71c42408c1f18f2f1f56098489781b187fa081c8f890a680e30fdc03881bf095a5874710822107d20d941258067031a01e444a80b508c20d74769941b227101c61fb968f1c4208843728095098a089c250846f0496019c0c68079097a0cfc76b83e908c2385c05a836d03625264282931e80cf01c45cf83f700cd0326182800a816f18240fd81db144501c61578a550332019c03888eb11de02dc17a82f305ee2b5c0058ba5272e128c2bb872b0cc60f9c5cc80c90fe502de1578a5500ce01c436a88eb11de2e1c05b8307060a2e9456b86672102128c9bd812d0aee202440583e70f1220e45cc93af0d161fcc2e280c8816f2e1c52a819900e2002c05b8309174a199c395849d08f22e7205bc2af14aa019c038863515ae0c2c263835110a60f9c1d38b99016216243f9890307b2127c49180cf173a02dc5ae406780e229541578b9704fe2e943728b9f08c657b41578a5500e22e5c13f8ba50dca2e7c0cc817d06e2002c0388a55172e18d413f8ba50dca2e7c1848ad706de2e6c2319325101647540338265268e518c5ce437184fe0c1c5d2436f84fe2e94184827f174a2b5c08e82af00e22e5c13f8ba50dca2e7c2318a55047a2d74a048b990b420314992880d108a28ac0cc80a7087a202c8ea826528c6086c5ce8e810a390a0e15a811c84ff09fc1418b9b055e2e5c03883e929d62e62141c2af04fe295403883e917320a0c1b6c4bd278909fe5cf82af00e218d45cb846314aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a600b80550bfe2284407882f049601861f38abd1499015600b84391bfa00fc35784e9101e1c7c06880af00aa33e460483b707ce1d4408b835b2955015601f86af002e019c03084391bfa015425184e9101e1c7c066809d01a202ac0b6816b022220bc40687e507ce0d944d289332b0e0b0c34f86ab0b0a161c2bb9367182a113c67780690bba0d14a59406989460d44258912480c3005c2518025087200fc35784e9101e1c7c06880af1bfa01841d786af09d2203c38f80d102da02a440687e5076e0c6c1ad94ab031a561c355845119c612c40bf40618b0651541b285a10761011e01f8345005b12c42a94017804a00fc033876f03c20184357809919ce05a468886cf10ee57946798c03002e00b41db84b10a3a05fc031402d8ede07843578d110d9e5794601887719e601e44de89b91a0a56a40978665005a11fcaba83a70ea20d6c1c687c30f7e1c8c4168111019a16a43e6809d286a15dc2ba858703161d7c2088738805b1b3c43b80790ff21fec3df87e50e3e20bc1c6838f0222034406685a90f9a05b42bb92090b0e1e943d8904b0c360daa00bc03f004a1dbc04c8ce702d23444030814b015a019c35781e10d9e21dc67995e51806168400b808b07c23b2c1a5830b269e00b4299890b27f100b61a583dd1d0232842a4881f0c8a0b3c00d95c902e9005e01f80250ede026467381691a2201840a580ad00ce1abc0f086cf10ee33ccaf28c030b42031403c830b1d964d3cad4810507ba3a04748854900d2207cb388625002e10740fd802d06ae011a082c5330a3e1302056c025014f1814169963b07c2196a04cc03f004a02640538061007e0f9c67981e10b121abc3b787cd10661c840d49200814f00fc0f083e719e601843b78025055a0b3c05386252c42242c205835b276a1f4c3fb957525ee3412053cc9d06261dbc0f086cf19e602c42c486af19fa24f408288f91992029c9578780814f0c4c0f086cf19e616249ac822d082625ec80140998ca23442030c03f0abd01561f389a8804b018402a803f004a343c04c8d170282342424e876128ce0f9c67b4099804a0504030803f1a1e1d8402a8309213e131c1f382a919ed0096012803f083e0184033805506a2570400582bf01320f9c1848251015a029c09a835124ae19dc0e441358f4e04d467740ad807e094402a83e700c2019c20f809906a202b42c48135168a235c24f855a815b33c459089a513524f3c406880f108a20bc0564135836e0e9c2e14099898e0154030803f026a1dba012c06100aa00fc012806d028a0f9c04c414580c20154012806d028a17fc20080c6828b019c030803f028a01540128087010602dc6ad841f04a2139c407882f10121fd4406884506a22ad450b83a31bd6117c1cc83e719e233bc59082e12ae9051602a80250106021c036806100ce00fc0a2414785e6002a0a2c14506fe0d441f384b11502026423c825102ba100467c8cef1642128c0a3415d951a1e9c0a3c45f014e0afc58240998ede057467982512d11009601f841f00c2015404c876f004a126c09ac3e706a233cc95f81b6804b00fc04c8d1100c2019c02a8351004a094c0918135096210ec1d08dec804b002c15f8024826b00fc04c8d111a0a199420f806100aa048c1638c9d0626186409a8412804b009400541358b120f9c679409980c2015401f80992712094446b8123240e0ab40538b231406356ca33811387ce2c8204cc03f00c2015404c85ff0d5e052c0919207055a029c6818a031ab603eea3380c787ce33e204cc03f0d5e107c03080550246481c15680a726f620243fa880d108a026425187a728ce0f9c67740998946280c04c95750816482c19e899081771994aba920d081617744c840998ab601c6a3383e719e1018601f806703c203d40748221017601b407d8227018e002c15f8061012a59fc31f85e703ba117c98780710169018605d806d0246031c02a80bb00da03ec113803f0442107c0f0824b05ae131c42983e702260e9c3db836506b61bb422f80b501320182089c22100ce031c00582bf007e078412581990a2a029c9b580b4818f02ec03680fb044e031c01f80e901ea0784b3f82f303b903ee18285ce8177015401f81e10496088405d80b508be4c94405883901f6089c1848095045e0bd423c8305093639fc910800a81f7088401f81e1049602ec05a845f264a2034422861700aa03ec156945d0bba044c00594b1012a0d4483a41138496117c992880d108a0ab4a2e85dd0fca0b1c11183d30816264207dc0e901ea00fc0f0806706720afc00582f303ba1874063c307012902ee02a803f0442107c0f08067021a02ec19c919b08060afc11386312b6a4d1c005896f06ca17a403040bb80aa00fc110841f03c2092c0cc80bb044e0f9c1a8809906ca4804030871f05ae203cae0937b012902ee2119648816f0ceca694099825a04bc0ee8071913606fa030c24b01624d1c9b59189037e0d6c20593cf093e3b1c4044055807e019c02a80710016018420f82bf013207844dc89bd0abe339c35780792bca21dc6018cf31d96071c0fa87570eaa212441680ad815a16a204cc06100aa01c400580670132066415f80a72aba229c0be861106b64da405a40999c420154038800b00c2026424d819900ce0afc053803f19c602dc16d92f70836230a05bc03f19ca377c24f8309163d) (ReplayFast.packedGroup 6 0x18622e806080ab005c01885ff007e1abc9d588090fa2199421c824b281a102c4088011004a0f9c526858900aa0186b1087a680ab10fc22083db02de0862018c017004a0c2402a88d705ee29dc39e855b0cd2092c2fe803080ab009402a81690bfa1b844ad865119c901560128309002e05a417b80550ca2063202ac1690bfa194458f8cc10cd200c613e940c802300fc00880250bfa41d40d183c5030608aa008c06100ce00fc012801700220154128803100d233c403780ab0872260427281bf2616203c4178d0b008e26d44d88b250e3e044440591d510121e2403d8e4f013a029c04c800b02561bcc37f87a50eca467c0fe90a5079642b203dc16b01960792037c1bf069201e41f38ce480d300c41e780688063005c21c803f00aa0944008898109ca203c38f8067004a0184088880b107220243fa803101ea03a404a82270cca4b54aba840b00de0d9499883ab013a588405a840f0de601ec8e3881d234101be0188095002e10e401f805504a200444c084e510121fd4113957508164b541d38061101e1c7c1f38067031a01e406880af0762028c3a8403180c2005c02a80111302519c04f803100c2005c21c803f00aa0944008898109ca203c417871f10121fd440687bf00ce02b403985a900f20e3c904806f0f4a38cc96a40ad86b6005c21c803f00aa0944008898109ca203c38f806700c2044405687b50f621f243d28017087200fc02a825100222604272880f105e011c05883fd068e44941a8851e81630f2c1e38347223644a4a1a94931e5902b61b385310d59027e018803f00aa094400b843900ce00444c084e500c220243e893b500ee027c89b913b079615d41e391131e6244d41349492813f019c00b803f00aa09440308077087200444c084e510121f449da803126161fd404f8ce1163e2ff4aba840b01473a44765409f802e00fc02a825100c210e4008898109ca20243e893b500621fd41f38b212aea102c04f806707320e5c43a403180c2005c21c803f00aa0944008898109ca20243e8806700624ed403b8cf907ce017a018c017006201545968439007e0944008898109ca203c030882f28ce0d6c21c8cf90ea20e9c34f856a80ef01e499c4069802201540df8061002e2604a338cf080c3015446b8017087200fc12880111302139440487f50ab617fc96a83a70496203c417880b23aa019c03083cf07ce292482a85a914d21d441ad933900ee57dca32406180aa235c00b8011130202b4125405580aa004400b8439007e028c0348a9f09c2203c417806080d3028c02a801700d202a41648137271101a603483488147015400b843904960f9c1b280691bf9015602a803f0296004400b80670146123c54f95f500f2203440783490f7e1c7c41780ab071e01cc43785a8814701540a58011002e10e403384e1101a203c3df871f105e028c0df8d0b0ab6011c03c807306920e3c05585ec8147005c21c803f09c2203c41788090fea20343df8055004a028c0b0818f03320c6412585ff06ea4154969806d14d20e9c1c683cd06b614ca051c01708721384407882f0e3e01540a5806700de01cc125905514d2028c0368374814700fc125801726720d6c2998f3680e701e4066406f802e10e4270880f0e3e20343df806700de092c04a80790cca48040688365015205ac057857907620e9c2d083e506b60e32037c01708721384407882f10121fd403390550b52561c2c4806f111e222c2ff80a314d22934023871322e2412ca1a847b081610343d384531d9501beac385850b121384407882f0d3e20343df807906920e3c0b580ab0af24c6c8be941680ab00fc0a58011002e10e40338a49031a267c4d084ab00be377c6728665075e0a042ba8055149206340348e4e80ab0f3cafa880f0e3e044402a8579282e1f3c38d87eb1bcd01560b5813302620d240399450808f15dc2d44011802e00fc03380470022015423c8079033210e40c684e92616202c8ea88090f12017c4d0899f00de01cc58f8099198200b49a785108133128c498925323da4ec450685fa80ab00fc008804700da005c21c824b0bfe29241ba825111ae2a342749587101a2024405858b0b121efc3c491d514d2293428e934f06b629dc1c4887924a622d49d84011808e01b402a80112712235a008c047002e0154008806d2712089c13880b102250156008801700aa02542ff82710162031a02ac017002201542518439089a05ac95e405582960412008c01107f900c621c80950bfe302498595f48023005c21c8099008e0414018846f07ce004411380551641004600b8439007e02641288047020a13a440591d500ce01bc103803106fe026c09a80f501d20254b3f84a303ba0bcc005812b00221bfc3d7876503fa42c48568383078e0f2c32141358132041404d83e7008e00c400b81350f1633e209ac3e7002e10e401f825109d2203c417880b107247540238067020a01bc012806d0946074434f94670b0e26944d493672c7616148e3800b0256178c9114105802e092c46b8a8d07ce02b6526858916950266023806980da4e2202ac1990b124dd4b4083b50c15011e00b806900aa011c23c84391bfa044a023c017087201a40cc805509d220343df8479163e011c1c7406980aa11e446b4055802e10e401f86af00aa092c2ff88a1101e20bc0348a49295641541ad851d14d1)) (q (ReplayFast.packedGroup 6 0x1a6157846302fa57b44b48a3a80cf05f42f3896915cd00e61bf8039005a000c030c32907c612fc7109015221a0bec177800b2132018488785e7037101860058e2101163b246404039805a0dfc71083291d6a01e410e90991d360ebc80a8f2329760f3c2db84c3078a43e2016c039005a0ab40d2837f1c4246ec901821d106e3a6a01cc37f005a0ab40d28e2123a622b48dd944705de0bec8218a0f0016095486b402d800600b415f8138805b0bbc157837f01160ab40d280031c42087417d800b05660ad42ee8d592bde18bca238b7f2bda2942012c30106fe3884018814b01ae443417a8f2300660d8c80a844b0a4a43fc12991e31901000e034817b00d200441bf803900c2009426a8003096a01bc955944b0f361e7c2c187550e4200b415d804714961174520404780f2034409e81f4805b0dfc01284b500d2004401c806125561e7c39088110f361d54037944b0b063884531820709aa002c183807100f201cc06880a902d6086c023802d038e0d2c033406f91da2d4a001c069002200e403084d50006094c18381c30f3e2044038807900dd01c60cd888d14962a648f9406f83861e7c39084d500e60344054816b008e106c97b84532621011e0e1879d105e1e6441c879f0f2a204429b8b5109ce03dc5a98d711ace1a7c04e82f1008e02049064003802213541bf8e2113d6129c3cd879f0eaa20440378fb7083601c403c849903ea02a40e38003043501c64468a4b121e15f2037c20706fe443484c8f23202a0ebca468ecb0eca071c38c81f500f21cea034c21d007300941fe830109aa00e403480f7033e066c04b8079032202bc068871f101e0c0c27f40698072135403486db00de223457981992bc901be5a5858b12f201e418185cb02760bbc5fd403989aa01bc07b809709460c0c01c406f80d21b6c26f806f111a5794579406f8db6128c03795e500f501be181892680d32a0c6148a4b012a2d4a012c4d5004a0ff4034806f00e201dc1818a99032202446148fdd1ae101de26a806901322d2c0ca84e30d52160c2c58c19101225e43fa807900ee0d241ad80a907ca0c6c1d388311849026626a8069150630a452580958b16064499386cf060635c2048c4a32b0e162c03dc303185d01c64468af3047a2d4a037c025012101a607b819f033602bc03c819901a21c7c40783030851009601280f7043a01a2012c37f00c2081c012821d047e135400889eb028600c40e3806914962d4c179807919be4ae4531944b0f361e7c35487550e4213dc0f991f100e501a6abf801080cf01e403981f323e23a8a030c21d0022215c0cb8a4a804b1354030821d0049018636e8325263a225c3cd8a4b1a9e1d54124405f87fe39ec1338e8a8087133402140559d9623fa01fc03f1e0a3bc479d8f3504ce237a01fc51b007e4594a1a86870f9e0ff43b38207107e42ca01fd1431f7603f481b40318022050c0644017885e4702008c0610062004400b802500e2026404a86010c0a17e4152800b007e342c672807b02f6242c5508b250772207c3968cc6807f009404c80950bba019c00b8011006201540308071007e11740bd898100de102cb108069261e2c8a01fc025013202542fc8601054a177401f807100c2005c02a8199006210e46ef805f031a139c987930b163e2ff426480e6813300fc03883ae812b01c403080550062005c0128067012a0f2c1ac83190a7210d40bc819d014e0f14205898100160f940378a8903063394592809900f2274413382b88133260421c8ce5037e2c9403c8ed10a8102560388061002e01540cc8031087200440128067087610dc24d84c90816139c40688091016203c3df87f523aa1c7c4178111012a242c1ad806f19ca06fc4d889b5164a01e403985a9013602741c580a7069e002c3d2812b0de501be0cc843909ce203c417871f10121fd4037805f2aea2c7a037c07901a205ac037409580d201ecaba8b1f08ba2c8a03dcce508ba33ea038c061002e01540188025007e0d4404a807b00e206fa03dc03f004a00c4030835100f6025624d8d5b018210ea03dc01700aa00c403d80fb012901ee00b8055033200c421c84e7101e1c7c40487f507ce01ec1b2920100da4e241139575261e102c2ee852080f70664273880b107220243fa946700f60e9c17180bb164101ee96a92e916420bd4661406fa52211f434f809480c311e40128509002e01540188439002201841138b2308ba2c7c1f38b2100de0e9c0db406f8962214a030c0250a1201540188011002e019c03083e7269e01a4251807b08ba01e405a8cc501e601ba03dd37b094610e40c68cc1261601be396828480d3340c22e811680c312c428480611a0633e422e805f10ce025421c81b680c312c4284819926f6202440787d10e3e018407a80e92cfe02d41b281dd08ba48042d79477031a01b41d383bd06a251ec340918a80c3128c258850928ce33bc22e8ce106a232f4005872d198619ec4bd85af277651dc97f8e8501da0ef40108dff0d023a7202ac0310022005c012803f049601542ad8061149211e41f38251151a29342c48b4480c31174030841b0f4d0156008801700aa235c0348a4908ba1e9c0ce812480d3015446b80310bfe199400b849d08720094069879105ea06747128a77262a002c9b7891e80ab00c42ff86650496004400b8025281a102c03080551491) (q (ReplayFast.packedGroup 6 0xfdc01c82af060601cc37e804f15ce2b4c03b84d500f20bbc56a40798c32162c36d83150cce104a03bc04f06020abc1fb830300e628ec0cc80390b162b9c37e8ad30db60c5437582ef0d22006483083e70cba2b5418682cb15ba2b6c3088667273616d456f849b0251013e1fb83030dfa0abc03986db0072162c180804f0dd60bbc17d801920c2196c32e800b0bba1844311807707ce01e40678bbf18de0e9c0d64079855e1cb41198b8a80ef24e44bb840514a5013e0ca82af0db6162c18084d500ee0c0403c82af0b160dfc057807b09464dec09d968528d603cc4048575013a013c03e91d90e16538c107407b855e1b6c2c58315170a186403d8809101e166c0d0407b855e49dc3848d91178e0f9c4788bbf06b606ca03cc195055e162c03c885523b220a40d54079855e1b6c2c58077927225dc528861900de20241f882ef14a501ce01c86fd05f62784157830115c202bc2c582ef00162dfc1578bd50d9e27840c88b91131a281c0b993630d222f02037d1f3055d01aea34800a808f3d547b481e91cf100e61fe8329090a011c0308039001601ac037800307fa0c0c039833905de2fb4609884117e901ce00183fd06223042037c2bf05622fca035c3fd034a00e437586910632483c4ee8d7f07921ffc03383830f4a1f1ca468069a1323fd40f3905880cf246c18c83c906fe0e041af907d21e6079c817406185f60ff2023c3fd0077042c0d2812080730ff401c94cd16bd00e61fe830316c20c04567813b05de2d6a015c39d005500b63778527043500ae27e8e21157607e406180190a721792013c18d19d62ce40138cd4804b148c0e04003800600ac3d4802b021a000c01284c50dca0dfc036802d07fa004429b8039110e0ab4163886b00763db410d86bf26d100e6001802b005a0ff40368025034e13143728887002214dc26a89eb06461e6c3aa830b05ae00e401d8a208073135497881c703e900b619488868057000c372802b002214dc01682ad06461e5c3c4879b0efe0ff401281a7098a0dfc710806300723f5408f91531306094c17993d904ea04043bb8919107a2d242e085bf1b860a44649403986fe009401583fd000600b415686e5002214dc262806d0076245401c834b1312086a01dc0a9018a4ecc0cd888d11d2297a01cc4bd07d203ac219402d80560ff401284d5000613141bf8e212476048c084810b1cc2018c17c895703aa322c13088fb02a64fa425e912c8057533400140258006533400184c506fe38841fe8011004a00ac01c802d1476580c1f48ada805b00e41bf8e2100060ff4012802b00221b6426286e50582174c3cd879f0f3a1d54390882f0076285c0e38ecb0dc6065c01640398022064c1bf8e2100060ff4012802b0db2069c47483270f361e7c3ce87550efe2114390882f0072071c01d80470b5a0344355816d00c209ec9ca8067140a002c9ec91a516f9019e37283e9177d0186012800307fa0dfc710802b0022064c36c83270f361d5401c81c700760ab4091834b055a221c008814300160adc0d3837f1c424f646f5846116f9011e0088047055a4c5c0e940478dca24e40c9827b14b6056444a85a280770b040fa40398022064c36c83270f3a20bc3cf872111d21b94765802d14d62964160827b00c100b62d6806b01a100ae00886d9098a1b94157821f05820c94465879b0f3e1e640e387550e421e5441c81f70056253c765810f007600b413d8895055500b67658377025e2434aba84a1108e0bc2015c2c1098a087c372837f029208a4765802d04f60a8c28788950816024c015402d90ea1ea423082a2804b004400184c500da0094157821f00f20b043d4827b054500960088003098a1b940d482ad004a00b4230838507d200e402386e31eb201860ac8a65112a295a023ca170b12225c419816529b900e633583f314d500b6156897f00210096036801100f2516470d846107d21ea45da4003800600b4008803905825294001802d004a09441fe803900c200441608dab0f3e1e543cd884506fe388402380670536119444b895f14ba129476584530816106c24a957505ee197a033c01104a20b046d5879f0e42107c03c894f1162232c05481c71d96086c1a0825f167d011e0088251058236ac3ce882f0f3e1c841fe820700ce253c02385830b42574c1a04067858236ac3ce882f0f2e1e243cf873105361194451889f14f6169c7d3869f025a161c28d84f71b86171482591bd0e7e05544098f04808f004412882c11b561e7c390879b0eaa011a030c011058236ac3cf8721083e55c418e84630d56169c008829b00f2253c4658425068100e60168011004a094400182af0072018403386ab0c6e561ca258ae080cf004412882af00c20af4005830700220944157837f00c20af400582ad083e0c9c179879b108a18ec231944729f63a646ee40618aaa0c7201cc02d00220094001803900c2002c0a1806680c300e41bf802d004a000c71085dd055e0ff4103841f002209441798a63064e239c3cf87970f3a1cc43c4882f2ba6161c7858ae112122f545c885df0d0e4c248de8d92807317741bf802d0022009412880031c420a0c1578fa70a0205f42c28587120a242428d867f060e098c005402d804a000c016803900c20c0c17d8067855e002c033847280c30dfc01c802d004a000c034830305f60bbc03091bb140d) (ReplayFast.packedGroup 6 0x2641028816813303942e882351286091404bc30b0992541204ac08306520ff4007802100ae01a427e837f00160b3c2fe80c1061604fc48a8217110227d49e6900080d3003c02b837f074601a2049c2cf1fc5020e02b83390042002c007808300ae003c033c067029d020e0398143043a004202bc0570696003c0418517055e135400186d50123290c156806d06520ea4008886d174d020e02b80210016003c06f825504c213342178083135e0d0c772815f0ab20f147c2408380ae265c1a5802b063256540d2859680fb0c0c177803b000632e2034d3cd00f9015e02b8021001e01a47108003279a01f402ec0031486388408c811b055a01b419483fd00220fbc25589df0f3e1c849008ba7075203142d0805d125a02847fc83e907f101f6010807b8b72002a034c057001e0b5403484fd0c9e17f41f782d500320084167800f0232046c03683c104225a3c013406980ae0354010800b0106517a02bc069001e008406a807d241e565432d807b00ba1f2c1fe80910042015c00540918116554c0ed83af1326006a03ec65b11c6002c18082ef066e142c12094cd1fe101ee4cb80d52b2a165a034c021001e000c9e683e31dfa00ec5d840578b1a3202010c00f00420b4402b805980da0f9c1fb83050065015e01082d1001e0b4c16380d507de004400784d50db20ab4036800316f62b645218ae50c32286c3cd879f0efe1c849008ba7276605b414981c70751008602b83f7004100c6018802680af003c01082fb029e01b419c803107ce00ce183802784a2101a010c02101aa51a417d807d01bd008601082fb01aa094c0078033004e035400180338dd2180cb0e865d078e0b3416e402181aa003c1d7802105f60ea2013c07d265e0f8a010c2fb00ba078c39a83af0042022c182830713aa000c3018605125653d44c9857b03f5008606f9469000601f417f830100f5003e06a800f004e0f8c489800b001e009c019825b07c601641fe820700420d0c84594a91e29008600780210116009c03683e3001600cc133825b00b2015c0e3801110a2466c04840579afe1ffc27c90bb00d239146ac402780b2008400882bb001619b403e402180b20ff40078011004e0dfc19c82bb01aa3624103800c801f0164007825305a6000c01382751b120044183853704de0ff410380d5024e44bc04a90a6801f003c02c80270042015c16b811b012625b4510955a81270ff402b82d70532021c08d81811286085c12280ed086e0eec4c3405787fa0b3c8d8953713ea245410b8881086d008600780270106003c02c80270126000c02c80110a0e3884007802101162a6c00581bd07fa009c3ea82ad0bba356417a82e505ee020448a90a70f36085c4228513069a0fe43d584dd0fde42bc02b84670c2e18f2010c00f01162a6c005805907fa081c01380210ace020c00191df1d96024c6ac80e505b232ec0ff94af0eca1eb46c5833e812738840458a9b07fa14b4497843b1416036c28984bd07f1020e04582cf2aa63f8a010c08b001e002c0368021059e554c12683ff08da099c7e5402180b2003c00581bd055a004401380031c4206348978fcb04ce2384072811701fe082479e400f801601641fe8119055a01b4007802109fa025c56095d90152024c00883fd146e081c24c8082812f046c00793150006025c02c82ad002201b40e395b913bd025e005800f004213f451b800b001e008427e805907fa081c08c82ad002201b402a95d9158202a424c8083012754ac7e54083a91a1d9438c873a80ab020c0508213122a04dc09f830a8043046c98a8003037a01641fe8207004e1f5408c8103051a0d341b087a50ace1f1c3a5948d04020234049808300420154109897480ab09e410381cb00aa075c8184093899e517a007c00b001e0354a2f400f80b2009c007805b85ae030404385fd0c9e0ff408c811b06160f0409f83a905da25ec93389150d7602f407783c308560f32007c05905ae17f432783fd0232046c013805b0e6a469410983c1122a056c007843280b701641d4968f075d016619480590272094c02d803304ce096c04990bb09fa0212049c3e30116024c23692928127443c28c910d1ab20b6437a909880b70164045813904a6079c12a8261099a13f41978f691f1a1cd4150885880b304e412983290672095413084cd09fa0cdc7c6400d801a44ba013c0270272009c11d802b068a0ca41f181e70b75009e022802b068a00441cf91970696016c02c83fd0436081c04986bf0b060f8c08d85170006009c12982d7102e1b144d785db0a41009e00889df0f3a20bc0c68507001609d4137830505e60c1cae980f90a4602540138116812b00442b391f11de23cfc78c881301ba171439f87451c9a1f1c41381ff10d24cd2049c2ad0576358c6bd91f100d102460fa95b701030c84a27821e80fb000c1fd407b975a045c56c813b0d8501e6830946880ef087401c4067843a013a01ec07900ce0e7c37580670cba18441bf821d00f601dc034808f0ffe159c01c806d2af20f2401e8e0315660e0c5899195032202bc06887a50b161b3c38e87c709a5019e10e807b00ee01a40478039065a01b418194cd0dd60c64348803b2af20f240338117031a380c55986cf03224c2c144937b194d01ee375805d09e501e617d86eb043a3a6c32b828703d6077a03bc3291afd01ce1fe804f8602)))) (q (q (ReplayFast.packedGroup 6 0x2043cf88110f361dfc3cb830705e60b1c3468009001a116490380212356019400f818f087624d424d83c7087a13fc23384088043003c2ea9079291a3c32004c68d061e1354a00807f009601340cb9395075a2ddc0968ad2800f0024005802f0aca081c00340098aca081c0178021001600240dd81bd00460dfc00783a51fa6003c4b580292b4a116c2b44021805e002c2b28207004a001e1d080070042040c1b0828d03da09740c28ee4804b0ca4012800f0b9d009600580090376008c1bf81bd005e009c1a687a50f8e003c1aa808306520fdc16b8565040e00441568007010209443cf8721004a08542bd829d03b2261c16c9215136602340fe8a36804f001c80040258376003c0d7896b005256942b480410ace3d2c278833501e204444e640098016008c1bf8007001e0abc9e68009003248d416a820700224e2436e835127e2011cabc83f7074a07041f38ca10e7e009479787c70bfa009c2b6807f0d1a026c82b948b20f10026011837f279a002c0178009008f0dfc003800f0742049c753940100a20e5c88b4009804601cc10e8011055e135436a82ad06461e5c007802f27e20c3c103837f279a002cabc81c10e7e1d1c3e3871900d2500403f8009009601340cb83ad001e4fc4003895d0a96522c052814d1ee500be1a8802380ae0ab41948011008e00ac1d0802f00460c14183843b1f6210dc2588b468047011c7108565013a011c1948107008e3884017818d06520044156944f0f3a20bc36e80070f3e0e8400585ad0b061d8c2c480210e62025437283e905d22cbc021849b095a008c68d4095865200441568047005e0634a27879f0f2a00ac2b2851d075e025405c8210805f1c9471083a100561594005809d000e003c01740478aca081c0238253013e025c6c4800c813f011c1698047012e003c18383050aca0ca4156809f00c60f141e587a9007f00440c686dd022e02043ce882f082a27541288a170b5200fc145409f8aca147c1e2800f034e0d6454a409785a6000a023c565008e027404f8565008e018c1948011055a001c00782d70b02462497886310b9e1684205809707d2093c265893709ae0c2c33d89a6813f15940238003013b018c003800f246a1ea4650823e812f10b404140478aca003c0238097276e02662998a12812f0ab41948565012e003c7008047034600440c6944f0f3a20bc3cc88390f3e1e54003830b12f602541f486e92462045c008818d0dba126c1e380990bba080c9538d1a813351e42344095822e224c29992f9079a2cd47498d2c808f0ca400882ad001e025c700818d289e1e74417879b108a1b7400582d726d6173c023811701320fa404a4099822e06343868ab50829011e2b286e5075e08440ec80a1008d025e2b280970b3a147a04bc00b0652004415680030a0e277c0c6879b0f3a2114417851f0dca0fa408b8095812a2ad49538d20812b06340088a4328b22e9a041c00b008f001ca2f40438dca236c91840258a46002c003800f129a4f343468c1f2261001e0238025000e0cdc0078047004a001c1988187023d001e01280470016001c1948042804b00942e880070a560ff406d8047001e26bc217812301ca220417e82e7043611dc185402580ae011c04a82950016001c015800f22a6025c4688025059e1d1c001870f0105025e0078057008e0ff404a8295052e0044156800b000e00ac1338041055e4b9c08f821b031e160c2804095800e46c418b408383da003c1128487210d01ee185819d141d017e18593bb145d011e13780568083003c0234029805207a483b4029801e3af2003c04100ae0e8415682730ba2536400580e50bba003c01b822d065200441fe820701060dfc1d2835b23ba084403d802919760b5c7ea8aa90a6e001c04a82510102017c16c879b0b061de413680970ad24f347974097855a0044040879f0e4255e4005800f035e025cad2896b1202023ca4682df2546394c0888765051603c44fe86fe812f00440e0859323de082a03dc05700820ca400783a101060e948ee821107fa1744139864f0c9201ec51389f51cee007c41d837c812b09cc76491ff2a95020e02b8329008209cc00780830127477c7ea8211075d020e02b832907fa01042e88273001e01ec4fa949b1102047c2d081a7075d01ee02b80410652193c1fe83a101ca09cc2cf8a09012d001e19584ed0f66001a02fc2991412144c364830b145a47e2020c07b00ae09bc005832901060dfc04983fd0022081c187805f279a07a412c80408127020c1bf8057065201ec137800b001e0e948ee805f279a07a404a408380ae024c041404180823b8c7b581851eb501061338f132112010482d40838106015c194807b04de002c02f93cd03d2026404ac00f11a221cc7b4405f87fa081c02f408380ae01ec137800b0126020a02fc00f00be40a490487a50f8e523473782671d49020e0078edd299e020c1c38fc28107003c112407b80ae09bc0058083024e027c04e837f00f6500434680490832025204fc32904de002c04181e907fa16e412c8094813b015c137800b012616e204cc87d086d024e13780931c41025683d82671ec1020e0078e7504ce3b02034ce671d7e52347504057801e048a010c2671bad003e02b839f001e020c15782ad06520044a27879b108a1b741fe8057010e046c01080690bba015404a84d505ae) (ReplayFast.packedGroup 6 0x55a036c253138501a61fd800a80cf094c19b40658a6600e2003c007039a002a031c0630071018612985ee80bf094c5d8405d840e4f5a02dc00712ad0166392800a80af001ca56405584a6477a028c26f0015013610d80388097001c7a44047858e002a022c007200d010e00390148083001c7ab403f800e3be2018c007202d00be0038fe8804b001c0f84021800e3d0a00dc0071e990056003826a801b0034004829f002a002c00d80110576019a00dc01500160034004829f0286004200ac009001a01e41fb829f060e01b4008830504a200541f38030802b070c3cf872110220b04038920107ce2d0c6a792ed1aa9003e0038e6d27fe3d22006c1230013004c004800d000e000c167851712ae328416a811b07521512006c00d0602004c0c680110dba0ab419180070026003400483ef00da0ab43cd875503de071c262801a801b0ca4004800f001a00542fe8018802b001c004800f04a60b5c15680110026063400686e504a2560c3cd87550dba0ff403680150d261a5c26b81f701210056004800d05ee004c00783fd023600543ea8a0b004d005604580450696220ca9a8014801b0024009800f001a0b3c0c680110dba0ab412983230f3e204408d808b061600642ee955312f64ea4128889309ce0b1200cc5170faa005e1678016801b001c004800f04a60b5c009818d00221b7415683230f361d5408b83fd0232046c03680190faa0084013800d038e07bc02e4021800e063400886dd055a0c8c3cf87210f361de40368253045a477c13583a90bce009200cc30b07fa01141a5878705ca0032004c32900260024262802100320b3c11f8ca1098a0262010c00f04a6173c004401b847e0ff200bc253086e46c40134009800e005c156801101021e6441c879b0ef20ff4009800f04a6481c2ae818d00361774135822d001217f42cf8881022e0c2c330867b241a126c0218892801317740c692e7240e0ab400880810f3220e41fe8fd505ae042c00495d90c0e163c08b830b0bde0fe483686611126483200dc007002e15748a98013001e094c01384370a5e024a00bc007055a0044040879b0ef20ff4009800f04a6481c00b85dd085a10bc1358fb7045a018c021851e802f004c0078253002e024c1e582cf1ce1005e973920707fa004c0078253002e0f2c0a8802f0041005e97392071faa0b5c1d7851f021657642a880bf06d2140a009c565043a005c043811b002602dc0038017001e094c00d80870232004403682ad01021e6c3bc803f0bba09ac11680410a2e0b3c02d4041800e0ab400880810f361de42ee826b045a1d541fe825305ae205caec800d25e21afc05486e50d3603bc2168041093207dc454403f810e046c1fe837f073e094c3ea843713ee009a00dc11b00260ff439a8213125a015448a8137027e0c2c49b839f0875005e00d8301002d008601f83fc802f003c129801b033a047c11880132c924d6c1aa8a950042030465d8016804308c412992e7033a047c08582f500f6052c010828d06c21b0408183cb1425009e00382530166040c1468361004e0e0c33f87a506161f1ca214041800e411472e8f511e0240842b88ff2804f040c14694e506c1006e194802700360ff4973803f8b3e086a013c007001e094c7ea82ad00220944253879b0ef20b5c08592e707fa009c00d8ecb0436576403a86bf045a09ac01f82f713ae1344238403f8bba094c18595191336036a013c329000e0ab400880810f361de41fe801b001e094c973920704361afc35d80270bba09ac1168817036a17ba013c6bf04a651e49a982d7102e0c2c12380db06a614b200dc3290b1e009c01f804700821924440842f130e0e9433c85490035011e8ee80748083001c1fe820706fe003c1468361016652343b287ad07060f2c081403f87fa163c013800f04a6477c16b810b240e15ec14e81d9126e0c2c33a807506a214b422b87fc804f003c0138007036a18d41568329002202043cd877906fe094cb0e82cf240e32841d2802f0bba10b4135805f208240b4071903e805f0ca45c185ef10fa10d2013c0070652003c12982d7053a477c2c78fd5004e517c4c3817112f615348244027800e0ca4156801101021e6c3aa81c703e1003e005800f05a2009c16984d5055e1b54168811b0006004416382ad289e1e6c3bf802f01222dec0e391a527422ea2017c2d100b1009e0058305000e002c00782d309aa000c00882c7055a454c18382f3005e0204782802711e6290c5bd8b89066623dc56c879b0f3e026c0cb82370efe1c842408442805f002c0078011055e0ab413a80810f3e20441fb82512a360f9c24d807500de16ac1ad8e531771003e003800b001e01b4156830505f60044040879b0eaa07da014c007010a07b49219026804b26ac69081972401003e003800b001e15740124027800e3a22007c2ad00160c1417d801101021e6c3aa8061060e09d413782c705a6000c007835107960f1401f400fa5ce454c15687a9034e047c0848023001e0082012c007063e408a007c007084e41347fa808f001d008e6508cd08043001c782400f800e07c482790071eaa3fd4323902e801b0c2caec89730bb10026194810b2bb2163c2bd829d0cea261a003c00f0246001c169800f005e008c1bf800704a636242b2820722a609d409381c50e7e1f1c03487470fe20ca400882ad060a)) (q (ReplayFast.packedGroup 4 0xac02c8107059e0014045929b11ba0ea400c94a11171001600484fd00023884218846d005600dc167810700020164005899900da015a000c00107460012000c123065200141d18005020e00140158007006e00041bf800b874200ac00b4007800227cc085871504a200141d0802b06fe038401b802700aa08b41568011094e1e6c3bc80150f3a20bc973804d0b060e84156802b0876282c24d853710ca16b407b85e700a5000600582ad002202043ce882f023a001497380e1000e0f9c000804d022a1afc70693688003001407092e7005a04740a3802b074210dc156801101021e744178007083647e422c800d08760f9c21e83f909361e6c4228755008e049c1bf81c70b1e46ac01286c900921354019800f0c22219400084f4800f00ac1d08459001a0fe421b843b00a2004429b92e7008e038429d8013009a160c00f8177006a001c2d682ae800f10ec24d843706fe049c01492e7008e00dc01183c7126a006c06c8006803f4b9c5d540138b1e46ac364801f0111003697381a70f5225d45224005801a00840098041000a0a7c01c804f0076019c02e868f04ae0112020c013024500e609c800c804301dc006401b8042010400d81890095002e169800a8047008c01c404f840e013a019c033001501c6129807c805b00b401c406f84a6) (q (ReplayFast.packedGroup 3 0x73c412806300c90036008864105b2275415d8031001e0f8a003c003000a000400386e9034e111c1af831900b6007402b40078016000c00280010596001c34881a50dd60dec18c83e100b5001e06a80e1000a265c00180012b2a196c026834b00b63a44215824e80070034a668001000638840048005000d003e01f86f5005d00360008003031a002c7108009000a058c4cb800706020c0c37e82ef00e201dc0d2805d13fe25446bf891b0eea1a3c0a985b50735001e02f80e1000d002e0028122801300240028484801304e4002800100d6000c0348042800f1734018802f0eba00fa002c00909fa00042368e210862) (ReplayFast.packedGroup 2 0x16000c00480050002022c00388e50dca1ba42629605299a5654165806f0ed60384026818100c1001e000800700060024002800d06060c041778ff101aa00f2006c0e1000e000c00480050002265c007800d0bfa238c4b080b90b2d003e4cb81630002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33545 : (runProg 6 (evenMask 217) (s33545,get4 s33545 0) p33545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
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
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h52 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R Z7221 u82 82),(R u1 Z3 1)⟩,⟨(R Z1046 u22 22),Z4648,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5459,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u106 Z3005 106),(R Z6438 u52 52),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z172 76),Z3990,(R Z7392 u52 52),(R u76 Z172 76)⟩,⟨Z1349,Z4827,Z1349,Z1349⟩,⟨Z2321,Z5579,Z2321,Z2321⟩,⟨Z3182,(R Z6751 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z512,(R Z4232 u84 84),(R Z7676 u118 118),Z512⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5111,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2528 113),Z5741,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),Z4462,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1820,(R Z5244 u84 84),Z1820,Z1820⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6023 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3577,(R Z7097 u74 74),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3814,(R (R Z7252 u82 82) u108 108),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4706,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2115 106),Z5498,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3045 127),Z6566,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4034,(R Z7445 u85 85),(R (R Z270 u22 22) u38 38)⟩,⟨Z1382,Z4865,Z1382,Z1382⟩,⟨Z2358,Z5606,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z6783 u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4330,(R Z7754 u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5140,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),Z5766,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R (R Z6977 u70 70) u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z788 79),Z4515,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1860,(R Z5265 u84 84),Z1860,Z1860⟩,⟨(R u127 Z2852 127),(R (R Z6083 u70 70) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,(R (R Z7116 u74 74) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R (R Z7283 u82 82) u108 108),(R u1 Z44 1)⟩,⟨Z1262,Z4758,Z1262,Z1262⟩,⟨Z2192,Z5521,Z2192,Z2192⟩,⟨(R Z3095 u52 52),Z6670,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4140,Z7588,(R u79 Z343 79)⟩,⟨Z1412,Z4897,Z1412,Z1412⟩,⟨(R u106 Z2387 106),Z5653,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3258 127),Z6847,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4380,(R Z7795 u52 52),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5169,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z5823,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R (R Z7037 u74 74) u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z887 u22 22),Z4541,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1911,(R Z5299 u84 84),Z1911,Z1911⟩,⟨(R u49 Z2917 49),(R Z6155 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3656,(R (R Z7163 u74 74) u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,Z7326,(R u65 Z126 65)⟩,⟨Z1302,(R Z4781 u84 84),Z1302,Z1302⟩,⟨Z2250,Z5547,Z2250,Z2250⟩,⟨Z3124,(R (R Z6713 u70 70) u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z420 1),Z4188,(R Z7631 u52 52),(R u1 Z420 1)⟩,⟨(R Z1470 u30 30),(R Z5069 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2475 u40 40),Z5709,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3291 127),(R (R (R Z6884 u70 70) u74 74) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4422,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,(R Z5221 u84 84),Z1783,Z1783⟩,⟨(R Z2699 u84 84),Z5860,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3521,(R Z7058 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R Z966 u84 84),Z4578,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2007 104),Z5420,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2969,Z6243,Z2969,Z2969⟩,⟨Z3703,(R (R Z7185 u52 52) u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R (R Z7225 u82 82) u118 118),(R u1 Z8 1)⟩,⟨Z1141,Z4680,Z1141,Z1141⟩,⟨(R u104 Z2081 104),Z5463,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3009,Z6535,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z185 76),Z4002,(R Z7397 u118 118),(R u76 Z185 76)⟩,⟨Z1356,Z4845,Z1356,Z1356⟩,⟨Z2330,Z5583,Z2330,Z2330⟩,⟨Z3198,(R (R Z6761 u52 52) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4239 u84 84),(R Z7682 u52 52),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5116,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2532 113),Z5745,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3347,(R Z6919 u70 70),Z3347,Z3347⟩⟩,⟨⟨(R u79 Z752 79),Z4472,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5248 u84 84),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u63 Z2814 63),(R (R Z6034 u70 70) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R (R Z7102 u74 74) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R Z7257 u82 82),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4714,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2167 106),Z5504,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3056 127),(R Z6592 u52 52),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,Z4040,(R (R Z7451 u85 85) u118 118),Z300⟩,⟨Z1392,Z4878,Z1392,Z1392⟩,⟨(R (R Z2373 u38 38) u42 42),Z5614,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3238 63),Z6809,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4346,(R (R Z7761 u108 108) u118 118),Z618⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5145,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2570 113),Z5776,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,(R Z6992 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z793 79),Z4523,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,(R Z5271 u84 84),Z1885,Z1885⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R Z6095 u70 70) u118 118),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,⟨Z3635,(R (R Z7132 u74 74) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R (R Z7287 u52 52) u82 82),Z88⟩,⟨Z1282,Z4765,Z1282,Z1282⟩,⟨Z2199,Z5530,Z2199,Z2199⟩,⟨Z3101,(R (R Z6683 u108 108) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z353,Z4152,(R Z7595 u118 118),Z353⟩,⟨Z1424,Z4901,Z1424,Z1424⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5659,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3263 127),Z6855,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,Z4398,(R (R Z7844 u108 108) u118 118),Z669⟩,⟨(R (R Z1734 u38 38) u42 42),Z5181,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z5828,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R (R Z7043 u74 74) u82 82),Z3496,Z3496⟩⟩,⟨⟨Z922,Z4545,Z922,Z922⟩,⟨(R u102 Z1955 102),(R Z5303 u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2932 49),(R (R Z6163 u74 74) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3665,(R Z7169 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R Z7330 u118 118),(R u65 Z130 65)⟩,⟨(R Z1309 u30 30),Z4802,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2265 u12 12) u42 42),Z5561,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z6728 u52 52) u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4206 u84 84),(R Z7647 u108 108),(R u65 Z449 65)⟩,⟨(R u94 Z1483 94),Z5088,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2479 u40 40),Z5714,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3296 127),(R (R Z6891 u70 70) u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4430,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,(R Z5227 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2713 49),Z5866,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3536,(R (R Z7065 u52 52) u74 74),Z3536,Z3536⟩⟩,⟨⟨Z973,Z4584,Z973,Z973⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5429,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2980,(R Z6282 u52 52),Z2980,Z2980⟩,⟨Z3724,(R (R Z7190 u82 82) u85 85),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R (R Z7233 u82 82) u108 108),(R u1 Z18 1)⟩,⟨(R Z1154 u24 24),Z4688,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2102,Z5471,Z2102,Z2102⟩,⟨Z3018,(R Z6549 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z201 1),Z4008,(R Z7422 u85 85),(R u1 Z201 1)⟩,⟨Z1364,Z4854,Z1364,Z1364⟩,⟨Z2342,Z5587,Z2342,Z2342⟩,⟨(R Z3203 u30 30),Z6766,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4250 u84 84),Z7733,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5124,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z5749,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R (R Z6929 u52 52) u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),Z4494,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1845 104),(R Z5254 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2834 127),(R Z6054 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3595,(R Z7106 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7264 u82 82),(R u1 Z36 1)⟩,⟨Z1238,Z4722,Z1238,Z1238⟩,⟨(R (R u106 Z2183 106) u108 108),Z5509,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3063 127),Z6615,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4048,(R (R (R Z7481 u85 85) u108 108) u118 118),(R u15 Z309 15)⟩,⟨Z1396,Z4889,Z1396,Z1396⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5628,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3247 63),Z6817,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4358,(R Z7767 u52 52),(R u15 Z631 15)⟩,⟨(R u88 Z1649 88),Z5151,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2606 49),Z5781,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3456,(R (R Z7004 u70 70) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4533,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5275 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u104 Z2891 104),(R Z6106 u74 74),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3642,(R Z7137 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R (R Z7292 u82 82) u118 118),(R u1 Z92 1)⟩,⟨Z1287,(R Z4771 u84 84),Z1287,Z1287⟩,⟨Z2214,Z5537,Z2214,Z2214⟩,⟨Z3112,(R Z6695 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4170,Z7604,(R (R Z378 u24 24) u40 40)⟩,⟨(R u76 Z1432 76),(R Z5059 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5668,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6871 u52 52),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z682,Z4406,Z682,Z682⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5185,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2684,Z5834,Z2684,Z2684⟩,⟨Z3506,(R (R (R Z7048 u74 74) u82 82) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z934,Z4552,Z934,Z934⟩,⟨Z1989,(R Z5307 u84 84),Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z6195 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3680,(R (R Z7173 u82 82) u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z148,Z3923,(R Z7340 u52 52),Z148⟩,⟨Z1318,Z4815,Z1318,Z1318⟩,⟨Z2300,Z5565,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z6735 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z465,(R Z4212 u84 84),(R Z7655 u108 108),Z465⟩,⟨(R u94 Z1529 94),Z5094,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2510 49),Z5727,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3316,(R (R (R Z6898 u52 52) u70 70) u74 74),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z739 15),Z4446,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1800,(R Z5232 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2743 113),Z5871,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,(R (R Z7070 u74 74) u85 85),Z3543,Z3543⟩⟩,⟨⟨(R (R Z992 u24 24) u52 52),Z4632,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u104 Z2063 104),Z5439,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2988 u42 42),Z6291,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3730,(R (R Z7196 u82 82) u85 85),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R Z7237 u82 82),(R u65 Z22 65)⟩,⟨Z1174,Z4696,Z1174,Z1174⟩,⟨(R Z2108 u42 42),Z5486,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6559 u52 52),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4026,(R (R Z7431 u52 52) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1371,Z4858,Z1371,Z1371⟩,⟨Z2347,Z5602,Z2347,Z2347⟩,⟨(R u94 Z3219 94),(R Z6774 u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u76 Z599 76),Z4318,Z7742,(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5132,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z5762,Z2541,Z2541⟩,⟨Z3378,(R (R Z6968 u52 52) u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),Z4504,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1851 104),(R Z5260 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2846 127),(R Z6071 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,(R Z7112 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R (R Z7270 u82 82) u118 118),(R u1 Z40 1)⟩,⟨Z1248,Z4730,Z1248,Z1248⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5517,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3087,Z6659,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z331 79),Z4130,(R Z7573 u108 108),(R u79 Z331 79)⟩,⟨Z1403,Z4893,Z1403,Z1403⟩,⟨(R u102 Z2383 102),Z5640,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3253 127),Z6828,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4374,(R (R Z7788 u52 52) u108 108),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5155,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z5785,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,(R (R (R Z7028 u52 52) u70 70) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4537,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),(R Z5288 u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6135 u74 74),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3649,(R (R Z7147 u74 74) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R (R Z7304 u52 52) u85 85),(R u65 Z115 65)⟩,⟨Z1292,(R Z4776 u84 84),Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z5541,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6706 u52 52),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z406,Z4178,(R Z7626 u108 108),Z406⟩,⟨Z1447,(R Z5063 u84 84),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5682,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z6880,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4411,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5208 u84 84),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2695 u84 84),Z5854,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3514,(R (R Z7052 u74 74) u82 82),Z3514,Z3514⟩⟩,⟨⟨Z960,Z4572,Z960,Z960⟩,⟨(R Z2001 u40 40),(R Z5311 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z6224 u52 52) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3686,(R Z7179 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z160,Z3978,(R Z7360 u118 118),Z160⟩,⟨Z1341,Z4822,Z1341,Z1341⟩,⟨Z2315,Z5575,Z2315,Z2315⟩,⟨(R u127 Z3165 127),(R (R Z6745 u52 52) u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4216 u84 84),(R Z7664 u52 52),(R (R Z482 u12 12) u42 42)⟩,⟨(R u94 Z1536 94),Z5105,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2524 49),Z5731,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z6905 u70 70) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),Z4454,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1814,(R Z5236 u84 84),Z1814,Z1814⟩,⟨(R Z2775 u22 22),(R Z5959 u74 74),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3566,(R (R (R Z7077 u74 74) u85 85) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z1037,Z4640,Z1037,Z1037⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5450,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u106 Z2994 106),(R Z6335 u85 85),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3737,(R (R Z7201 u82 82) u85 85),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,(R (R Z7222 u82 82) u108 108),(R u1 Z4 1)⟩,⟨(R Z1048 u22 22),Z4674,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2073 104),Z5460,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3006,(R Z6440 u52 52),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z176 76),Z3994,(R Z7393 u118 118),(R u76 Z176 76)⟩,⟨Z1350,Z4834,Z1350,Z1350⟩,⟨Z2326,Z5580,Z2326,Z2326⟩,⟨Z3185,(R Z6754 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z530 15),(R Z4234 u84 84),(R (R Z7679 u52 52) u108 108),(R u15 Z530 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5112,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2529 113),Z5742,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R (R Z6913 u70 70) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),Z4466,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1822,(R Z5245 u84 84),Z1822,Z1822⟩,⟨Z2806,Z6027,Z2806,Z2806⟩,⟨Z3578,(R Z7098 u74 74),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3816,(R (R Z7254 u52 52) u82 82),(R u65 Z27 65)⟩,⟨(R u88 Z1217 88),Z4708,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2116 106),Z5500,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3049 127),Z6567,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4035,(R Z7447 u85 85),(R (R Z271 u22 22) u38 38)⟩,⟨Z1388,Z4866,Z1388,Z1388⟩,⟨Z2364,Z5607,Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R (R Z6790 u52 52) u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4332,(R Z7756 u52 52),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5142,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2550 49),Z5767,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,(R (R Z6979 u52 52) u70 70),Z3399,Z3399⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4516,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z1863 104),(R Z5266 u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2855,(R Z6087 u70 70),Z2855,Z2855⟩,⟨Z3620,(R Z7117 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R (R (R Z7284 u52 52) u82 82) u108 108),(R u1 Z45 1)⟩,⟨Z1265,Z4760,Z1265,Z1265⟩,⟨Z2193,Z5526,Z2193,Z2193⟩,⟨(R Z3096 u52 52),(R (R Z6679 u52 52) u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,Z7591,(R u79 Z344 79)⟩,⟨(R Z1415 u12 12),Z4898,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u102 Z2388 102),Z5655,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3259 127),(R Z6851 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4384,(R Z7812 u52 52),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5170,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z5824,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R (R (R Z7038 u74 74) u82 82) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z888,Z4542,Z888,Z888⟩,⟨Z1923,(R Z5300 u84 84),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R (R Z6158 u52 52) u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3660,(R (R (R Z7164 u52 52) u74 74) u108 108),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7327 u108 108),(R u65 Z127 65)⟩,⟨Z1303,(R Z4782 u84 84),Z1303,Z1303⟩,⟨Z2259,Z5548,Z2259,Z2259⟩,⟨(R u63 Z3125 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4194 u84 84),(R Z7632 u118 118),(R u1 Z426 1)⟩,⟨(R Z1471 u30 30),(R Z5070 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2476 u40 40),Z5711,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3292 127),(R (R Z6885 u70 70) u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4426,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1785,(R Z5222 u84 84),Z1785,Z1785⟩,⟨Z2700,Z5862,Z2700,Z2700⟩,⟨Z3522,(R Z7062 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R Z967 u84 84),Z4579,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2009 104),Z5423,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2972,Z6246,Z2972,Z2972⟩,⟨Z3716,(R (R Z7186 u82 82) u118 118),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R Z7226 u82 82),(R u1 Z9 1)⟩,⟨Z1142,Z4682,Z1142,Z1142⟩,⟨Z2083,Z5467,Z2083,Z2083⟩,⟨(R u106 Z3010 106),Z6539,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z190 u84 84),Z4005,(R Z7411 u85 85),(R Z190 u84 84)⟩,⟨Z1357,Z4849,Z1357,Z1357⟩,⟨Z2338,Z5584,Z2338,Z2338⟩,⟨(R Z3200 u30 30),(R (R Z6762 u82 82) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4240 u84 84),(R Z7683 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1549 94),Z5117,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2533 113),Z5746,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z6920 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),Z4476,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5250 u84 84),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u63 Z2815 63),(R Z6038 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,(R Z7103 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R (R Z7260 u82 82) u108 108),(R u65 Z32 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4716,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2168 106),Z5505,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3057 127),(R Z6595 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4042,(R (R Z7465 u52 52) u85 85),(R u15 Z302 15)⟩,⟨Z1393,Z4879,Z1393,Z1393⟩,⟨(R u106 Z2375 106),Z5615,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3241 63),(R Z6813 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4350,(R Z7762 u108 108),(R u15 Z619 15)⟩,⟨(R u94 Z1645 94),Z5146,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2575 113),Z5778,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z6995 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z794 79),Z4524,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1886,(R Z5272 u84 84),Z1886,Z1886⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6098 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3637,(R (R Z7134 u52 52) u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R Z7289 u82 82),(R u1 Z89 1)⟩,⟨Z1283,Z4766,Z1283,Z1283⟩,⟨Z2203,Z5532,Z2203,Z2203⟩,⟨Z3106,(R Z6687 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z354,Z4158,Z7596,Z354⟩,⟨(R u76 Z1426 76),Z4902,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 Z2393 106),Z5660,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3264,(R Z6858 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z671,Z4400,(R (R Z7847 u52 52) u108 108),Z671⟩,⟨(R Z1735 u38 38),Z5182,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2645,Z5829,Z2645,Z2645⟩,⟨Z3498,(R (R Z7044 u74 74) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z923,Z4546,Z923,Z923⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5304 u84 84),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6166 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3666,(R (R (R Z7170 u52 52) u74 74) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z139,Z3886,Z7331,Z139⟩,⟨(R Z1310 u30 30),Z4811,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5562,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3151 127),(R Z6730 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4209 u84 84),(R Z7649 u52 52),(R u65 Z450 65)⟩,⟨Z1492,Z5090,Z1492,Z1492⟩,⟨(R u104 Z2495 104),Z5715,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3297 127),(R (R Z6892 u70 70) u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4432,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R Z5229 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2718 49),Z5868,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3538,(R (R Z7066 u74 74) u118 118),Z3538,Z3538⟩⟩,⟨⟨Z978,Z4588,Z978,Z978⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5430,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2983,(R Z6283 u52 52),Z2983,Z2983⟩,⟨Z3725,(R (R Z7192 u82 82) u85 85),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7234 u82 82),(R u65 Z19 65)⟩,⟨(R u88 Z1161 88),Z4690,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2104 u42 42),Z5472,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6551 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4012,(R Z7425 u85 85),(R u1 Z213 1)⟩,⟨Z1366,Z4855,Z1366,Z1366⟩,⟨Z2343,Z5596,Z2343,Z2343⟩,⟨(R u94 Z3210 94),Z6767,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4251 u84 84),(R Z7736 u108 108),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5125,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z5750,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R Z6931 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z761 15),Z4498,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1847,(R Z5255 u84 84),Z1847,Z1847⟩,⟨(R u127 Z2837 127),(R Z6062 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3596,(R Z7108 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R Z7266 u82 82),(R u1 Z37 1)⟩,⟨Z1241,Z4724,Z1241,Z1241⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5510,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3068,(R Z6620 u52 52),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z317 15),(R Z4122 u84 84),(R (R Z7483 u52 52) u85 85),(R u15 Z317 15)⟩,⟨Z1398,Z4890,Z1398,Z1398⟩,⟨(R u106 Z2380 106),Z5630,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3248 127),(R Z6824 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4362,(R Z7768 u118 118),(R u15 Z633 15)⟩,⟨Z1659,Z5152,Z1659,Z1659⟩,⟨(R u49 Z2608 49),Z5782,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,(R (R Z7006 u52 52) u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4534,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5276 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2892 88),(R Z6119 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3644,(R (R Z7142 u52 52) u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R Z7294 u85 85),(R u1 Z102 1)⟩,⟨Z1288,(R Z4772 u84 84),Z1288,Z1288⟩,⟨(R Z2236 u108 108),Z5538,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3115,(R (R Z6702 u52 52) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4172,Z7611,(R (R Z379 u24 24) u40 40)⟩,⟨(R u76 Z1436 76),(R Z5060 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5669,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z6875 u52 52) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,Z4408,Z689,Z689⟩,⟨(R u106 Z1752 106),Z5188,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2687,Z5836,Z2687,Z2687⟩,⟨Z3508,(R (R Z7049 u74 74) u82 82),Z3508,Z3508⟩⟩,⟨⟨Z936,Z4560,Z936,Z936⟩,⟨Z1990,(R Z5308 u84 84),Z1990,Z1990⟩,⟨(R u113 Z2952 113),(R Z6203 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3682,(R Z7175 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z153,Z3931,(R Z7341 u118 118),Z153⟩,⟨(R u94 Z1321 94),Z4816,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2303,Z5572,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z6736 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z476,(R Z4213 u84 84),(R Z7657 u52 52),Z476⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5100,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2511 49),Z5728,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R (R Z6900 u70 70) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),Z4448,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z5233 u84 84),Z1808,Z1808⟩,⟨(R (R Z2750 u85 85) u118 118),Z5872,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3553,(R (R Z7072 u74 74) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R (R Z993 u24 24) u52 52),Z4634,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R u104 Z2064 104),Z5441,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2989 u42 42),(R Z6310 u85 85),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3732,(R (R (R Z7197 u82 82) u85 85) u108 108),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7248 u82 82),(R u65 Z23 65)⟩,⟨(R Z1181 u85 85),Z4698,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u106 Z2110 106),Z5487,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3030 63),(R Z6560 u52 52),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z249,Z4030,(R (R Z7432 u85 85) u118 118),Z249⟩,⟨Z1375,Z4862,Z1375,Z1375⟩,⟨Z2348,Z5603,Z2348,Z2348⟩,⟨(R u94 Z3222 94),(R Z6776 u52 52),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u76 Z608 76),Z4322,(R Z7743 u108 108),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5134,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z5763,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z6970 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z768 15),Z4506,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1854,(R Z5262 u84 84),Z1854,Z1854⟩,⟨(R u127 Z2847 127),(R Z6078 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,(R (R Z7113 u74 74) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R Z7271 u82 82),(R u1 Z41 1)⟩,⟨Z1254,(R Z4751 u84 84),Z1254,Z1254⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5518,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R Z3092 u52 52),(R Z6662 u52 52),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z334 79),Z4134,(R Z7575 u52 52),(R u79 Z334 79)⟩,⟨Z1405,Z4894,Z1405,Z1405⟩,⟨Z2384,Z5641,Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z6844,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4377,(R (R Z7789 u108 108) u118 118),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z5786,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R (R Z7031 u52 52) u70 70),Z3465,Z3465⟩⟩,⟨⟨Z878,Z4538,Z878,Z878⟩,⟨(R u102 Z1901 102),(R Z5289 u84 84),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6139 u74 74),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3651,(R (R Z7149 u52 52) u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R Z7306 u85 85),(R u65 Z116 65)⟩,⟨Z1296,(R Z4778 u84 84),Z1296,Z1296⟩,⟨Z2241,Z5543,Z2241,Z2241⟩,⟨(R Z3121 u108 108),(R Z6707 u52 52),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4180,(R Z7627 u52 52),(R u1 Z408 1)⟩,⟨Z1464,(R Z5065 u84 84),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5683,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z6881 u52 52) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4412,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1765,(R Z5210 u84 84),Z1765,Z1765⟩,⟨(R Z2696 u84 84),Z5855,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3515,(R (R Z7053 u74 74) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z961,Z4574,Z961,Z961⟩,⟨(R Z2002 u40 40),(R Z5312 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6231 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3688,(R Z7182 u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3980,Z7361,(R Z162 u12 12)⟩,⟨Z1343,Z4823,Z1343,Z1343⟩,⟨Z2316,Z5576,Z2316,Z2316⟩,⟨(R u127 Z3166 127),(R (R Z6746 u74 74) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4222 u84 84),(R Z7665 u118 118),(R (R Z483 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5107,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2525 113),Z5738,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R (R Z6907 u70 70) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z745 79),Z4456,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1815,(R Z5237 u84 84),Z1815,Z1815⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6018 u52 52),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3572,(R (R (R Z7079 u52 52) u74 74) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z1038,Z4642,Z1038,Z1038⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5452,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u106 Z2997 106),(R (R Z6338 u52 52) u85 85),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3738,(R Z7215 u82 82),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,(R Z7223 u82 82),(R u1 Z5 1)⟩,⟨Z1049,Z4676,Z1049,Z1049⟩,⟨(R u104 Z2074 104),Z5461,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u106 Z3007 106),Z6454,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u76 Z178 76),Z3998,(R (R Z7395 u52 52) u118 118),(R u76 Z178 76)⟩,⟨Z1351,Z4836,Z1351,Z1351⟩,⟨Z2327,Z5581,Z2327,Z2327⟩,⟨Z3188,(R Z6755 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z531 15),(R Z4237 u84 84),(R (R Z7680 u108 108) u118 118),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5113,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2530 113),Z5743,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R (R (R Z6914 u52 52) u70 70) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),Z4468,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1827,(R Z5246 u84 84),Z1827,Z1827⟩,⟨(R u63 Z2808 63),(R (R Z6030 u70 70) u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3579,(R Z7099 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,(R (R Z7255 u82 82) u118 118),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4710,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2121,Z5501,Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R Z6590 u52 52),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4036,(R (R Z7448 u85 85) u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1389,Z4867,Z1389,Z1389⟩,⟨(R (R Z2369 u38 38) u42 42),Z5612,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3235 63),(R Z6792 u85 85),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4338,(R Z7759 u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1629 u30 30),Z5143,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2551 49),Z5774,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R (R Z6980 u70 70) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4521,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1868 u108 108),(R Z5267 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2859,(R (R Z6091 u52 52) u70 70),Z2859,Z2859⟩,⟨Z3632,(R Z7128 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u65 Z65 65)⟩,⟨Z1273,Z4763,Z1273,Z1273⟩,⟨Z2197,Z5528,Z2197,Z2197⟩,⟨(R Z3097 u52 52),(R (R Z6680 u52 52) u108 108),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z346 79),Z4146,(R Z7592 u108 108),(R u79 Z346 79)⟩,⟨Z1416,Z4899,Z1416,Z1416⟩,⟨(R u102 Z2389 102),Z5657,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3260 127),Z6852,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4390,(R (R Z7815 u52 52) u118 118),(R u79 Z659 79)⟩,⟨Z1712,Z5178,Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z5825,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R (R Z7040 u74 74) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R Z889 u22 22),Z4543,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5301 u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2921 49),(R (R Z6159 u52 52) u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3661,(R (R Z7166 u74 74) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,Z7328,(R u65 Z128 65)⟩,⟨Z1304,(R Z4783 u84 84),Z1304,Z1304⟩,⟨(R Z2263 u42 42),Z5549,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3127 63),(R Z6715 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4198 u84 84),Z7643,(R u65 Z446 65)⟩,⟨(R u94 Z1479 94),(R Z5071 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2477,Z5712,Z2477,Z2477⟩,⟨(R u127 Z3293 127),(R (R Z6888 u70 70) u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4427,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1787,(R Z5224 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2706 49),Z5863,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R (R Z7063 u74 74) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z969,Z4580,Z969,Z969⟩,⟨Z2029,Z5426,Z2029,Z2029⟩,⟨Z2976,Z6255,Z2976,Z2976⟩,⟨Z3719,(R Z7187 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7228 u82 82),(R u1 Z12 1)⟩,⟨Z1145,Z4684,Z1145,Z1145⟩,⟨Z2095,Z5468,Z2095,Z2095⟩,⟨(R u106 Z3011 106),Z6546,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z194,Z4006,(R Z7415 u85 85),Z194⟩,⟨Z1361,Z4851,Z1361,Z1361⟩,⟨Z2339,Z5585,Z2339,Z2339⟩,⟨(R Z3201 u30 30),(R Z6763 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4244 u84 84),(R (R Z7685 u52 52) u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1553,Z5122,Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z5747,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z6922 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z757 79),Z4482,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5252 u84 84),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u63 Z2824 63),(R (R Z6043 u70 70) u85 85),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3593,(R (R Z7104 u52 52) u74 74),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R Z7261 u82 82),(R u65 Z34 65)⟩,⟨Z1235,Z4718,Z1235,Z1235⟩,⟨(R u106 Z2170 106),Z5506,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3061 127),Z6599,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4044,(R (R Z7479 u85 85) u108 108),(R u15 Z305 15)⟩,⟨Z1394,Z4881,Z1394,Z1394⟩,⟨(R u102 Z2376 102),Z5616,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3244 63),Z6814,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4354,(R Z7763 u52 52),(R u15 Z621 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5147,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5779,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3452,(R (R Z6996 u70 70) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z811,Z4530,Z811,Z811⟩,⟨(R Z1892 u38 38),(R Z5273 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R Z6099 u70 70),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,⟨Z3639,(R (R Z7135 u74 74) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R (R (R Z7290 u52 52) u82 82) u118 118),(R u1 Z90 1)⟩,⟨Z1285,Z4767,Z1285,Z1285⟩,⟨Z2204,Z5534,Z2204,Z2204⟩,⟨Z3108,(R Z6690 u52 52),Z3108,Z3108⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4160,Z7599,(R (R Z376 u24 24) u40 40)⟩,⟨Z1427,Z4903,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5661,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6860 u52 52),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,Z4402,(R (R Z7849 u52 52) u118 118),Z676⟩,⟨(R Z1736 u42 42),Z5183,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,Z5832,Z2678,Z2678⟩,⟨Z3500,(R (R Z7045 u74 74) u82 82),Z3500,Z3500⟩⟩,⟨⟨Z925,Z4548,Z925,Z925⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z5305 u84 84),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6170 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3668,(R (R Z7171 u52 52) u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,Z3915,Z7333,Z141⟩,⟨(R Z1311 u30 30),Z4813,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2268 u12 12) u42 42),Z5563,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z6731 u74 74) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4210 u84 84),Z7651,(R u65 Z452 65)⟩,⟨(R Z1499 u85 85),Z5091,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u104 Z2500 104),Z5716,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3298 127),(R (R Z6893 u70 70) u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4438,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1796,(R Z5230 u84 84),Z1796,Z1796⟩,⟨(R u49 Z2719 49),Z5869,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R Z7067 u74 74),Z3540,Z3540⟩⟩,⟨⟨Z984,Z4626,Z984,Z984⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5433,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2986 u42 42),(R Z6286 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3726,(R (R Z7193 u82 82) u85 85),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R (R Z7235 u52 52) u82 82),(R u65 Z20 65)⟩,⟨(R u88 Z1162 88),Z4692,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2105 u42 42),Z5482,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3023 63),Z6555,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4018,(R Z7428 u85 85),(R u65 Z233 65)⟩,⟨Z1369,Z4856,Z1369,Z1369⟩,⟨Z2344,Z5598,Z2344,Z2344⟩,⟨(R u94 Z3213 94),Z6769,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4252 u84 84),(R Z7738 u52 52),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5128,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),Z5751,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3375,(R Z6959 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z762 15),Z4500,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1848,(R Z5256 u84 84),Z1848,Z1848⟩,⟨(R u127 Z2840 127),(R Z6063 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,(R Z7109 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R (R Z7267 u82 82) u108 108),(R u1 Z38 1)⟩,⟨Z1242,Z4726,Z1242,Z1242⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5511,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3071,(R Z6623 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R Z4123 u84 84),Z7569,(R u15 Z320 15)⟩,⟨Z1399,Z4891,Z1399,Z1399⟩,⟨(R u106 Z2381 106),Z5638,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3249 127),(R Z6826 u52 52),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4366,(R Z7771 u108 108),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5153,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),Z5783,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R (R Z7013 u52 52) u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4535,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z5286 u84 84),Z1897,Z1897⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6130 u74 74),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3645,(R Z7144 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R Z7295 u85 85),(R u1 Z104 1)⟩,⟨Z1290,(R Z4773 u84 84),Z1290,Z1290⟩,⟨(R Z2237 u108 108),Z5539,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3118 u108 108),(R (R Z6703 u52 52) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u104 Z386 104),Z4174,(R Z7623 u108 108),(R u104 Z386 104)⟩,⟨(R u76 Z1439 76),(R Z5061 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5670,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6877 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4409,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u106 Z1753 106),Z5190,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2690,Z5837,Z2690,Z2690⟩,⟨Z3510,(R (R (R Z7050 u52 52) u74 74) u82 82),Z3510,Z3510⟩⟩,⟨⟨Z941,Z4566,Z941,Z941⟩,⟨(R Z1998 u40 40),(R Z5309 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2953 113),(R Z6219 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3683,(R Z7176 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z154,Z3934,(R Z7357 u108 108),Z154⟩,⟨(R u94 Z1327 94),Z4820,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2304,Z5573,Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R Z6738 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4214 u84 84),Z7661,(R Z480 u12 12)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5102,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2518 49),Z5729,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R (R Z6901 u70 70) u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),Z4450,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1812,(R Z5234 u84 84),Z1812,Z1812⟩,⟨Z2755,Z5915,Z2755,Z2755⟩,⟨Z3557,(R (R Z7073 u74 74) u85 85),Z3557,Z3557⟩⟩,⟨⟨(R (R Z995 u24 24) u52 52),Z4636,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u104 Z2065 104),Z5444,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2990 u42 42),(R Z6311 u85 85),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3733,(R (R (R Z7199 u52 52) u82 82) u85 85),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z7249 u82 82),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4700,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2112 106),Z5495,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3036 63),(R Z6562 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z258,Z4032,(R Z7433 u85 85),Z258⟩,⟨Z1376,Z4863,Z1376,Z1376⟩,⟨Z2351,Z5604,Z2351,Z2351⟩,⟨(R Z3224 u118 118),(R Z6777 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4326,(R Z7745 u52 52),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5135,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z5764,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z6973 u70 70),Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4510,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z1856 104),(R Z5263 u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2849 127),(R Z6079 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,(R Z7114 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3849,(R (R Z7278 u82 82) u108 108),(R u1 Z42 1)⟩,⟨Z1259,Z4754,Z1259,Z1259⟩,⟨Z2189,Z5519,Z2189,Z2189⟩,⟨(R Z3093 u52 52),(R Z6664 u52 52),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z340 79),Z4136,(R Z7576 u118 118),(R u79 Z340 79)⟩,⟨Z1407,Z4895,Z1407,Z1407⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5648,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3256 127),(R Z6845 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4378,(R Z7790 u108 108),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5166,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z5787,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R (R (R Z7034 u52 52) u70 70) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z879,Z4539,Z879,Z879⟩,⟨(R u102 Z1905 102),(R Z5290 u84 84),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,(R Z6147 u74 74),Z2912,Z2912⟩,⟨Z3652,(R Z7151 u74 74),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,Z7320,(R u65 Z117 65)⟩,⟨Z1297,(R Z4779 u84 84),Z1297,Z1297⟩,⟨Z2247,Z5545,Z2247,Z2247⟩,⟨(R Z3122 u108 108),(R Z6708 u52 52),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4182,Z7629,(R u1 Z414 1)⟩,⟨Z1465,(R Z5067 u84 84),Z1465,Z1465⟩,⟨Z2454,Z5700,Z2454,Z2454⟩,⟨(R u63 Z3273 63),(R Z6882 u52 52),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4418,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1770,(R Z5211 u84 84),Z1770,Z1770⟩,⟨(R Z2697 u84 84),Z5857,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3517,(R Z7055 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R Z964 u84 84),Z4576,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2004 104),Z5418,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,(R Z6234 u85 85),Z2965,Z2965⟩,⟨Z3697,(R (R Z7183 u82 82) u108 108),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3982 u84 84),(R Z7367 u52 52),(R Z165 u12 12)⟩,⟨Z1344,Z4824,Z1344,Z1344⟩,⟨Z2318,Z5577,Z2318,Z2318⟩,⟨Z3175,(R Z6747 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R Z484 u42 42),(R Z4224 u84 84),Z7666,(R Z484 u42 42)⟩,⟨(R u94 Z1538 94),Z5109,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2526 113),Z5739,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R Z6908 u70 70) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),Z4458,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,(R Z5241 u84 84),Z1817,Z1817⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6019 u52 52),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3574,(R (R Z7081 u74 74) u85 85),Z3574,Z3574⟩⟩,⟨⟨(R Z1044 u22 22),Z4643,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5454,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u106 Z3003 106),(R (R Z6340 u52 52) u85 85),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3739,(R Z7217 u82 82),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R (R Z7224 u52 52) u82 82),(R u1 Z7 1)⟩,⟨Z1129,Z4678,Z1129,Z1129⟩,⟨(R u104 Z2076 104),Z5462,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u106 Z3008 106),Z6455,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u76 Z182 76),Z4000,(R Z7396 u52 52),(R u76 Z182 76)⟩,⟨Z1355,Z4838,Z1355,Z1355⟩,⟨Z2329,Z5582,Z2329,Z2329⟩,⟨Z3194,(R (R Z6759 u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4238 u84 84),(R Z7681 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5114,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2531 113),Z5744,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3342,(R (R Z6916 u70 70) u82 82),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z751 79),Z4470,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,(R Z5247 u84 84),Z1833,Z1833⟩,⟨(R u63 Z2811 63),(R (R Z6031 u70 70) u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3585,(R Z7101 u74 74),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7256 u82 82),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4712,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2135,Z5503,Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R Z6591 u52 52),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4038,(R (R Z7450 u52 52) u85 85),(R (R Z273 u22 22) u38 38)⟩,⟨Z1390,Z4877,Z1390,Z1390⟩,⟨(R (R Z2370 u38 38) u42 42),Z5613,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3237 63),Z6808,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4340,(R (R Z7760 u52 52) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5144,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2569 113),Z5775,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,(R Z6981 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4522,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1871,(R Z5269 u84 84),Z1871,Z1871⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z6092 u52 52) u70 70),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3633,(R Z7131 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),Z3861,(R (R Z7286 u82 82) u108 108),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z1274,Z4764,Z1274,Z1274⟩,⟨Z2198,Z5529,Z2198,Z2198⟩,⟨Z3099,(R (R Z6681 u108 108) u118 118),Z3099,Z3099⟩⟩,⟨⟨Z349,Z4148,(R Z7594 u52 52),Z349⟩,⟨(R u76 Z1423 76),Z4900,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5658,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3261 127),(R Z6853 u52 52),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4392,(R (R Z7843 u52 52) u108 108),(R u79 Z660 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5179,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z5827,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R (R Z7041 u74 74) u82 82),Z3495,Z3495⟩⟩,⟨⟨Z917,Z4544,Z917,Z917⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5302 u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2927 49),(R (R Z6160 u52 52) u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3663,(R (R Z7167 u52 52) u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R Z7329 u52 52),(R u65 Z129 65)⟩,⟨Z1308,Z4799,Z1308,Z1308⟩,⟨(R (R Z2264 u12 12) u42 42),Z5550,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3128 63),(R Z6721 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4202 u84 84),Z7646,(R u65 Z447 65)⟩,⟨(R u94 Z1480 94),(R Z5072 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2478 u40 40),Z5713,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3295 127),(R (R Z6889 u70 70) u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4428,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1788,(R Z5225 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2707 49),Z5864,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,(R Z7064 u74 74),Z3525,Z3525⟩⟩,⟨⟨Z972,Z4582,Z972,Z972⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5427,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2978,Z6270,Z2978,Z2978⟩,⟨Z3721,(R (R Z7189 u82 82) u85 85),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R Z7232 u82 82),(R u1 Z16 1)⟩,⟨(R Z1153 u24 24),Z4686,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2096,Z5469,Z2096,Z2096⟩,⟨Z3013,Z6547,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z200 1),Z4007,(R (R Z7420 u52 52) u85 85),(R u1 Z200 1)⟩,⟨Z1363,Z4853,Z1363,Z1363⟩,⟨Z2341,Z5586,Z2341,Z2341⟩,⟨(R Z3202 u30 30),(R Z6764 u85 85),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4246 u84 84),(R Z7686 u52 52),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5123,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z5748,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z6928 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z758,Z4492,Z758,Z758⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5253 u84 84),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u63 Z2826 63),(R Z6050 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3594,(R (R Z7105 u74 74) u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R (R Z7262 u52 52) u82 82),Z35⟩,⟨Z1236,Z4720,Z1236,Z1236⟩,⟨(R u106 Z2179 106),Z5508,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3062 127),Z6607,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4046,(R (R (R Z7480 u52 52) u85 85) u108 108),(R u15 Z308 15)⟩,⟨Z1395,Z4882,Z1395,Z1395⟩,⟨Z2378,Z5627,Z2378,Z2378⟩,⟨(R u63 Z3245 63),(R Z6815 u52 52),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4356,(R (R Z7766 u52 52) u118 118),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5149,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2594,Z5780,Z2594,Z2594⟩,⟨Z3455,(R (R Z6998 u52 52) u70 70),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4532,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5274 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R Z6103 u74 74) u82 82),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,⟨Z3641,(R Z7136 u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R (R Z7291 u52 52) u82 82),(R u1 Z91 1)⟩,⟨Z1286,(R Z4770 u84 84),Z1286,Z1286⟩,⟨Z2212,Z5536,Z2212,Z2212⟩,⟨Z3110,(R Z6692 u52 52),Z3110,Z3110⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4168,(R Z7600 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨(R u76 Z1430 76),(R Z5058 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5667,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6869 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z680,Z4404,(R (R Z7852 u52 52) u118 118),Z680⟩,⟨(R (R Z1737 u38 38) u42 42),Z5184,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2681,Z5833,Z2681,Z2681⟩,⟨Z3505,(R (R Z7047 u74 74) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z926,Z4550,Z926,Z926⟩,⟨Z1977,(R Z5306 u84 84),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6194 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3670,(R (R Z7172 u74 74) u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z147,Z3918,(R Z7338 u108 108),Z147⟩,⟨(R u94 Z1315 94),Z4814,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2295,Z5564,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z6733 u74 74) u85 85),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4211 u84 84),Z7652,(R Z455 u74 74)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5092,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2503 u108 108),Z5726,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3300 127),(R (R Z6895 u70 70) u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4440,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1799,(R Z5231 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2738 113),Z5870,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R (R Z7069 u74 74) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R Z991 u24 24),Z4630,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u104 Z2061 104),Z5438,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2987,Z6290,Z2987,Z2987⟩,⟨Z3729,(R (R Z7194 u82 82) u85 85),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R (R Z7236 u82 82) u118 118),(R u65 Z21 65)⟩,⟨(R u88 Z1165 88),Z4694,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2107 u42 42),Z5484,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6558 u52 52),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4020,(R (R Z7429 u85 85) u108 108),(R u65 Z238 65)⟩,⟨Z1370,Z4857,Z1370,Z1370⟩,⟨Z2345,Z5600,Z2345,Z2345⟩,⟨(R u94 Z3216 94),Z6770,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z557 79),Z4314,Z7740,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5130,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z5752,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3376,(R Z6961 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z766 15),Z4502,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1850 104),(R Z5258 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2841 127),(R Z6067 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3614,(R Z7110 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R (R Z7269 u52 52) u82 82),(R u1 Z39 1)⟩,⟨Z1247,Z4728,Z1247,Z1247⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5513,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3081,Z6627,Z3081,Z3081⟩⟩,⟨⟨(R u79 Z328 79),(R Z4124 u84 84),Z7572,(R u79 Z328 79)⟩,⟨Z1401,Z4892,Z1401,Z1401⟩,⟨(R u102 Z2382 102),Z5639,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),(R Z6827 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4370,(R Z7787 u108 108),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5154,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z5784,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R (R Z7027 u70 70) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4536,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),(R Z5287 u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u88 Z2903 88),(R Z6131 u74 74),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3647,(R Z7146 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z113,Z3875,(R Z7297 u85 85),Z113⟩,⟨Z1291,(R Z4774 u84 84),Z1291,Z1291⟩,⟨(R Z2238 u108 108),Z5540,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3119,(R (R Z6704 u52 52) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4176,(R (R Z7624 u52 52) u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1442 u84 84),(R Z5062 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5671,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6878 u52 52),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4410,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5192,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2694,Z5853,Z2694,Z2694⟩,⟨Z3512,(R (R (R Z7051 u74 74) u82 82) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z943,Z4568,Z943,Z943⟩,⟨(R Z1999 u40 40),(R Z5310 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z6222 u52 52) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3684,(R Z7178 u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z157,Z3963,(R Z7359 u52 52),Z157⟩,⟨(R (R Z1338 u74 74) u82 82),Z4821,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2312,Z5574,Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R (R Z6743 u74 74) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4215 u84 84),(R Z7662 u108 108),(R (R Z481 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5104,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2521 49),Z5730,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3319,(R (R Z6904 u70 70) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z743 79),Z4452,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1813,(R Z5235 u84 84),Z1813,Z1813⟩,⟨Z2764,(R Z5955 u70 70),Z2764,Z2764⟩,⟨Z3561,(R (R Z7076 u74 74) u85 85),Z3561,Z3561⟩⟩,⟨⟨(R (R Z996 u24 24) u52 52),Z4638,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5449,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2991 u42 42),(R Z6319 u85 85),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3735,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R Z7251 u82 82),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4703,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2113 106),Z5496,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3037 63),(R Z6563 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4033,(R Z7444 u85 85),(R Z268 u22 22)⟩,⟨Z1381,Z4864,Z1381,Z1381⟩,⟨Z2352,Z5605,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z6780 u85 85),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4328,(R Z7746 u118 118),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1606,Z5138,Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z5765,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R Z6976 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z786 79),Z4513,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1857 104),(R Z5264 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2850 127),(R (R Z6081 u70 70) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,(R (R Z7115 u52 52) u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7279 u82 82),(R u1 Z43 1)⟩,⟨Z1260,Z4757,Z1260,Z1260⟩,⟨Z2191,Z5520,Z2191,Z2191⟩,⟨Z3094,(R Z6667 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z341 79),Z4138,Z7577,(R u79 Z341 79)⟩,⟨Z1409,Z4896,Z1409,Z1409⟩,⟨(R u106 Z2386 106),Z5649,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3257 127),(R Z6846 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4379,(R Z7791 u52 52),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z5788,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R (R Z7035 u52 52) u70 70),Z3488,Z3488⟩⟩,⟨⟨(R Z885 u22 22),Z4540,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u102 Z1906 102),(R Z5291 u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2914 49),(R (R Z6151 u74 74) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3654,(R (R Z7158 u74 74) u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,Z7322,(R u65 Z118 65)⟩,⟨Z1298,(R Z4780 u84 84),Z1298,Z1298⟩,⟨Z2248,Z5546,Z2248,Z2248⟩,⟨(R Z3123 u108 108),(R Z6711 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4186,(R (R Z7630 u52 52) u118 118),(R u1 Z415 1)⟩,⟨(R Z1468 u30 30),(R Z5068 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2467,Z5703,Z2467,Z2467⟩,⟨(R u63 Z3274 63),(R Z6883 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4420,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1782,(R Z5218 u84 84),Z1782,Z1782⟩,⟨(R Z2698 u84 84),Z5859,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3519,(R Z7056 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R Z965 u84 84),Z4577,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2006 104),Z5419,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2966,Z6242,Z2966,Z2966⟩,⟨Z3701,(R Z7184 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z3984 u84 84),(R (R Z7389 u52 52) u108 108),(R Z167 u12 12)⟩,⟨Z1345,Z4825,Z1345,Z1345⟩,⟨Z2319,Z5578,Z2319,Z2319⟩,⟨Z3177,(R Z6748 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4230 u84 84),(R Z7675 u52 52),(R (R Z485 u12 12) u42 42)⟩,⟨(R u94 Z1539 94),Z5110,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u113 Z2527 113),Z5740,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R (R Z6911 u70 70) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),Z4460,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,(R Z5243 u84 84),Z1818,Z1818⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6020 u52 52),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3575,(R Z7095 u74 74),Z3575,Z3575⟩⟩,⟨⟨(R Z1045 u22 22),Z4646,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5458,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3004,Z6410,Z3004,Z3004⟩,⟨Z3742,(R Z7218 u82 82),Z3742,Z3742⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33545 ok33545)
