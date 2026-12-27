import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def s14860 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12818202660) (lf 90117) (lf 90117)) (node (lf 57729259970569) (lf 909834881834975268) (lf 57729259970569) (lf 57729259970569)) (lf 3227907) (lf 138549404860528)) (node (node (lf 1224996691971768328) (lf 1062957277017636932) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 15034163400) (lf 972892981386952772) (lf 15034163400) (lf 15034163400)) (lf 3506497) (lf 981894675969933336)) (node (node (lf 778267) (lf 4026941448) (lf 778267) (lf 778267)) (lf 1925351) (lf 3359103) (lf 900822184887844922)) (node (node (lf 65424633258007) (lf 108856349065236) (lf 65424633258007) (lf 65424633258007)) (lf 16913416420) (lf 13086752814) (lf 14496292872))) (node (node (node (lf 2483200005) (lf 6980100132) (lf 2483200005) (lf 2483200005)) (node (lf 1941707) (lf 14496366628) (lf 1941707) (lf 1941707)) (lf 3522833) (lf 1008892084880637968)) (node (node (lf 14429642899) (lf 111057654505546) (lf 14429642899) (lf 14429642899)) (node (lf 68725987057755) (lf 129756868477032) (lf 68725987057755) (lf 68725987057755)) (lf 3293515) (lf 837755300651417628)) (node (node (lf 4362346525) (lf 1062958370958917640) (lf 4362346525) (lf 4362346525)) (lf 7986815079) (lf 107212852920336) (lf 123152819290176)) (node (node (lf 35738222026781) (lf 111055640952852) (lf 35738222026781) (lf 35738222026781)) (lf 8389615707) (lf 13086752822) (lf 891789698409218060))) (node (node (node (lf 9740205143286557491204) (lf 105014769369130) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12322920488879339913230) (lf 972885283060613162) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3195173) (lf 119852807749648)) (node (node (lf 10537361547) (lf 129755190755432) (lf 10537361547) (lf 10537361547)) (lf 139103322218653) (lf 3539297) (lf 1008892085954936860)) (node (node (lf 160531180961796) (lf 909804095509004300) (lf 160531180961796) (lf 160531180961796)) (lf 15906726091) (lf 10939727888) (lf 1135017065582559304)) (node (node (lf 11806492703664705601568) (lf 111057654333460) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 14020102025499227553852) (lf 107214866939962) (lf 12818104340))) (node (node (node (lf 1206980094371930122) (lf 111057050353724) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1089988771729391762) (lf 118760812396604) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3457327) (lf 102258474074136)) (node (node (lf 51131384569877) (lf 108856348934152) (lf 51131384569877) (lf 51131384569877)) (lf 12987084341976450695200) (lf 3441009) (lf 123151745286190)) (node (node (lf 1400973) (lf 7305793435686459179020) (lf 1400973) (lf 1400973)) (lf 131407344877774) (lf 89620667023388) (lf 129755190755423)) (node (node (lf 1026930679425286276) (lf 882798990016725028) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8658067577) (lf 981894683016511560) (lf 122609103093780)))) (node (node (node (node (lf 1204357) (lf 108864469516324) (lf 1204357) (lf 1204357)) (node (lf 14564270277) (lf 107759119400996) (lf 14564270277) (lf 14564270277)) (lf 3211529) (lf 102258473893904)) (node (node (lf 3422773267) (lf 990900776048754758) (lf 3422773267) (lf 3422773267)) (node (lf 104576584825608357357895706) (lf 1062968272469459012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195205) (lf 123152819290136)) (node (node (lf 1319067) (lf 14496006152) (lf 1319067) (lf 1319067)) (lf 8929278100447367282850) (lf 3539327) (lf 900822187572265018)) (node (node (lf 33539064487979) (lf 6979616788) (lf 33539064487979) (lf 33539064487979)) (lf 8121147447) (lf 117658683621422) (lf 129749620613128))) (node (node (node (lf 13154484357) (lf 129757338239012) (lf 13154484357) (lf 13154484357)) (node (lf 14832722061) (lf 129749620686884) (lf 14832722061) (lf 14832722061)) (lf 3424537) (lf 102258474074128)) (node (node (lf 1261025489527685140) (lf 990907373118521426) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 68725718605853) (lf 3490127) (lf 85769423683612)) (node (node (lf 6509830169) (lf 990907372917112840) (lf 6509830169) (lf 6509830169)) (lf 6912794663) (lf 13086670864) (lf 138546787582016)) (node (node (lf 1423172670715281436) (lf 129749620326420) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 8255266875) (lf 123158389325878) (lf 945832893937762316))) (node (node (node (lf 2885787659) (lf 990896932791222314) (lf 2885787659) (lf 2885787659)) (node (lf 15101190345) (lf 118758665158698) (lf 15101190345) (lf 15101190345)) (lf 3326245) (lf 109958679560208)) (node (node (lf 14698111123) (lf 76968364179464) (lf 14698111123) (lf 14698111123)) (lf 794719) (lf 3309923) (lf 102258474139694)) (node (node (lf 1315106069256880132) (lf 76968364376076) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 68727060930667) (lf 10939121688) (lf 8265123247394833252438)) (node (node (lf 581699) (lf 14496366612) (lf 581699) (lf 581699)) (lf 1056887) (lf 113262784528448) (lf 12818202644))) (node (node (node (lf 1155205) (lf 120952655151164) (lf 1155205) (lf 1155205)) (node (lf 6241804309) (lf 129756868476988) (lf 6241804309) (lf 6241804309)) (lf 3227955) (lf 123151745138712)) (node (node (lf 85837127663781805736280076) (lf 120952453234696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 15101272225) (lf 3539313) (lf 927851479636181038)) (node (node (lf 25841409253391) (lf 882782499758440460) (lf 25841409253391) (lf 25841409253391)) (lf 1657395039200723052) (lf 89620667170844) (lf 6375505928)) (node (node (lf 98531217785703672605851654) (lf 107756703334436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8658034801) (lf 109964249989192) (lf 14497079316)))) (node (node (node (node (lf 7158066364012550996100) (lf 115461539381284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12175328513094792527882) (lf 108858631045156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3244301) (lf 123151744958480)) (node (node (lf 15944596496403) (lf 945866985240674378) (lf 15944596496403) (lf 15944596496403)) (node (lf 120410684874907) (lf 118760544206918) (lf 120410684874907) (lf 120410684874907)) (lf 3162439) (lf 85766202310684)) (node (node (lf 1269911) (lf 909834881834975240) (lf 1269911) (lf 1269911)) (lf 7047258149) (lf 117660831105059) (lf 1135009369001230394)) (node (node (lf 67623924949035) (lf 111055640772628) (lf 67623924949035) (lf 67623924949035)) (lf 16577781975) (lf 123156241842222) (lf 122604941901836))) (node (node (node (lf 4764803079) (lf 107764957872166) (lf 4764803079) (lf 4764803079)) (node (lf 1941725) (lf 111055640952870) (lf 1941725) (lf 1941725)) (lf 3391773) (lf 8053440528)) (node (node (lf 1269787) (lf 122610312216668) (lf 1269787) (lf 1269787)) (lf 8389369885) (lf 3490139) (lf 8265042150715703230492)) (node (node (lf 15100813469) (lf 14496366600) (lf 15100813469) (lf 15100813469)) (lf 13282196226605860044900) (lf 13086752784) (lf 927851481917931592)) (node (node (lf 1564735) (lf 118760409694228) (lf 1564735) (lf 1564735)) (lf 16980598971) (lf 102265520652346) (lf 990868890211549196))) (node (node (node (lf 11476770955) (lf 111063492804658) (lf 11476770955) (lf 11476770955)) (node (lf 6107619411) (lf 118760409694258) (lf 6107619411) (lf 6107619411)) (lf 3309863) (lf 119854821228560)) (node (node (lf 1286173) (lf 909804095508938760) (lf 1286173) (lf 1286173)) (lf 1843423) (lf 3309929) (lf 7516635182)) (node (node (lf 10847144912192639614982) (lf 118756651335692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1639378441600868458) (lf 13086752792) (lf 105012756471820)) (node (node (lf 1630403) (lf 129749620686868) (lf 1630403) (lf 1630403)) (lf 974959) (lf 123158389325888) (lf 107756703440916))) (node (node (node (lf 3154239499) (lf 891820484734795844) (lf 3154239499) (lf 3154239499)) (node (lf 119311441748167) (lf 7453376426261984362564) (lf 119311441748167) (lf 119311441748167)) (lf 3178813) (lf 102258876825624)) (node (node (lf 990879889489084556) (lf 4026826760) (lf 990879889489084556) (lf 990879889489084556)) (lf 942181) (lf 3449251) (lf 8053981230)) (node (node (lf 11142328850567594852366) (lf 990910674673303564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 8255332403) (lf 981891931620196380) (lf 12818104328)) (node (node (lf 7896134315035445444742) (lf 108856349261860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8657969217) (lf 1008926176385433690) (lf 122610311200788)))) (node (node (node (node (lf 4630585349) (lf 120959097602084) (lf 4630585349) (lf 4630585349)) (node (lf 129207314800843) (lf 1062960569982205988) (lf 129207314800843) (lf 129207314800843)) (lf 3408145) (lf 85764994203664)) (node (node (lf 1237015) (lf 118760812568650) (lf 1237015) (lf 1237015)) (node (lf 9224371956933029609626) (lf 1062968272872112202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342663) (lf 837755296893321244)) (node (node (lf 1564815) (lf 107759119400968) (lf 1564815) (lf 1564815)) (lf 1941733) (lf 2349006864) (lf 109958679560256)) (node (node (lf 104466155389082) (lf 118758664650772) (lf 104466155389082) (lf 104466155389082)) (lf 1693423836756623464) (lf 13087211566) (lf 105012756103180))) (node (node (node (lf 13745036271623) (lf 14497079334) (lf 13745036271623) (lf 13745036271623)) (node (lf 14832672909) (lf 93462515302442) (lf 14832672909) (lf 14832672909)) (lf 3473695) (lf 981886979388424208)) (node (node (lf 3959644179) (lf 120959097700444) (lf 3959644179) (lf 3959644179)) (lf 16980353243) (lf 3440993) (lf 927827293198991388)) (node (node (lf 319523) (lf 129749620686856) (lf 319523) (lf 319523)) (lf 7315742795) (lf 123156241842192) (lf 1008916275210747976)) (node (node (lf 516143) (lf 945864778902454292) (lf 516143) (lf 516143)) (lf 2072701) (lf 1008908582051905594) (lf 1062926485121916940))) (node (node (node (lf 7453250302387237781643) (lf 107756703440956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 120410953375891) (lf 118760409694268) (lf 120410953375891) (lf 120410953375891)) (lf 3244331) (lf 900805692213133336)) (node (node (lf 18143888187405) (lf 1062926485121237000) (lf 18143888187405) (lf 18143888187405)) (lf 1843297) (lf 3342701) (lf 900822184887795758)) (node (node (lf 10994736881380318601250) (lf 882782497342455820) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 7584211023) (lf 123158389325848) (lf 12818571302)) (node (node (lf 6778593349) (lf 14495825956) (lf 6778593349) (lf 6778593349)) (lf 2105535) (lf 13087211584) (lf 108858027065364))) (node (node (node (lf 9346855575561) (lf 118760409915460) (lf 9346855575561) (lf 9346855575561)) (node (lf 123709622509769) (lf 972888583340376132) (lf 123709622509769) (lf 123709622509769)) (lf 3375425) (lf 123151745286168)) (node (node (lf 270351) (lf 120952453365768) (lf 270351) (lf 270351)) (lf 106994141370981130044981282) (lf 3219847) (lf 7516717110)) (node (node (lf 11289668611578869858322) (lf 8707854071681992327180) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1990867) (lf 107212853674012) (lf 107758515421192)) (node (node (lf 1646665) (lf 120952453562404) (lf 1646665) (lf 1646665)) (lf 3162371) (lf 123158389456992) (lf 129749620613140))))) (node (node (node (node (node (lf 155659) (lf 12818284580) (lf 155659) (lf 155659)) (node (lf 13490512069) (lf 945863679390810148) (lf 13490512069) (lf 13490512069)) (lf 3293443) (lf 138551552344184)) (node (node (lf 1204243) (lf 1062957271447494724) (lf 1204243) (lf 1204243)) (node (lf 1794139) (lf 945863680867319876) (lf 1794139) (lf 1794139)) (lf 3522881) (lf 109958679560216)) (node (node (lf 188431) (lf 120952453480456) (lf 188431) (lf 188431)) (lf 1990887) (lf 3383707) (lf 1008908577555349562)) (node (node (lf 11437512784544503578646) (lf 115454224138260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2023543) (lf 109962102112302) (lf 120952655151112))) (node (node (node (lf 4630683653) (lf 129749620351012) (lf 4630683653) (lf 4630683653)) (node (lf 1663117) (lf 129756868476964) (lf 1663117) (lf 1663117)) (lf 3195157) (lf 85769423388688)) (node (node (lf 14429642887) (lf 1062960575552520266) (lf 14429642887) (lf 14429642887)) (node (lf 53332555816989) (lf 1062970465587101788) (lf 53332555816989) (lf 53332555816989)) (lf 3342667) (lf 900805692213428252)) (node (node (lf 6509830173) (lf 118760812396552) (lf 6509830173) (lf 6509830173)) (lf 7047274567) (lf 10939121680) (lf 123153356161088)) (node (node (lf 68723839311931) (lf 14496006164) (lf 68723839311931) (lf 68723839311931)) (lf 8389615675) (lf 109964249595958) (lf 909832137485139980))) (node (node (node (lf 1138699) (lf 105014769451050) (lf 1138699) (lf 1138699)) (node (lf 13893198023) (lf 8117450191423830261802) (lf 13893198023) (lf 13893198023)) (lf 3227941) (lf 123151745286160)) (node (node (lf 12550643867) (lf 129749620686943) (lf 12550643867) (lf 12550643867)) (lf 16980353181) (lf 3162467) (lf 9298167905236374257692)) (node (node (lf 160535408844834) (lf 118756651204620) (lf 160535408844834) (lf 160535408844834)) (lf 15906726059) (lf 13087211536) (lf 1135017065582624840)) (node (node (lf 1441222253865320480) (lf 990907372917112852) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 14020102025499227422780) (lf 109962102112320) (lf 14965587988))) (node (node (node (lf 1206980094170578948) (lf 14497079356) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1089990970752647314) (lf 111057654333500) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3506479) (lf 4295344152)) (node (node (lf 51131384569869) (lf 111055640625160) (lf 51131384569869) (lf 51131384569869)) (lf 1585337444088922144) (lf 3457393) (lf 7516717102)) (node (node (lf 1941675) (lf 7453367388276404027404) (lf 1941675) (lf 1941675)) (lf 62129856946281) (lf 89620667088924) (lf 105012755791880)) (node (node (lf 1630279) (lf 909820588183601188) (lf 1630279) (lf 1630279)) (lf 8658067569) (lf 1008916278633300040) (lf 115461539381268)))) (node (node (node (node (lf 1138823) (lf 108858027065380) (lf 1138823) (lf 1138823)) (node (lf 118760746303684) (lf 1062957271447273508) (lf 118760746303684) (lf 118760746303684)) (lf 3293449) (lf 4295163920)) (node (node (lf 5570453523) (lf 108858631249990) (lf 5570453523) (lf 5570453523)) (node (lf 104576584825607806998102042) (lf 990899677141106756) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227973) (lf 138546787516440)) (node (node (lf 1319063) (lf 120952453562376) (lf 1319063) (lf 1319063)) (lf 1876069) (lf 10939293712) (lf 9298059835337991585850)) (node (node (lf 67624059232307) (lf 129749620129812) (lf 67624059232307) (lf 67624059232307)) (lf 7986896983) (lf 117660831105070) (lf 129757338238984))) (node (node (node (lf 1105927) (lf 105014769303590) (lf 1105927) (lf 1105927)) (node (lf 1810629) (lf 93462515236902) (lf 1810629) (lf 1810629)) (lf 3490073) (lf 4295344144)) (node (node (lf 1261021641035644936) (lf 1062964968028889170) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8389402717) (lf 3539279) (lf 85769960554524)) (node (node (lf 4362346513) (lf 115455700910088) (lf 4362346513) (lf 4362346513)) (lf 66528037642343) (lf 102265520603152) (lf 7896134315027861192776)) (node (node (lf 1423205656265465914) (lf 891820483057057812) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 8255135803) (lf 10939662390) (lf 118760074739724))) (node (node (node (lf 5033271307) (lf 105014769811498) (lf 5033271307) (lf 5033271307)) (node (lf 1843401) (lf 107756703416370) (lf 1843401) (lf 1843401)) (lf 3162407) (lf 109959216431120)) (node (node (lf 14698111115) (lf 76969840574472) (lf 14698111115) (lf 14698111115)) (lf 778331) (lf 3342691) (lf 4295409710)) (node (node (lf 30239724199943) (lf 76969840771084) (lf 30239724199943) (lf 30239724199943)) (lf 68727060930661) (lf 13086670872) (lf 123153356292192)) (node (node (lf 614467) (lf 129756868476948) (lf 614467) (lf 614467)) (lf 1056863) (lf 119857706909760) (lf 12818284564))) (node (node (node (lf 1286285) (lf 12818645052) (lf 1286285) (lf 1286285)) (node (lf 5570600981) (lf 120953259130940) (lf 5570600981) (lf 5570600981)) (lf 3424567) (lf 8053440536)) (node (node (lf 87971467575436) (lf 6979485704) (lf 87971467575436) (lf 87971467575436)) (lf 9445746397716005191840) (lf 3252619) (lf 109959216431150)) (node (node (lf 61026049810471) (lf 8707745985290935238668) (lf 61026049810471) (lf 61026049810471)) (lf 1657395039200723048) (lf 85766403784732) (lf 14965440520)) (node (node (lf 98531217821732469624815622) (lf 120952453480484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8658034785) (lf 113260637323342) (lf 14496292884)))) (node (node (node (node (lf 872488965) (lf 115455096930340) (lf 872488965) (lf 872488965)) (node (lf 12175328519691862294538) (lf 1062958370958917668) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3293453) (lf 7516389392)) (node (node (lf 1677893651) (lf 945866978798223434) (lf 1677893651) (lf 1677893651)) (node (lf 9224371956933029675210) (lf 990900776652734534) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211591) (lf 85769960407068)) (node (node (lf 1564827) (lf 945863679390810120) (lf 1564827) (lf 1564827)) (lf 7315693637) (lf 119859854393379) (lf 927851479636181056)) (node (node (lf 67623924883483) (lf 120952453382164) (lf 67623924883483) (lf 67623924883483)) (lf 1693423836756623464) (lf 123158389325870) (lf 105012755988492))) (node (node (node (lf 4765048839) (lf 108864469516326) (lf 4765048839) (lf 4765048839)) (node (lf 1810573) (lf 129749620326438) (lf 1810573) (lf 1810573)) (lf 3490077) (lf 109955995058192)) (node (node (lf 1946378259) (lf 14967046248) (lf 1946378259) (lf 1946378259)) (lf 15101305051) (lf 3318163) (lf 900805694897848348)) (node (node (lf 15033704604) (lf 129756868476936) (lf 15033704604) (lf 15033704604)) (lf 13282160193960349040712) (lf 109964249595920) (lf 8265105225299742343240)) (node (node (lf 532543) (lf 990899676335603732) (lf 532543) (lf 532543)) (lf 16846315739) (lf 107214866481210) (lf 105012756545548))) (node (node (node (lf 11476787339) (lf 14497079346) (lf 11476787339) (lf 11476787339)) (node (lf 7718264915) (lf 990899676335603762) (lf 7718264915) (lf 7718264915)) (lf 3326247) (lf 123153356161040)) (node (node (lf 15944730714125) (lf 118756651139080) (lf 15944730714125) (lf 15944730714125)) (lf 1827035) (lf 3342697) (lf 8053506094)) (node (node (lf 1400875) (lf 76972793561100) (lf 1400875) (lf 1400875)) (lf 1639378441399517284) (lf 109964249595928) (lf 14965792788)) (node (node (lf 1663171) (lf 4026843172) (lf 1663171) (lf 1663171)) (lf 909407) (lf 10939662400) (lf 107764957872148))) (node (node (node (lf 3154239495) (lf 909834889686761540) (lf 3154239495) (lf 3154239495)) (node (lf 118211661586583) (lf 972886384317087812) (lf 118211661586583) (lf 118211661586583)) (lf 3244349) (lf 102262634922008)) (node (node (lf 120956816408716) (lf 107756703219720) (lf 120956816408716) (lf 120956816408716)) (lf 876647) (lf 3506553) (lf 138546787581998)) (node (node (lf 11142328850567594819598) (lf 118756651892748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7718199347) (lf 1008895937198424092) (lf 105014769303560)) (node (node (lf 8486430125394151096454) (lf 111055640952868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8657838145) (lf 119859854573658) (lf 12818645012)))) (node (node (node (node (lf 1409392645) (lf 120952655151140) (lf 1409392645) (lf 1409392645)) (node (lf 8634058124478159274122) (lf 118761349333028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3440913) (lf 837755296490422288)) (node (node (lf 3691192343) (lf 990902981514461258) (lf 3691192343) (lf 3691192343)) (node (lf 9224371956382669815962) (lf 990907373722501202) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443) (lf 7379535384781250838556)) (node (node (lf 8191210140627507527822) (lf 1062957271447273480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1876165) (lf 10938941456) (lf 109959216431168)) (node (node (lf 137451705688234) (lf 4026941460) (lf 137451705688234) (lf 137451705688234)) (lf 206716776947816) (lf 138549404860462) (lf 105012756185100))) (node (node (node (lf 40133852274697) (lf 120959097602086) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062970471896088716) (lf 882798990016872490) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 3490079) (lf 102262634922000)) (node (node (lf 3959644171) (lf 120953259155548) (lf 3959644171) (lf 3959644171)) (lf 14832853149) (lf 3473761) (lf 8265105201110486532124)) (node (node (lf 352291) (lf 76968230027276) (lf 352291) (lf 352291)) (lf 7315742763) (lf 123158389325840) (lf 1008916275747618888)) (node (node (lf 1564859) (lf 990900775847247892) (lf 1564859) (lf 1564859)) (lf 68727732019261) (lf 1008913531397734458) (lf 12818087956))) (node (node (node (lf 1155085) (lf 107764957872188) (lf 1155085) (lf 1155085)) (node (lf 133605092909203) (lf 990899676335603772) (lf 133605092909203) (lf 133605092909203)) (lf 3309867) (lf 85769423388696)) (node (node (lf 33537319477269) (lf 2416082952) (lf 33537319477269) (lf 33537319477269)) (lf 1585337444088922204) (lf 3285391) (lf 1008908577555300398)) (node (node (lf 10994736874783047434250) (lf 118756651532300) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 7584210991) (lf 10939662360) (lf 107764958093380)) (node (node (lf 11953940559313576148996) (lf 6979633188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2056439) (lf 138549404860480) (lf 122608834625556))) (node (node (node (lf 1224988445433233416) (lf 122610043617348) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 123159866687688) (lf 8117477227315245695044) (lf 123159866687688) (lf 123159866687688)) (lf 3408193) (lf 7516717080)) (node (node (lf 778273) (lf 6979616776) (lf 778273) (lf 778273)) (lf 1892581) (lf 3391869) (lf 8053588022)) (node (node (lf 11289920815357025861650) (lf 3355738132) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16577880275) (lf 13086670894) (lf 108858027065352)) (node (node (lf 57729259987013) (lf 6979813412) (lf 57729259987013) (lf 57729259987013)) (lf 3187075) (lf 123158389522528) (lf 129757338238996))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107764957872164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 119310502125765) (lf 118760409694244) (lf 119310502125765) (lf 119310502125765)) (lf 3318163) (lf 85763786211344)) (node (node (lf 1543675923) (lf 1062972120760156228) (lf 1543675923) (lf 1543675923)) (node (lf 51133398278219) (lf 990910678431400004) (lf 51133398278219) (lf 51133398278219)) (lf 3547567) (lf 1135017065582231576)) (node (node (lf 778255) (lf 107756703416328) (lf 778255) (lf 778255)) (lf 1990891) (lf 3473791) (lf 102262098100282)) (node (node (lf 11437512784544503480342) (lf 14495809556) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 8121147495) (lf 109964249595950) (lf 12818645000))) (node (node (node (lf 4630814725) (lf 129755190755364) (lf 4630814725) (lf 4630814725)) (node (lf 14832722117) (lf 120953259130916) (lf 14832722117) (lf 14832722117)) (lf 3277077) (lf 85769960259600)) (node (node (lf 13745439023113) (lf 118761350226002) (lf 13745439023113) (lf 13745439023113)) (lf 8389369947) (lf 3359055) (lf 927827290380304412)) (node (node (lf 2214797329) (lf 111057654333448) (lf 2214797329) (lf 2214797329)) (lf 7047274535) (lf 13086605328) (lf 1135030259721961536)) (node (node (lf 68723570860061) (lf 120952453562388) (lf 68723570860061) (lf 68723570860061)) (lf 8255332443) (lf 113262784528438) (lf 909804096918732812))) (node (node (node (lf 1006739467) (lf 882810541734133802) (lf 1006739467) (lf 1006739467)) (node (lf 1695945) (lf 882798992432857130) (lf 1695945) (lf 1695945)) (lf 3260709) (lf 8053587984)) (node (node (lf 14698127515) (lf 76967156219912) (lf 14698127515) (lf 14698127515)) (lf 1135030266232520860) (lf 3195235) (lf 1134992876326748188)) (node (node (lf 1315106069256880132) (lf 990868890009632780) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 15772246187) (lf 138549404860432) (lf 8265105228598277226574)) (node (node (lf 1597507) (lf 115455700910100) (lf 1597507) (lf 1597507)) (lf 16980484317) (lf 109964249595968) (lf 105014769303572))) (node (node (node (lf 1206980094371930116) (lf 14496292924) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929206034056095482002) (lf 120960775323708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3522863) (lf 109955994992664)) (node (node (lf 85835946946058649289785356) (lf 115454224007176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 15101305049) (lf 3482023) (lf 8053588014)) (node (node (lf 1941645) (lf 972885281047347212) (lf 1941645) (lf 1941645)) (lf 70926084186217) (lf 107212853133340) (lf 76972189384712)) (node (node (lf 98531217821735768226848834) (lf 93465468026916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8658067553) (lf 109962102440008) (lf 115455096930324)))) (node (node (node (node (lf 1204359) (lf 111063492804644) (lf 1204359) (lf 1204359)) (node (lf 12175328519692063694914) (lf 118760543928356) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3326217) (lf 113254932348944)) (node (node (lf 14161207443) (lf 1062958370959122502) (lf 14161207443) (lf 14161207443)) (node (lf 121510733439179) (lf 1062957271447568452) (lf 121510733439179) (lf 121510733439179)) (lf 3293509) (lf 138546787581976)) (node (node (lf 1564833) (lf 6979813384) (lf 1564833) (lf 1564833)) (lf 7315726437) (lf 89620667195420) (lf 9298167921729048674362)) (node (node (lf 33539064422427) (lf 4026843156) (lf 33539064422427) (lf 33539064422427)) (lf 7986896951) (lf 119857706909742) (lf 105012755857420))) (node (node (node (lf 1543577607) (lf 12818202662) (lf 1543577607) (lf 1543577607)) (node (lf 1941701) (lf 4026941478) (lf 1941701) (lf 1941701)) (lf 3522841) (lf 119852807602192)) (node (node (lf 1261025489527685128) (lf 120960776134748) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 6510321693) (lf 3359067) (lf 7600959364060951412764)) (node (node (lf 6509830161) (lf 1062964968028782600) (lf 6509830161) (lf 6509830161)) (lf 66528037642341) (lf 107214866432016) (lf 8043708267617806041160)) (node (node (lf 1423205656064114716) (lf 909834881834975252) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 16980599019) (lf 13087146038) (lf 118756651819020))) (node (node (node (lf 2885902347) (lf 12818284594) (lf 2885902347) (lf 2885902347)) (node (lf 15034073288) (lf 6979813426) (lf 15034073288) (lf 15034073288)) (lf 3211559) (lf 1135017065582231568)) (node (node (lf 14698373275) (lf 882782497342062600) (lf 14698373275) (lf 14698373275)) (lf 778327) (lf 3178857) (lf 119852807667758)) (node (node (lf 56628540203047) (lf 882782497342259212) (lf 56628540203047) (lf 56628540203047)) (lf 13429788193594314408036) (lf 107214866432024) (lf 1135030259722092640)) (node (node (lf 680003) (lf 120953259130900) (lf 680003) (lf 680003)) (lf 1007727) (lf 119859854393408) (lf 6375833620))) (node (node (node (lf 3154255887) (lf 129755190755388) (lf 3154255887) (lf 3154255887)) (node (lf 6241689621) (lf 1062970465587003452) (lf 6241689621) (lf 6241689621)) (lf 3522871) (lf 102258474139672)) (node (node (lf 990879889489084556) (lf 129749619998728) (lf 990879889489084556) (lf 990879889489084556)) (lf 843877) (lf 3375481) (lf 119854821228590)) (node (node (lf 61026049810447) (lf 891789699013197836) (lf 61026049810447) (lf 61026049810447)) (lf 1990771) (lf 107212853215260) (lf 12818087944)) (node (node (lf 127008023109831) (lf 129749620244516) (lf 127008023109831) (lf 127008023109831)) (lf 8658034753) (lf 113262784806990) (lf 120959097602068)))) (node (node (node (node (lf 1409359877) (lf 14497079332) (lf 1409359877) (lf 1409359877)) (node (lf 99740291233317385788735498) (lf 118760812396580) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3326221) (lf 8053260304)) (node (node (lf 1946361877) (lf 118760812396607) (lf 1946361877) (lf 1946361877)) (node (lf 8191345281055680184474) (lf 1062958370959196230) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227975) (lf 837755296490635292)) (node (node (lf 1826971) (lf 118760409694216) (lf 1826971) (lf 1826971)) (lf 7315693605) (lf 10939662403) (lf 981894675969933376)) (node (node (lf 94905178124558541550665754) (lf 93462515236884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 206716776947830) (lf 10939662382) (lf 105012756004876))) (node (node (node (lf 13355835527) (lf 111063492804646) (lf 13355835527) (lf 13355835527)) (node (lf 1941645) (lf 118760409694246) (lf 1941645) (lf 1941645)) (lf 3359007) (lf 119852807667728)) (node (node (lf 3959660571) (lf 129756869156972) (lf 3959660571) (lf 3959660571)) (lf 139103322218715) (lf 3375457) (lf 9298059818845317169180)) (node (node (lf 1335331) (lf 120953259130888) (lf 1335331) (lf 1335331)) (lf 13282196222757368004680) (lf 113262784528400) (lf 8265123239698251857992)) (node (node (lf 516155) (lf 107759119400980) (lf 516155) (lf 516155)) (lf 16846250203) (lf 900827140340645946) (lf 76972794044428))) (node (node (node (lf 13624369291) (lf 120959097602098) (lf 13624369291) (lf 13624369291)) (node (lf 63227757748243) (lf 107759119401010) (lf 63227757748243) (lf 63227757748243)) (lf 3162411) (lf 837755296490422296)) (node (node (lf 33537051025429) (lf 990868890009567240) (lf 33537051025429) (lf 33537051025429)) (lf 1827031) (lf 3178861) (lf 138546787041326)) (node (node (lf 58827831894059) (lf 1062926485121433612) (lf 58827831894059) (lf 58827831894059)) (lf 1639378441600868452) (lf 113262784528408) (lf 12818571284)) (node (node (lf 1728707) (lf 107756703236132) (lf 1728707) (lf 1728707)) (lf 115457138689183988937637950) (lf 13087146048) (lf 107758515421204))) (node (node (node (lf 5301985295) (lf 909834883244310596) (lf 5301985295) (lf 5301985295)) (node (lf 9076798002144061472918) (lf 8117459212916736180292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277117) (lf 1135009369000722456)) (node (node (lf 120957017759884) (lf 108856349065224) (lf 120957017759884) (lf 120957017759884)) (lf 942183) (lf 3539321) (lf 109955995140150)) (node (node (lf 32439284424723) (lf 1062968268711362572) (lf 32439284424723) (lf 32439284424723)) (lf 2023667) (lf 1008913529384468508) (lf 12818284552)) (node (node (lf 8486466154191170060422) (lf 115454224334884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17249050849) (lf 119859854639194) (lf 6980100116)))) (node (node (node (node (lf 2483134469) (lf 6979837988) (lf 2483134469) (lf 2483134469)) (node (lf 1663173) (lf 990907372917112868) (lf 1663173) (lf 1663173)) (lf 3457297) (lf 85766202163216)) (node (node (lf 5838675991) (lf 990902975072010314) (lf 5838675991) (lf 5838675991)) (node (lf 1810525) (lf 1062964968028962898) (lf 1810525) (lf 1810525)) (lf 3195211) (lf 8264979100320919928860)) (node (node (lf 2214830105) (lf 118760543928328) (lf 2214830105) (lf 2214830105)) (lf 1892455) (lf 4496490512) (lf 1135017065582231616)) (node (node (lf 137451705688218) (lf 107756703334420) (lf 137451705688218) (lf 137451705688218)) (lf 2056315) (lf 107214866432054) (lf 882810539720867852))) (node (node (node (lf 9739988966106397196292) (lf 12818645030) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1695823) (lf 93465468174378) (lf 1695823) (lf 1695823)) (lf 3522847) (lf 1135009369000722448)) (node (node (lf 6107389979) (lf 1062970471157170268) (lf 6107389979) (lf 6107389979)) (lf 16980386013) (lf 3490145) (lf 8265123215508996046876)) (node (node (lf 417827) (lf 76969840640012) (lf 417827) (lf 417827)) (lf 8255266891) (lf 10939662352) (lf 9298167929425630068808)) (node (node (lf 1441222253865320508) (lf 108858631045140) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 70926889492541) (lf 102265521045562) (lf 6375637012))) (node (node (node (lf 9887580933094851559428) (lf 107758515421244) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089990970954113218) (lf 107759119401020) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3359023) (lf 85769960259608)) (node (node (lf 33537050976269) (lf 4026695688) (lf 33537050976269) (lf 33537050976269)) (lf 1585320401457348640) (lf 3375473) (lf 102262634922030)) (node (node (lf 10994736881380117200906) (lf 76972793757708) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 7449960495) (lf 13087146008) (lf 120959097626716)) (node (node (lf 15369576645) (lf 129749620146212) (lf 15369576645) (lf 15369576645)) (lf 2056383) (lf 138551552344128) (lf 111063492804628))) (node (node (node (lf 1224996691971784716) (lf 990899676537126980) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 15034163414) (lf 909834883848290372) (lf 15034163414) (lf 15034163414)) (lf 3440961) (lf 8053587992)) (node (node (lf 221207) (lf 129749620129800) (lf 221207) (lf 221207)) (lf 1925349) (lf 3416479) (lf 138546787123254)) (node (node (lf 30239992635415) (lf 4026826772) (lf 30239992635415) (lf 30239992635415)) (lf 16846315731) (lf 102265520603182) (lf 111063492804616)) (node (node (lf 40136939708425) (lf 129749620326436) (lf 40136939708425) (lf 40136939708425)) (lf 3195139) (lf 10939727984) (lf 12818104356))))) (node (node (node (node (node (lf 1138821) (lf 107758515421220) (lf 1138821) (lf 1138821)) (node (lf 14564270279) (lf 990899676335603748) (lf 14564270279) (lf 14564270279)) (lf 3350935) (lf 3087204368)) (node (node (lf 3422724115) (lf 909835982755938374) (lf 3422724115) (lf 3422724115)) (node (lf 104576584825608357357961242) (lf 118760409989188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178821) (lf 1008919572671741976)) (node (node (lf 86441664369572614215221262) (lf 111055640952840) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1990851) (lf 3506559) (lf 102262634971194)) (node (node (lf 1531963) (lf 120952453365780) (lf 1531963) (lf 1531963)) (lf 8121147479) (lf 113262784528430) (lf 6980100104))) (node (node (node (lf 13221601413) (lf 129749620613156) (lf 13221601413) (lf 13221601413)) (node (lf 13624713357) (lf 1062970465587003428) (lf 13624713357) (lf 13624713357)) (lf 3293461) (lf 1134992876326060048)) (node (node (lf 18143619751945) (lf 122610043732050) (lf 18143619751945) (lf 18143619751945)) (lf 6241869853) (lf 3457359) (lf 1008892084880932892)) (node (node (lf 4362346521) (lf 1062960569982205960) (lf 4362346521) (lf 4362346521)) (lf 7986798631) (lf 10939187216) (lf 138546787516480)) (node (node (lf 68723839311901) (lf 6979813396) (lf 68723839311901) (lf 68723839311901)) (lf 8255332411) (lf 119859854393398) (lf 945860934504169484))) (node (node (node (lf 1812045835) (lf 118760074985514) (lf 1812045835) (lf 1812045835)) (node (lf 1843407) (lf 8707746001783609655338) (lf 1843407) (lf 1843407)) (lf 3309861) (lf 138546787123216)) (node (node (lf 12550627475) (lf 76968229961736) (lf 12550627475) (lf 12550627475)) (lf 1826911) (lf 3228003) (lf 1134992876326813724)) (node (node (lf 1315106069256880132) (lf 1062926485121302540) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1941613) (lf 107212852920344) (lf 8265123242996786741326)) (node (node (lf 565315) (lf 120960775323668) (lf 565315) (lf 565315)) (lf 1153060609606910172) (lf 113260637044800) (lf 122606955347988))) (node (node (node (lf 1155211) (lf 120959097602108) (lf 1155211) (lf 1155211)) (node (lf 6241804357) (lf 14496366652) (lf 6241804357) (lf 6241804357)) (lf 3162419) (lf 113254932529176)) (node (node (lf 85837127663781805736280084) (lf 14495678472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17248821465) (lf 3506545) (lf 138546787123246)) (node (node (lf 15839084684) (lf 8117450174931155845132) (lf 15839084684) (lf 15839084684)) (lf 13577380161132323242088) (lf 837759151358033948) (lf 12817956872)) (node (node (lf 98530627489893313900199942) (lf 4026941476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8658067521) (lf 109964249923656) (lf 122609640030228)))) (node (node (node (node (lf 1204363) (lf 111057050353700) (lf 1204363) (lf 1204363)) (node (lf 12175256455500754599946) (lf 990900775847247908) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3178765) (lf 119852807421968)) (node (node (lf 14161240211) (lf 1062972120894373958) (lf 14161240211) (lf 14161240211)) (node (lf 121510733439131) (lf 8117513257211776352326) (lf 121510733439131) (lf 121510733439131)) (lf 3342661) (lf 85765531222044)) (node (node (lf 1826977) (lf 129749620326408) (lf 1826977) (lf 1826977)) (lf 7047258181) (lf 13086752803) (lf 1135009369001164858)) (node (node (lf 32439015923739) (lf 107756703236116) (lf 32439015923739) (lf 32439015923739)) (lf 16577880279) (lf 119859854393390) (lf 76972189450252))) (node (node (node (lf 2617319431) (lf 12818284582) (lf 2617319431) (lf 2617319431)) (node (lf 1613965) (lf 107756703416358) (lf 1613965) (lf 1613965)) (lf 3277083) (lf 7516569616)) (node (node (lf 1261025489527668744) (lf 120960775348316) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68725987057693) (lf 3391835) (lf 8043681221830785957916)) (node (node (lf 6510092321) (lf 120960775323656) (lf 6510092321) (lf 6510092321)) (lf 66528037642313) (lf 10939269136) (lf 8265069196502723313736)) (node (node (lf 1423205656265465884) (lf 945863679390810132) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 16980599003) (lf 13087211574) (lf 990896930777956364))) (node (node (node (lf 5033517067) (lf 107764957872178) (lf 5033517067) (lf 5033517067)) (node (lf 1728595) (lf 129749620326450) (lf 1728595) (lf 1728595)) (lf 3227943) (lf 119854284357648)) (node (node (lf 8043618171440365453450) (lf 891789696731021320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 778319) (lf 3211625) (lf 123151745204270)) (node (node (lf 10847144907794593103878) (lf 891789696731217932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1639371844329750628) (lf 10939269144) (lf 138546787582064)) (node (node (lf 1614019) (lf 1062970465587003412) (lf 1614019) (lf 1614019)) (lf 1007711) (lf 123156241842240) (lf 14965768212))) (node (node (node (lf 5301739535) (lf 129749620613180) (lf 5301739535) (lf 5301739535)) (node (lf 1761367) (lf 129749620686908) (lf 1761367) (lf 1761367)) (lf 3359035) (lf 4295409688)) (node (node (lf 120957017759898) (lf 2550431752) (lf 120957017759898) (lf 120957017759898)) (lf 876645) (lf 3424633) (lf 123153356161070)) (node (node (lf 11142328850567594852390) (lf 972888579582279692) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 7986896947) (lf 900827138327379996) (lf 6375637000)) (node (node (lf 8486466157489772093634) (lf 107756703416356) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8657969249) (lf 113262784872526) (lf 120952655151124)))) (node (node (node (node (lf 2483101701) (lf 14496292900) (lf 2483101701) (lf 2483101701)) (node (lf 14698537163) (lf 111057654333476) (lf 14698537163) (lf 14698537163)) (lf 3375377) (lf 138546786795536)) (node (node (lf 10182728842672787832836) (lf 118760813355082) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224371956933029675162) (lf 118760812642378) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293511) (lf 85766202376220)) (node (node (lf 1564823) (lf 990899676335603720) (lf 1564823) (lf 1564823)) (lf 6778560549) (lf 13087211555) (lf 1008916274136809536)) (node (node (lf 94905178124558541550600218) (lf 882798990016725012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 206716307161192) (lf 10939727918) (lf 860280996711710732))) (node (node (node (lf 13355901063) (lf 115461539381286) (lf 13355901063) (lf 13355901063)) (node (lf 15906611397) (lf 1062957271447273510) (lf 15906611397) (lf 15906611397)) (lf 3440927) (lf 102258876825616)) (node (node (lf 6107144219) (lf 129756868477023) (lf 6107144219) (lf 6107144219)) (lf 123709890977949) (lf 3408225) (lf 8265069172313467502620)) (node (node (lf 303139) (lf 1062970465587003400) (lf 303139) (lf 303139)) (lf 1925227) (lf 119859854393360) (lf 981894677446475848)) (node (node (lf 516151) (lf 1062957271447273492) (lf 516151) (lf 516151)) (lf 16846119099) (lf 981891933633462330) (lf 1062954524816015372))) (node (node (node (lf 13624500363) (lf 12818645042) (lf 13624500363) (lf 13624500363)) (node (lf 63228026183699) (lf 1062957271447273522) (lf 63228026183699) (lf 63228026183699)) (lf 3195179) (lf 85766202163224)) (node (node (lf 51131384569883) (lf 76972793364488) (lf 51131384569883) (lf 51131384569883)) (lf 1827023) (lf 3244397) (lf 102258876825646)) (node (node (lf 10994520702000933650442) (lf 76972793577484) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 2072813) (lf 119859854393368) (lf 12818571300)) (node (node (lf 1613893) (lf 108856349081636) (lf 1613893) (lf 1613893)) (lf 2105591) (lf 10939727936) (lf 122608700391444))) (node (node (node (lf 113259295359110) (lf 945863680263340100) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076798001593970114710) (lf 8707755023276515573828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935) (lf 109955995140120)) (node (node (lf 270359) (lf 14495809544) (lf 270359) (lf 270359)) (lf 942187) (lf 3187075) (lf 123151745286198)) (node (node (lf 63225878470707) (lf 990868890815528972) (lf 63225878470707) (lf 63225878470707)) (lf 2056435) (lf 89620667564060) (lf 107764957872136)) (node (node (lf 8486466157489704943750) (lf 14496006180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17249042656) (lf 123156241973344) (lf 129755190755348)))) (node (node (node (node (lf 4630618117) (lf 12818645028) (lf 4630618117) (lf 4630618117)) (node (lf 1810635) (lf 120960775323684) (lf 1810635) (lf 1810635)) (lf 3490065) (lf 900805692213133328)) (node (node (lf 3691175955) (lf 111063493050442) (lf 3691175955) (lf 3691175955)) (node (lf 6510321755) (lf 120960775422044) (lf 6510321755) (lf 6510321755)) (lf 3244363) (lf 837755300114546716)) (node (node (lf 2214830097) (lf 990900775847247880) (lf 2214830097) (lf 2214830097)) (lf 7449944167) (lf 89620666875920) (lf 113257751363648)) (node (node (lf 1126004372998013082) (lf 107756703416340) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 8389615731) (lf 10939269174) (lf 882782499154460684))) (node (node (node (lf 9740205138888510980100) (lf 129755190755366) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12322920488879339945998) (lf 7453367404769078444074) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3178789) (lf 109955995140112)) (node (node (lf 85232590957988797898440714) (lf 1062970465587028060) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 15101304989) (lf 3514795) (lf 9298140883638609985564)) (node (node (lf 1400995) (lf 882782497342128140) (lf 1400995) (lf 1400995)) (lf 7181262891) (lf 13087146000) (lf 109959216758856)) (node (node (lf 11806492703664705601568) (lf 118760812396564) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 68726792364093) (lf 107214866874426) (lf 14965571604))) (node (node (node (lf 1206973497100812292) (lf 111063492804668) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 981902380672499858) (lf 1062957271447273532) (lf 981902380672499858) (lf 981902380672499858)) (lf 3440943) (lf 1134992876326060056)) (node (node (lf 51129237020685) (lf 107756703088648) (lf 51129237020685) (lf 51129237020685)) (lf 12987084341976450695200) (lf 3408241) (lf 109955995140142)) (node (node (lf 1053944578863022218) (lf 1062926485121630220) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 7449731119) (lf 13087211544) (lf 12818645087)) (node (node (lf 13490495621) (lf 93462515236900) (lf 13490495621) (lf 13490495621)) (lf 9445859000902036996286) (lf 927851487487967304) (lf 111057050353684))) (node (node (node (lf 1224996691971784712) (lf 107759119622212) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 14564376776) (lf 8707773037675025088580) (lf 14564376776) (lf 14564376776)) (lf 3473729) (lf 138546787123224)) (node (node (lf 221199) (lf 93462515236872) (lf 221199) (lf 221199)) (lf 1876163) (lf 3539325) (lf 1135017065582231606)) (node (node (lf 65424633258023) (lf 107756703219732) (lf 65424633258023) (lf 65424633258023)) (lf 2072819) (lf 10939269166) (lf 111057050353672)) (node (node (lf 57729259986953) (lf 891820483057057828) (lf 57729259986953) (lf 57729259986953)) (lf 3219847) (lf 13087211632) (lf 105014769303588))))))
set_option maxRecDepth 524288 in
private def p14860 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3a60e080e9164b10cc2404b23813602b21edcaa5086d0f5e1eb83db078d2c860af8166963f0d7c11f4b1d86be05c258dc33516330ffc2204b178902042417144a1894210e258ac3af056a0f1a55fc3f9157d2c4e0d381be962301b403e4b0f855e0f9457a44cb8636078223dc4cb08f52c3601d807e8a0f141c1b44b0b86b62bfe1f88afe961311242474b0780ea090214dc3b705352c1625b84cb07852c0e0368b0183822b4c03e4aff95be13a41b44afd86b208fa57dc31515e62be656583528863048c2184af7819a0edc14c4adf82422b661f881c095a7107c2404acf87e60702218c2e1086203a2561c10908c514261d7829889d3120c27445078a060b8a282caf50a07042427344f789ee01fa20bc4a5082d1406004826089fb001421c44fb820e131227bc42109d113ae037807e883b06ec20e41db861a076a272c1c71585101e09c840689c7005c56742df87d60b7a128c2cb04a11236027848c897f06e456f41bf836606fa259c1c715b112c61658ad2828f04dc0a34179827a05e20a0c1370281070e0d981c282e306e40b84159827605620aec13b02b9056e09d815a842b072c10a41e5839207920f5c1c903d506160db818482a304e40a8414f8272053a0b9c1b902e508460e5821082df06e40b741578276055a0bdc13d02f506f60d981bc890b071c0ed41e78392079a0f4c1c903d10a261658288847f0b3c11f4435890a10d2241c485090511b6242846c88cb1214232442d890a10b2210c4850841041e25f8106886712fc21944a9897e12a223bc4bf0961107e25f841e885712fc215444988ee112220ac4770829103623b840c800b12cc00244138966104a26dc4e509c5129e27284a688c3139423044cb89fa13ea257c4fd095d130e28184c28807140c20144ad8a0612b2252c503094911be281846e817f136c05f447589b611d224fc4eb093d11ce2758472882313ac208443d89ee10f21fcc4f707f10f5628283d4899314241ea44c58a0e0f52261c50107a90be626282f8887b130c17c443b89960be221cc4c905f1041e21d8106886f10e40834435887a041a217c437020d100e21a8106817f10bc05f400588060012200c40100090ff61fe800487f30fe40024195836a06520cbc1b5032d0a2e165828a850f0b2c1434241859e0902107c1cb041d084e0e58212841b072c1064af585920b7a16dc2c905b50b7616482dc95e304bc5784aed83762bb250ec1bb14390b8609682e081eb0fcc07a4459867e1162579c31502912b460e48ad085270b4c149421b83a6086a12ec1d504b9066e0dd819a833306ec0cc426583aa099212fc1d504bd07d60e881f484ef0b5413b427585aa09d20afc13f02bd07ce0e881f283df07440f741f183a207c2131c1d504c50bae16882ea85370b4c14d429785a60a5a14ac2d305290a66169829895c3075457044f1815212e4214c4f1085111ae278846a95e30b241f982de95df04840d080b501cd2b8e0978ae284a302f41d58251050d2bb61d8819a940f260c501897f04d2281a171c2c905c52bae16a82d104f52ba654389c904da2a7a573c4b909df13c42774ae58592048c15682de921b243446b80dd11d523165728ae701c2038c4624ae791d2037446a4ae591ba232c06f890a95c70b241f982df097a07020cec1bb03392b8616982d504b928761d8819c930728744c18267130d2876136826b143909860ea826089a30104268840b8966102a56fc06d02e5101e193836f02fe0be40a884070995067e0dd819e955f030c0784a91827601240ae44c7898e2a1c0ff8a72898f08040fe8a90891b072c19f8aaf08b111760dd83770335116609d804f02b9113e259848c884f12cc213441d825a0fbc164835b037201b40c384b50976140c272843508ba140420e84e315ba05cc03e807f06d20dac0a98325005e0124009833b061a057422d8459096613ac20184c7089e001417c8151013e0e3408383d501620e740cf4add86b606e4036817089bf0da427d84fd09bd06fe1f381be85c30b241f782e083ef074416b82d503ed119e27b8466830706dc0c14adb8812122207ac1b301e92b6600c81da95af11e456ac50308b910c625b84fd08612ad655a84a495a702dc14444bd8902042625f84bc81eb04bc0e140f381e6042407a4ac785f22b1c1a941478622051a568c329006607aa567c145159b00fc27cc441081313e42044acb89ae110a564c3fb090d2b1e26a84f70985050e09b8142829304dc00e8148958b0cec1a74ac383b60d4c560c48b09af13ac26b4405891a10142238144957f10fc0a2449b893613dc2434abd893613dc21f441980fe13ec27e8418884b111426d8424881f126c27b840e95770e641aac42b097e13ca1a8c35505de0d42229c33906a5101e20384529573114424bc4b3092d2ade1ea836b0a022ad628184dc892313dc24d43fb87f612424f1c33b0672278a22ac4f708a92ace1df8352899f0cec19c8a3e87ff0ffc267449387fe124a558c247050107860e781e0955f0844250845a955b0d4c24d84f709a9113627c844c894310142504457889a13e422b4aab87d20e52225c4f7089511a62348aa989d61162553c4bb154b139420e40a38142028c00841c18366070248ec1fb040224720a2c137028924ee5528aa70026005c49d4aa7954a236c00e88c4954b005400d8021118d) (ReplayFast.packedGroup 6 0x21c0e381890f2e1e8c06d826b04da1e9c3d7837910621edc22981a30d2202fc34b40db83121e8c3cb8087038e03840d281a10f5e114c3db83c50dfa1b9c05fc17702de04e40dd814d029610ec1fc83370086057a056c051015a1f4c010884f0eb605944408315028a10fc223844508861154233842709ae2c6c044c475010e05bc0d88189067602fc0bd817902b205741de83bb06de05f40b58169009a13143398107023a022205fc08702de06c40c4833b02b205740bd81ab035a05e41a6816b02d201341b7837107e2036c0be84fa815b02b43e4826d04662152056c025062e051422184d7088a11d421f846708aa112405680bf02c21f1205fc189017e05640ab82f70353000c0bd40bf8312071c0b287f7067602fc0ae800302f102fe0b7814d02fe05f40b4816b03121d5409c81b10676057421d804d06e202fc1a681ab035a0fc409084fa817f062422c87dd017e06a41f3816f029a05fc0be816902d6062422c87dd0eaa04e40dd81b106760efc1dd815d08761fb4262804d06e611dc08387e3051604ac1468638817f0ac411487ec8113062423a81a9024e0f9c0e1848108f2041c2618089009a0e8405f40ad804a0c5c0a2844107fe110c26b844508ea111c213843f08ce11540b781bb0362021c136845b031205e422c817b02fa05fc17b82f506da05640ae8169009a123427a866d077a19cc04a81a9024e070c23e8481085213bc08380ad072a1d7c10083348ce706ec04b81a70ce119b60d680950ce913d61dc8352891b13d4246838089eb0c6445e8229114512361dc81ad012a036c339875d078a1d8222dc16104da08cc42440d5890613d2028c8050f261eec4018801021a044c02880d101de205406a83b916ca1b2441283130046021c0e3816f02720624336838105f608a4406804f08b2123422d823d089e0014242802b006607e40f988088d930c641c0866d86f209ac40840d5810e0354412834306320f143ff838103120db40d6817b08ce11c206ac0d5066e0cec5ae40d58626008c33640518046200c135826d1022206440a837901aa1ffc1a18051104a0cdc17e831307020ee4336c4e503f22d6a06ac16f0376062406a86950d321a840bf83ed072a13d42418655024e070a06ac18902de06ec04a80db01aa19b436486d70dba05fc3abc3ed072a13d424181c28cdb1d5c0b781bb02d219b4339c16f037606c40be8107090219c43398b6787da070a5b2c7ff00a22d8e17e830507012d8619d835296bb01443ff4b4b8896053a58dc161108901460dd8050868706ec1a180509613012c142821286170c2c26c48739612051a41fc04b042120f618a8017028920b619d8339109620b444f47a38f2e20b43d1483b86460cca41cc0210f821d9a41bc37904c115ae1df856a906b021c40048338092012c422882d10e5027604e8b3b06ab0d54054483186320f141c0482f80620102198cb1906610146028815e880b1014242482d837620ae1a2805702bd1ff619f82108f83005c00a87ba8f2b0c4458d81468ee30b3c03a810687fb124c1fe4759800a111a2b5c315028a2b2c229416f82de1f02185c44902890bc61a784d90892050a0f2cb2501cd06be02584470826018a0c5c32303c905be0d78b5d0ffa00840b7818b087e111c2338427012e0c2c417882d0342069c0bd82f106da2d8c1c0430b86160c6c41e88310ad608043b8456b8316111c22787fd004212120d7c1af10710c7e0258062835f20bc41680950ffa0f741ec8b4b088a11d40d7883b04da09a4418883706360de41c083b9078e06b40c48163105506be41e87fd105e2d2c21f83fb0ee206bc22184d708ce20b45ae816f063e20dc1b9817b034615ac135883f046e20c22b5c7fd06222d8218fc37910660e0413e82b504b906be18d883d106209ac41b883305ca09f20c5cb4b0ff905be41787c103760434089882d16ca1e5407580dd0d3206244158163105a1f04086811316ca03ac0dd879501ba1a640c4818b0d2e05dc3fe883d062200840a2844508ea06bc2b58691087e04dc3ac81b1107e20d41de843d063e0c840b74b65905a2d9c0c48b6496cf1f043fe883d062200840a2844508ea06ec0d480950ce12d960b0882a96c71ff401081450886135c41780e110760f1441f8b61906a0d4a5afc37907012d76043882c96b70b941404835867620d4415446589ae0d320b7c16f08ca13225acc04900c520d60dd83370672057c02b883496af06245aac33b152120ce137827110662d4e0ff832303d700c40f54b5186b60da25a7c1b50746130a5a6c3f1160304ac580425b860607cc12d8276969700840a04b1f80ea2c7a5a4c04109f313e40a2446d87ca11b25a3cad303852d1615e83f506ae0f1a5a1c13105d52d0609682e2967f0cbc5744b3d86b20da24a1c0e101c6250a59dc38707290236047808d02352c8e01d8b2295c70aac5714acf825e2b3a59cc0c314392cde1608131155d2cd60958add07e22b54599c47903852a9e553807c87b70f6c03e4b31805e0542587c03b01592c160918b0e894f129c25d446d960a2bd20c1c18308da132214ac1d503a60a52597c0c301dd12ae21a84aa882f105c03f442f885210ba27ec02f064a13f2596c0b7050d1286120823f064612841094b2b80be10542474b2987fe1222593c42908fa070a25bc0c5056e03c2257c4af096d)) (q (ReplayFast.packedGroup 6 0x13a431b47c9809e1ff23e3c02f0062275a3e2c313061e28a23e1c311062a0c5c54647bf8042237a3dbc31502891e8e4878a6f13fa297c3cdc01910e60a5a3cbc1270e1903561f680d503851c46197836a8e1b0fc40e1433d862e0cf2363cb1701e9141e1f785068d870c943ca464789d22b6231bc3f106d1187630e81a3034e1a7230ec70d03421b0a1cbc3970346069c35043978d8e068438841518c36191a06ac0d5072d00ce01981508c37186c30e81a50c6d186e0d181a70c351e46093811d0c391d6e1f681c08e071a9c38181a50e490d9e19783e906cd1a6e0d1869a8eab0fac1f687208e4f299c52c820112111c1639386a9034a1c1239fc3ed07e21cfa3a8c3130ea119c6197893508b72a4c0fe8a8a86c308044694305827e172c22d85b0837f0e243aa40e786060c141b040a9812a049c0d382b1037e11f424084290866039c05444f1865e01921e4c129012a13c4572439b942207f4504439787360f241cb43558ce2018a163c3550729003e007800d00ed00fe0188b53058e00fa1b3c36709ea0e6a263c4c70eb51e2e10081ff13fd1dc619187948df70cbc37d476b885e02a23b0c0cd018e098a3afc017081207fc0188acc89e72d2c21f4465802e007446c442b92722a340fe8a9485fb119422140f786520bf2057cabd042502ae1cd84f3085602bc07b80aa81cf03f4073475d87122aec364475b9262247448a475589de0e5224bc389013613ea22bc3eb02520b8a0a7c457029d1146228849715a11d4e00a88f2873307fc1008a7680cb0e241cc406180ca00040304751803200fc37ecadb096513d627784e0869b0d34242403d802e00f2178c31505e103ae1b980ea868713d41a144e586261392128c29f04a11b260928b2289f304ac58142d5825a0b5225bc1b90ee112ae0958b1085bf0b2416f440d862e10320acc02502b1129e1d88b44891b04845894423826212da206c02509090a5e18784aa84b7012419d815a8073072c025803907f1090657a84a70481044606282968217044408580ec81430034050825a868b00d408d403d89f200f216ec1210256049c30242d580da2a9c17042d180de0d64120425184a212bc16e410f821e0d1416882d5081a09f443d440d89ea0b4416a826b04fa229a1a2c22b068a13d44588269114d102600b8146880b00840a242d38812108a163c40d0931043e3df810f0f221b2416982c7062200942468146867b009420242c7858e0cf418d87d6867b07e416387d70603009c0f042d3845e1f5a087c10f04420b4a16bc0e300c50b4e08786c906020cf416b87c7061a08943eb801f058e0b4c242433d821e1fc43a884f504ce1f9a169c33b0092007c16943019052043c364833d0dfa0c44180801d028a111c2278485043a2212180c1f90602223c0ff878a8dfb043c36486fd0ea308743eb46fd803a0c4437e82c709091bf624786bf88922bca19ec221021d0b4e16882d3067912ae10084b2867b123c245841509ae018c1a9825781a21bf20c1c12f07e6070c25e8af0821f043c3f0818304561f5c00f86c9061e07ec24282310ff6012c24584d705a20b4c12b80d1058a0ee422942578fae007c364830f03f607de3a8848483071f8408786c90fb6060c19e87d703ee08dc3fd41f78f861dac017801303ee1f9c09c804b039612ac186833904ae10fc0a287be84af0fe412b843c867b043c3f081830f8604e40e586c909560c3c00f82c7090a113c11887fb067210e41b68ae104a61f9a163c2010ed5060e11587d70d921dac00f830f0f8604e402581cb09561d4c163802f04021214243848909ea112c24883f907fe1f9c0a88213013e022c19a8333067a0fa40c144ab864a1f0a11fc4ab047d043e36484f500b6043c08a87f10fc203b43f382850d7e1fec18683391612128c22481490f7d1afe35f80e30f9d1afe16882d30d7a0aac1ab86be84bf062422c41e980660ca40f441f785aa0b4c12f8ae1001a0c0c0fb4751891e1054031434584122baa132c30504c90b5e16982d700af015c1a2821a8dfb0ee4162430185aa0b4c16b81ef03e20c04005821a8d930b4416a827d11651a5e03a8b1c8ce70fbc17085038a060daa338c411080119b61f881bc8c7311ec1e144f586f22b82246c447089e121223bc3f505822d0a239c3b708b703340cf443b834e069433843c586e20e8c0bd43bd95ce0e521a6cb2906650d0e046826085fb00cc0a74183829e05441ae8389030501761d78292807300e402e42f58096017a145c325005e053a108c04b06720842114c32303fe00c40f441b1864a2cc20bcc32303fe0cd20bbc04b06722ab4108415f828a06b4239844282b3007400b88cc81d7022c0bd80eb0289055e06a839481d7119c21f40e99626100c23c40db824203a2056c317011300940a2405180a2022442d879b015a21b40128317028a111c22781c710d6076c1008774817f1dc426240ad8f96009418b884d010e051421f87750686210c0e3816f027200bc1fc804f10be09b41148866811301440868113015a1e743cc878d01d6009418b8087028a10fc2238445088611242338427089e11d426b80bf02f60db404487b7063220c41c087af077203840d6408988ce021c0bd836d05ee05e422a81c70ea205bc09c81bb01121e5c3d18453090a0d3c1dc838105fa057c3d98043065e0fe40a586dc817f) (q (ReplayFast.packedGroup 6 0x1742e682cb039a01ac0864241821a016c2ea85310b020a7412082d50ba1043614a85dd021a174415e8805052a0d5c2ee4241852a177415a85cd05961604298806d03720b040e6c56d023e02dc2d083da821b17542988581039a0a7416a82950bba043415c85cc821b14c42ea812d0b020d6c14e8505021a0b8414a8673061a05dc25a8ad5097e0c9456e833b095a177428781c505862b1c2b683a5096107362ea82950bba017440285cd068e0a7c2d9410d8a6204b42ea83ef0b020d6c03682950bba143c0e2829d0a0a0b843398241096a12ec186832315aa12942568aa515ba2bf403f8049067e004c563835305860ae426a856d0b9a04340e643e5825a01f214ac2950aa21744262856d053a0a8438242958aa217441f285810a6201b40968af509762a9414a805b00f90a562a885d107ca14c40968af5096a2b542c08295068e175456e85c582a6059a14ac5d50aa2174414a829d0b650a562a885d1098a15b414a85cd054216ce2c0835b0fd214c22a8c5810b6620242a885d507c617241a3853116a2139c125841f161a17122e4c4c50ada0afc03588048b6715440928530898b21142d985d907c21a8440a858103721c3c26285d10b92132405a88328b930b3c12385c88b6716cc422c11d0aa116ce35081d503a616cc14d85cd016e17641f0870f0b0206e440a82cb099220ce40484350b43168404d85508d43074c0ea83a30d41131640a85d907c21c3c2c081b903a607541648123055e2bd425a8109098a2d3c35048158b020d6c2ea48098b0201b429842b5856a0172402c1cf03a608ea3f4c12d0a091f862ab829b0a991f160e981d50b6a0a6c2f047c3813616a227ac3eb05b5019629f853506b214a4299832f07d213d403247ab8f5617ec1f785fe8f570fa41f585f88d2b049424b405d83a6075402e456f8d2a15ba387c3890b411c1614a85cc8d8b0aec14a46a18b660e8414d85cc8d3f07440ea869d03f62a3c13589ba8d3b2a6c13589cc8d3301ac11d46958a8e073c290803b062e0f6448b826b11d10f66134826711bd0c5e0e781d511ca24a41368912852b031414a430b839e0744545891705ef07fc53a42eb8e0a0bac34f81a70e1d0bae0d086c485af281450d826b130909561bc826284731f0c3e28a0b061a282211bc30f064a0d320d4c189035205720e6c3a510bd043601881cd07f60fe412a8b5281f3068456f40ef86162d82041c853102a03e407780830eee08dc11c816681df22b408683d905d6218c07c8847031205bc0dd81130fd203bc07086990d2a1a740bf812f07e6070c0ab86a081f303e400e81610f5503e60dd882b112e058c07c88b4851b012c16b40f990c60c542b58145115a111c20980830eee08e43d5804b05de1fa2041c81510a6009418b80f9116a218c3f08809100a051421f846708aa01240c4815d01d6116417b88a5112e05ec1bc828d0106098a404c8ad04da1fa2402c163108d03e607c885281130c4c04440f981f2016c3f0c1d700a103e607c88470f56205443184f389e62d5a07cc0f9004a205207cc863037620ac44b81d70fd21f8418987ab009603740318413088e051440a4081821e202203dc07b01f202021c9c3e908fa0e4c23f44af836e026c21a40db87ce02dc15480da87630ec41fa8b37046a0f1a20bc06f082e0b42144caf5095e0a22281c35b07de140c3f147d38622050a3cec13f02cd1dde42d88050eee21140b1816111021e745798833088e104c17787d28eef1ddc0c4884e8eef213c434880510da005c3bb486d82822012434c43f10d21154548805090d310fc23382f702f6021c3e944f388aa10fc57942ef8036037403142ed824e04ac308413b827601241fc415b965612ca0a7c04909e60bbc176814f02b513ce0a284f3087e0bcc22a815a90cf0c442048b1902f113ce2798144897b1f8c25e870c856f031409882b701dd217e1538b2c819701b41ed40c981960322163c095058d1d6e434885d04da1f321a0c3b306820a6223dc3c308f61d6a184c16108e508661d9830904320a62088c37706f204420cec0cd076e0672426c4ff09060702424c8ab04d6220a1a0c1d306320d02064c0c900210ed659281c08537033414d43b387660ed4184434186820c2224dc01f041e126c242484384e2221a418c2cb05920aec15f8734841f0b3c165820e90530034130420d859e0b2c19c820c83170b3c166818a841f012c107481987f62d4a3c5c03103cd0e6e19c821286fb0df43c5839a86fb23ec47981fb11e90dee1be837b07bd20261bb837507bd1fc609587f08d8f0fcc36347ff87e21b1e09786c68ffb070c081847d08521f9a3fdc12b164e1b223fbc12b0fed13d627a871085eb0bd420782108fef2d1c03f47f1870e1d5a3f3c125161d1f8e1f78b40872713bc26d839307a20daa3f0c05b00a11ba61ac835b0dd11f3e09587ce8fb704ac0e0471187d21c42328c4ef0835193e5a3807c884b00840a28425012d035609580d48c832a2c1348a828c6b0ebc32083af0ca2193c30783f1024e1c3423e84ef072a0e2431a47d78d2e2c7c3acc4a908c51c0e09b802f0eb20502362c1a30d89187630e87028f8b0c5c3e24791824a1e423aac3e90ea90e3e1af8b0681430e3c0504039802600e20edc1c703b508fe167823e851f0a3c067450587de14141b444e989d21c323e7cad909d3) (ReplayFast.packedGroup 6 0x4fc07e80b1033201341e8835b0b7a14540d180b9017616ac0c2816b13be074c47f404d817a11e456a80ff018605c40268173027e02c40cc80d50a1614ac0d180b9031e279c0e9890081ab11e456a80ff018605cc0dc83e70202130c193813f0162066405f85ab0b7a156c1c4817f0346279c4808a4d002e00ec3ca40bf88fe136c240841f018604fc31b8099095502f6061813f0ba60d6c12980bf016206642d880b5017a15a42e5806b02ce108c1a380d4817f167c12985d307c6030c1ad852f00da07540dc854f0bae026c1c48497017e0b242e385cf04920cb42e142538a5e04942a741d5873a0e841d1830481ab03542e741d1832a07440cb41d3802e1c0a04cc347013107460aa8406839f06440be817f09f506f62b981a10b71067e297852b0342147a06ac2ab0a090336095870c818715fc06a859b019a069c0d18561018615f2066c59501aa166c2bf83f1019a1584061857d033e0e8c1e084ff090619b2066c0d50b3615fc066858d039a06f2066c57f0b2a03542cd83f1019a15f41d182b10a1d073627f8483091906f6154817a818704fc06140d5836e165429185610afe03541f887db090210cc09f8aed0afa02d409083570f3a016c07280950a9106de1ab806b0f3903562bf813f15da15f40d085610b2e15242bf81270a4612f43f880d50b221624197847704f2160a0cfc13f068e01ac0b340cd819a067a0dac73d0d620aa439a41b387ce18e40de419f827e0edc0cf410d87b223a2074c1530133016c0b34065836602dc074405d83aa074c02e829b0132073c0868129036e0fac0da806506be0a1c1de82de80cb017459c83a480bb073c0868129036e0fac1d2806500ba16dc14f82df097213bc120859c813306dc08683eb039e06d40e881d515ca12e427783c90132073413e828504ed043608681b50a76073c09283a500ba17c43e181b707da100c59941cf874a073c1d2805d036a094c143c287053e0ab42b842878aea0a9c2f84253836a06dc129855907d60b7c572812d0a41094e25c84ef036a06dc2ac83eb0a620e52020c0190081073e16182da836b0e9403281b50a9a12fc59c82bd0a8e092c15385530d3e0c2a0dac1b5039e09e40e641cf874a0af41d2806504a60a1c1d282b5036e0a2459c856f012a073c2f9853f054e00ec47441cf839e0744197867104ce26d2144c065036e16fc144852c850f0e9403281b7057a092c14383b10b6a16fc296854d051300ec1904287874a092c15e81d100ca06dc0e7856f051212fc2ae82870aa50a2603281cf03a2075418b8095137226bc4e181fd054e1f120dac24b03690a1e153867084a7129c2da41c585ca08ea05fc2cf017d019618382ff0702017403241b584fe0732032c1c5036a094c1d5828704960af405e82cb036e0a24032832a865b0cbc3ae432b8bce14cc2d183e906b201bc34a4065847a06d4032806f024a00ec19085ad013610bc3644321839e07440ea832f0ce22464133892a85b7073c0e983570d310a2616581b70aba14c42a983e906b20cbc55b4287838a091c0db8535049615542ef85ed07d20cbc3ae85a4850b0e0c1ca4253836e17cc1f481c5049614dc2f0832f0b4e1d742ab41c5836e1eac0e285f90be60a7c2d682db04a306fc25c424187120e520e2c7ab077206d40db81c504a2144c2f882410592163c29b835b025a1f8c28184b50a0e0cac19684c3074e0ea45634251836a0eac05e82510b520b2c3d583df036e131c264853b098a156409284ae84a31eac12883ab059606d40db829f0a520e2412984c3096a13d2129c35b0a49094605e83ab036a04b412881b70fc612d4256812d05960ee414f8289050e094c142851106420e24261835b0b150c863f184bb09b612d40e2832109860da4339838506720cb456342858fc6130425a812d03a20754142832109860e0c13b8099086a01b42bd432186b615ea142c7e3096a0e24261835906b61f8c25c84ef09e20f6a120c3890b4d06de23681b70bf60b2428b81c50bfe1eac1208469096a12ec56a84a5154a136c14284c30b32150c0968add16a201b4281833b039a01fc1868321050207e412283350bde13341c783fb087a0e2c5a94285850a17d41d585c108d206dc2fd85ff0a2e16642a181c5083911b60dc859888d306dc2fd82850bea0a7c3d582da850b0a143628578850b06dc2fd805d0c060aac0ea81d3053617041d18123034a11b20dbc24b060e0bfc1c082470bde06dc17281cc836f17fc12085af0abe17a40e781d10a8600ec0db823f922e247c0fd8934836f150c092806f013606dc15a85f5054e15e41d885c1017a08fc1428316880714ec26282cb08d2100c2a580bd167216ea2a5c57508d214ec05b84c5080514c61c4854a8a1f18e424644c7871216a2262c06d0b2512fe0e981d50fc10d7e1c48564817f0d7c05f44b180d603ca06dc1a701b5022e1b9808a88d306e42c9445987e20daa1efc35b0b250f6e2c382450b0907960f287da874b0c1c17f838082f70e841f383c2822b04541ef408b811606240bd846908b1030e0618198826f04dc00e804b157d0cfe540826913610a5611e824c829f00740a741cd839e074426381cd0b4617a408685530712049c3ab424186b61662020c6fd008107360e881cf041500ce194803280bb0ae402e410d852a17742c081b90a6201b4086805b0482)))) (q (q (ReplayFast.packedGroup 6 0xe041238081140e0cf43bb40c984620c6408b835716be063c1c083f70442032409f82450106020208bc319050209f4103835716be0e041fb824506ea045c04041b3834606ca149c67d0d1a069c32e40cf8146033c0088277006a046a147c90b14b60804535419383261c72065c1b901950a2600182ee850f18ec0d08624850b0a141a7418d805e0c940c641e986a22b2c08740e581ca07a2142cac109090636268833281ff03fc0c6867f034219d210dc397043509e618d8b5e8017002c006828f006d099659e8ab505a1094e4aa80dd1315094638681c30eaa1d2a10dc21b0e0e0694394424983a20b5c19e833e84830ee457d413f827e0742045c9e101162802113c21912ce038449f421b872e1aaa10cc0e301ba26ca0f2c15902890206073808083ab25c406e89c6833b20ac0ce805683a7069c38041d1950a0cf450f4065824201920dac1270369073e1f68240837b0fac57241b7823e07920adc01902b504de0e5813680cb0b2c03241b586b613a20cfc3e108f5066e0288080832f1a4c1c786b8832706843854117822e09da0c8c2fd0289051e1988146827f06d409f82ad0d69063e17d83030701063607f865e81b71a1433b865901b61a020c2c9331512080455041298252182a0c0c9d1136e0804476417582ea26d447581fd137905d60ba820103f623820bac8df03fe26aa0b9c8f714420804502416d940a26141368a1e82af1ddc3ba820110d505562158399123607ec490414d92e60d844b2414b861e0d320a1c9fb040223c2064c0c9052502be19c80ae827f0abc15086ae821f0c540a14037821e00da09ac10f06f50236087808c8237043c08d412f824206841da8aee824711041ff883a822b099410d41018d6a1a6c35140ff887619540d18656806f00dc1a240fd86f203e63b08a1c81ef049401d84f70e2100ce228803281cb2ae407b405d80ba0d0206ac05d0431032602e83b28187017406440a380ba028a008c05d002102fe0898114817b04ac0e140bb86b6116205cc16f010102661888404809b04bc176403f83fe00fa01ec03d036e0132039c25108ad00f601e851f0132030c2bb835b0ad204ac0394099827e0134576803d0ace147c2b485770ac60fc4061835b02562cd40c680b8807b030c01e853d06b604fc0268aed0a56067c29783f101f211e409f804d15da14ac05a850b0132025428d409988de030c0dc813f132a1f344cd898d12fa269c46e8191062200bc0e884c280e702fc56c403d807a01cc08f80990b5617f41f6838902ae1f6a058c3f51629026656c80bb018500f608f80c300da013401e83f5027e2bb405e85d30132059415e83c7073a0ebc2cf85d70b960b2c061835b03720fa424b854e8133013409f80d480e701cc0d0859f0ba6047c2a7809b0bae0fa41c482c680e7047c061813f009a2bb42d885bd06b602fc386403d80e600f42b4813f009a2bb42e785d301860d5c0b3805b033e0ab416a4073827e0134576803d037a030c04c81a10b7a0d6c0394099807a04fc0268aed018615dc1ad81bd00e7067c05f80f4807b039401e859f07e60134061813f06ae059c02d84f90a4d00f60728101013204fc0268aed007a159c07e85b1018601cc0b483f3027e0134576835702ce016c580852a80e7030c5678123090203fc036807300e210cc05840fd827e013457680c306b616f201ec0e502020b2404c80c3037200f4516818f01fa0d6c0b685d3159e1204083809b0ab503f601e8a2d013206440c780c302aa039408082c9037204d40b980fd08c61184083818107a904d602683570186026403a89d3009a0ee409f816714660c541a984d509b2124422487c9015a28c41138a2e82472b3c56b8172807b0264061815501ca0404164804d077206e409a816b02d2053409189e702ea0fcc5678479007a02d40c983570a1a130c527838d062a2b1a01ecacf0902030c0a58101059201340dc810701360d5c4f38a4f062a04fc0b3805b07e62404580803c82eb04fc0268aed0ad202f429785d306ae059c02d82ad0861048e061816902d60b240dc818f01fa073a080c12f024615a207ec3f307de174a072c0e50186173c29c85f700da2d32072c04d027e016c06ac35702cd02f62d880b50ad102c64e98a2d009a0ee409a813f06ae059c519805b06760c54072850b06a6021c01084d70801026605e80990b9e15cc06185390bee2b7456b80f8813302f4061813f016214bc2b485d300da047c1f78add08c62b5420f84dd00fa02645a840b1818604fc09780b10a3e15dc036835b15ba118c56a841f09ba01f404c86368163030c0d080b5159e11e456a846f032e0f341d483a702e201b403980710a1602c205ec13f009a2bb406185670b7216c4091852b00da16f41ad8add08c602fc084841f159e0b84071807c816304fc4ef8a39145604d451e88ff064a0c4400b843905f20014226817516610136061804d0bb618042a2835b07e204ac058404d817a013409581270a35013605e83e7027e070c026839d079a0e8c0cd85bd017e14aa05dc35b017d013605e83e70186013429385ab06b602c605f81c2809b02f41f381c3009a11f424080b1017206fc2a040b9838602fc061806d038612040dc855b0136041c25b82c90bd617dc3fb824900761792058c0c303720f4c1ad853d0ab601b404d8106809b11f423580bd0186) (q (ReplayFast.packedGroup 6 0x37c14f40d5859e0b2c06a824705661cb206ac05d0592006c3ea825b0d62031606e885c80bb20c400d82cf05960b2406a80ed0e6a1cbc2f18111018a090c0f6805d047503b616782cb01d9035616782cb01aa03b609880ed018a0b6a06ac01b10e2042c12d82cf05960b2439a872f0bc6044406280d50632095206ac0d50502064a00dc2b100360a7407942db848e1cb200dc22b0562034412d87ef0036087444e82d9841e103c18f42b184b608b410e822b05620a7c06f82c7917e227410784a308922bcc40d429f859e0b2414f824b048a1ada158c2c70456087411682cf0fde1fe43ef820f093a124c0a887d904060a7c15887bd062a05da163c76904561e0c06f829f04121e0214fc2cf05921ab412386b0853308c44414285850a083c2518415051a217212ac25511050a16110887484ab21fc0c5849908920c3412a4275831605443c3425b8f1e1ed412d87b104ea1e84142826d0f3d0a161678765045a087411487b90f4a125424f820c84eb1eb412d87b1040e09a413687a90f3e0de413885010995096e12d822b0f3d096e3da8231043e1ee43d2820d0922121c14b876482a30b3c166878a80ab081c01bc271048607c40a8805505d200da12ac149100d09260f381fd9592062a0f5c01f03cf0c4c24241bb859e0b3401881fd03cd066616782110d7e128a0cac12b0c9d001e1178357057a0fd41e384a70636092c0f08007053d033e18a8af9028902d605a819480b3254c02c89fa80230044067400b8022002a09ac011068502060088080806f004401b408d8022023208dc0110235039e00880e7026905be18a80ee82bf2b240f5415d824a2c32089c189062a0efc19d81ad08e211d422a844502ba00040a240838042057a01cc97d0106267c01c89a9045e0874115893d134202bc4d2408391ba25f43cd89a68073269c4be88dd0812111c227822d052e267a008c03910020044041822d1049020e0cc87930022020c3b687c10f7620d440f831b02de04e41ee8113061a08ac10e81e1101a0a6400481cb00960ce412a84fd06e620420ccc22f002100e601c801101060c6c0dd83010f0a20e43b18311028a111c20981990ee620ac12441998ece012417787748073004411580110636020c18080390812111c209801703321e343f6825b0fba0a343e5419980220c6c04183010072102422384130622005c0dd819910aa1e6406f8b59035e21044158850833300440cc821d00220c6c04183010f5e078400483dd02260a6412a82690f4d066604383110022020c18d81e1001205bc01783dd022604dc12d889b0532095413488908073005c0b7813903761fcc42b87b3010e050421f8447084e104c0cc88b901be2d6404b8039109620ac44f425b843a00420ccc22b0021055e025835481070044104808280a3047c3c881568023004412d88c1058e21ac0dd8051103e016c0b38afb1056020c1df889f033222e212dc77700a2016c0dd816710560c3c1248201052e0cf424788030f76203420a804b05dd09263b687750ece1df406e81ae83330b9410940e184e220da069c0d31352251c07189ce81b309c413f40d381a6038406e897881a7257c06f8a6c810b242406e88d2805b012418981c706760364069801309ca0484259815b07c6121c03c845504b60d6c1b584e7020e0214016813a815f0c54057419387220922063c0c7033104a60c982d90251094607a825082430c4c142411f823a047c090860a8247048c1f583ed0e2d048e39d83f30e3502be0258af3015e0ce40d782a915f502760ff8031002e09d40a284e310ce048c092843f07d2027440c42d180620ff45a942c7905a23020d5c3e307e206aa12bc3131565030e061826284272bcc2238413087e124400e83390096084c57d80630506095a161c1871055048e188840903fe048a0d2c0491552104426b8b5500c606945b042c195862b7215ac2c309610abe415823a855b184433c8669166a1a22150c07d07ca064a026c04d038506463a587230ca62cd437740f1862a064202bc24700ad03061ab82c108ee0ba403580f101822cdc1fa83c7053f0eb459041af803a06bc0a4429b8336033207bc06d06b603da14ac12500760fb43fe87f685231ce40c18718850f2b444b641f7803e07da05dc647017509d600b8b4884cb0a54108424983da09d2039c3eb00e50756145891481d7240c075892883a70e3c3ac8696834306844a181d48343268c4ad80df14c904560ce823a80ab023c02a82910229066e1978392825301340944193809a064c0928642832701340948678825b06fc23e4129825a04a20b1c3e904c9055e16e865682a30b2416682cf0e89053e1168010827f0db412e405d86320172014c069005104660a8861b0c7a068431340778d16196c0d3867a80a70a1c322403580a600d403b411787d20da2080c131057e2cba064c2bf096102fe00c802311b502e6080819303a6061c0d2810081431c643a081a70d65016606e898880570e243ab401184620c640b1816501e60324008872706ae0e0422e821b167e0baa008c1f9046203cc0148319007a0d1c14082e704fe0d5c5af8381048e08841bb837508ba039c04080a1017e02e40cd81190eee055c02c898304360bac008832f06ce00ac425835b029d0326118831901920d5c5af8248819300f411880f301920c64173835716be) (ReplayFast.packedGroup 6 0x21c4f34049805e274a018c9f30396100409c89d2800b0ce402581cb061a004c108839b047a0a0c07689f113ce00c4191813d010e0014059843904de04fa000c049062600040fb40fb81f6299a0a8c48f094607ac0fc826481f705644ae815101f6297401c89fb04da29ac172821f0426298a0acc23302b229aa0adc26d0071056601c80fb04da29720a8ca6f007203ec52e823104da29aa07dc0fb045a29ba07dc22f045629ac4ae821d01f6298a0a5c1c50499048609082f3029502260dc8088828f08fc08dc45b04020bda088c311028d042e11689e9046227ac136897a820f1c5c37a871b00e619da076c20501d9039619c825681870d6c07240bd80da02f40ca80c308f1008e011897e81db09c407640e9894e0d5c157816681872b540748170811b046c04680c281db07bc0f88303105101061d181b2801f003c02040e7848608ea067c3f101d9009601280ce81670724168409f813e27344da82671389027e320826d0d39026622f8adc812304c415f8aae803f007c0ac88f300262532020c0e704c5003e007808c803300bc00c830f038e04e402581f702b60a5c020811d00f2121c22583f90362027c04880b3013104161f3884d02f503ee05789fa811302242308170800703741778003084902fe01280be8047008c010875281db0fb41f3874e81c700842b540df862a06ba00fc01f0032009446340d5829e059a067c0170f7d00b626780ce8003000401640cb8002032a062c00109f50266000876a811f00045a74089800210da02ec001020d015600083d4806f000426440278002130a00dca2704da262a004c915125e09b447340018002002400d805d0002006c445808904020cf4405401b80aa006c013809910fa1f5401b826910ed00de04c820706f209c4070803704ba00340478509031e07d2013c009004e08142654055818a1fac02a8008818b026406a80c51175035604c80890402035406f826b04ce1fba06fc7e504da22a206ac207059e0b34138872b048e09ea044c08901321e0c1368768818b09b43fa4089800200243bd87790636080c180405d845e21c202ac26d0111006e06f88788003006c004800102ca037c02e400181c6037c02a887501aa126424a8449093e000202ac01b01c607ec450820d09461274224849300a9017602e88828037037c076877902a21264224801b110620f44034001859e0b2c19c82150002201c062814481db09d424a83fb093e121c206801b104e0834206880f01c7088c00440df845e002206ac2cf10fe08a43bc40c5862a006c441409984660022044c233115d01560dd801b0f1202243b7401b846a002600d821f0012031413688af04d622a402a8889117607ec0c584990892026440d40c580121fbc3f582670fca01543ec80c50fe9015602a801a818b0024187825b003e07ec0fe84848037006c00480c5113a09b43ef40c584b6083c2488487001203143fa82970ed1031600d800904da22ec00d8009052e1e0a00dc01b05ca096c004801f0216006c17287eb04b60374432401b8012096c16782cb059203b400d86bd02221cd40ec80d5018a08c416283b901be03743ef81770ff1037e167886f02ee2182062c2c90596006c07686bd0012075c06240d580360b2c1648009043e075c07686bd018b038c3ad401b81be08c410f825b01aa006c06f8231043e00240eb825b109209ac44981991025006e06f8231043e03b416682c9049e03ec35d829f018a006c0c940fb81be08c410f825b01aa002412d80dd039a076406f8231043e0a7407d800903ae096c0f2843f0922083c45082010efd03ee12d8009003e0f3c16780fb020a0f2c407882705ea05dc41083c3040210620e6c11101be0ae4118821f053a096c1e783cb05921cf40e680dd078613fc241848d0e2d0446076800903f2091414f833d02210736004825b0fbe1fe4189849a82230b241678687012a1ef2071c25b01ba038c3f740df81da096c16782c90222085c11086b7049a07e40e687f901be22fa0e6c2cf059203b435b825b0012007c0eb81e7091e11243ad80dd01c602b44c3411181da00240eb83cf07960b2411d8af7068e0d5c30e811103c21d3439081cd078107861e98aff07a60f3c1e582c90e4a137c1e0411187a60b2431086c10f9e1a9a076c0ed046203ca076c0ed048a034400481d705960b3416480f3043e0aec4188749022209ac0c9801b118621240fd82711119006e12d8009003e0b6445088930036210a0c9c25b0012007c085411184b6002400f82d90fbd042e16c8898818b00240eb87f91092096445b80e1111a01760fd88c28037096c004801f03f60922004c25b0036017410e822d018a002406ac7df0ff206643de400984560c6c0fc81e100120b1c13480d502220de4130819304e2042c0ff878903321dfa0c9c899033222da088c893033222aa085c88d0332221a06ac76f102e204c0ff837904c209c440540c59142230c0cc882080bb21fc02e887510f2031443e801b0ef207e40ff8871006e21dc13487d480bb096c06a805d11050356062887d04b61de40098284818b0a6412d821f10ea01760cc88068037017412280d504b6006c02e80c501db0b3c16582c90e8e0aec07940d584960172062c7d504960b3c1648245018a1ada02ec2cf059a0b2402e8733048e1caa02ec01b0faa096c02e80d510fa))) (q (ReplayFast.packedGroup 6 0x10e00180230f6e10fc2258491088e113c00e844107fe111423a840b07f60c544ac896512d203540218b5b12ce089c1df80e3035a0b0c4b14043800625940fc820700fa258200ec3150072267449f89b509e6007404e899703a626ac10889ad0486067200ec28b052e263a001c22f0006018c0a7893911ae243406f8925044a053c49c890d11ae043c2228475088e104c00e831500860122031c003029e018c46c8311009223b406e8073126e08940d7892680e7053c001806311b2012447684650fa6111c209828d02ce09a4493892d10560de407c827880e3239c4918085035d018e1158071003a000c3e9844508ea111c209831100922314021c073030e00740a7806300862c8419b824116c501ce0d683b9077e09e407540718456000c3e9844309ae0c4402488d5077e114c10e88d08007053c0018071011e2a82038c22b000603ec00b814108860c540478973034a0c5407d8a9f149227240d080af077e020c1618a96800708ac001814f011e0c440698975043a06bc54c405d863601d2001c22b0122023c0a780f300a210242238413087e12442218311002e087404a807305de000c0d2804b008e0114052889500ba00ac2318070812b01cc4b880e312dd0246115808f043a00e4204843f0896005c04880950516264c0578990812b005c01c809106220274204843f092203540a981d3042226fa048c9410ad62512047c31b041201d6140800705ce091c03a407394ca087403940718d2e05c41ad835d05e220fc54c406d819e070a02fc06d00e2017a046c0110171022e51a81d5150d01ee4da898f0362237a026c1070026048c59a804d0c9604b4319407581020e02034c21b02320bac07b80fe808309140ce402b808200ac034824b0dbd01a6015862b0dc61b941978041000e01a437383e30cc600ec05540698056198c0158041012a0324348404180d21b84015c02b008201a4334402b80560104335402b8496010401580750536003203ac6650083010403a800700561bcc3cb847d09de073c36a407580d201d2020c069008201d6015807b0f2e11f427781cf0d9d01060548127008201d43ab83890d1e0adc36640758d260adc37640418056022c1f880410da61fec12586ea80830a9409380410eae01d41c481010d1d022e09386310152186415b862d07420a940cf81a3020218a203dc0690ddd00ae378862f025600ac36840758dba01a436d86610c521b5c14a824b0db101a63638068805b081c016407394c229a4057895a80d31b9433180730d95019e0a785c500cb0b043f140578eaa1c8437081bf0131014e4718201138100b6073824c8023001c140400f830619ea006c6150c16003c30b80070c22003430281bd0982120c07a400f801a181430581a7001e183c0288105001e183c006860505460aa430880070c2d003e30980110c2e0f8c303835b0506003430285190a3a003c308860b00a2069c2468b0b0176120423c834b069212a456a846f048e183403a8697163e054c0278473094218241cf808f06de02d2008c0070021003600682b50c2d0036006806b0c16001c04884230c2e182430782a500810036006860b15c61842006c00d00231844007c60b0ffe184a006c60b034604043044007857a001a004c0b70195001e00482e906ae0f5c1fa83c70162129c123824b000e03041dc805104fe015c046805b0446019c03480a3001e09dc008802303c600340f9831d005a014c04f8a0703d204440c0806500f619ec04a86a880f72d9c569807a80a70144045870d0902066c20f84a9032e01ec0298635054e0a3a045c09f065e1c7c322867d0076105a016c0130dd200b4274863f0e36058c389402d81da00b4045408d800e03a2004c3570162001c004805780ae058411d400986ae059c1118357000e0ee4011800902da042c136802d151100265748009011a074203ec82f0ebe04943b8822916a620ec03783871556194403e4097802a025c169882e819b1c743a180130c9a033423e84ef039e1bfa061c3590185022e4f48a0301160012098c245156101ee095807b00fa12ac01d806f0ccd04be41d84cd09a60fec2248b5315a20514477411d81ba109c2098289012d040e210842d02ba040c3f3402587e20092085c9cb130a05bc4cc40bf8286001205ec10b13d9001600289ee8053077c014402586b602f2011c0bf004a008a076c33d13c61392010c02101dd02361008a84807b00f40464011807a0042051c03d0145028618480b880cb184c04a8622809301944828049045a243a024c065120a087448380491196028448580af11e10286032822b12090196478803183ae012446580fb0062112419e872702b6242c118821f05ca243c0a88906809308cc117890b02b62412018c3110812052446540138e321a0c009874100620304359814f01621cdc15380950e7e04bc253870880631ce436387188027004c39c82ab0521004e34180310e6e0a9402480130e31012609882bf165e1c24020871880631a0c38c80a9056e1aca009c03100261cc2018c6b3023a0aa405b83e7034e12342408649083e01bc0db84eb014a0192009c12707ce0ee405081c109021acc0848b05048e1ce2002c9f7000a08bc4a54005845a087411589f911e2016c01c800504d227d2002c9fd13e6252c009800501f5004e024894b13e6012c009849f0062) (q (ReplayFast.packedGroup 6 0x21c04b801b04da029c172827d04de00ac0978033036a030c2828723022e1d540df84e08013001c103820903f2001414e82e504fa09bc1198003005604a4011823902ce054c004800b001e231c4a4894f025e00cc01f8b3505aa015c391400b8006254c47d89db142207ac194815e8013000c0158129004623cc4ea8a0913d225fc4ff894d0272002c04380a5025e00fc03c80b306c6011c0444005896200060018007001a08bc0008005017e0df40088003045e08cc0b0802b00d2031c0708a06800b08cc0158013000a058402d8051011a2bb4239800901b50016001801900090036000800716b60174001801506fa0034016401582ce00ac0a98017048e0132006c167048e005a000c003000208bc0068a0b0466006a006c003000e081c000822f0472016c12581f9004600341198015003a236c13688f8803b000c3e384b30ea20484243848906ca0fec1ff801d141e09b44c0401d84522d4c0bc806f167619441504019800600e413689f8802b000c4c4826d144900360018007045e008c47989ff12fe000c11789e9010e275409c8a0902c2278413e826f044602cc0278a008003000c006824b03f2001c0008a2912aa23f441189dd1416006450c804102cd00060018207003e08e40fc8051000200740108015118e253c13e826f16a60fec24384b2802b01440f580150915008600181c7009200e44f3894b0f8e021c24284870276003a00ec003003e23cc4ea89e913fe2534002897f0f8e04e404381c901ba059c0018355009609140ce8a008003000c0fc881d12a623ec4c48059141200040fb89e5009609140ce8a16802b0694007c02b03d60484247835b06ca105402f817108be118c56a810908f20b8c1288191037e1bda006c209000d002e01582ad031a01940064007800e01ac001802b037203cc4ec8a2111ee2544115821f02e6281400c8a14800f000c0038161003a23dc4c28015000608bc111823302e6003a004c05b019a02840d3863f0dea1c5404d8008800f002c01580070006007451088f7130a254406e80130076189419786228027004c30f80250d45001e0b381530056003400e8027000e0ab403386c70cf5002e0058161003a07e411782230466008c007c0031446287c50283bf01d9002e0018029127603540a9824b0266003c00e82450042276447b898512a204e401780dd012600c410582d702da00d41bf80fd001604d4139803c8063000c101821d141a28540e481568043092c1fb8003003a03540a9893b03f200ac122808113b2288451188f7130a254401780dd0042082c50281e30ea208dc0e98b350d4900860ee8380801f00ac00682ad004200740338943001d009e00181b9001a0084149807700b2094c1b2835b166a2b7433f866f08c20eec1c480548043003432b8b350cb5007600189f6802f06740a54003802e02b4223844f003a000c206802103f2053c0c2815501b224b45ad826b0219008600b80ad088e113c206801d0006053c14b81f9030a055406c8b5b153a099c5514017829e000c00e891b002e08e40a2843f00420584523814f14ae1e8c22a825f044629fa010c003029e007448d8239146e00bc4b58a57136e021c09b8a8914fe01cc06a401d8042000c01187b7088e113c00e80270092110c26b840d03f208cc111803104da09ac0a3892901b224ba018c05301ca23a2013c003003a008446f80490466088c48b80e312210086010801d0006008c3db8447089e00c41368027000608cc2068a9f03f2010c08d40318006008c3db8447089e00740108039004e08cc111840d139a15ac02940278006008c3db8447089e0a5c010c003003a008c3db843f08aa00840b08a5501f6291412f822314f9008600180230f6e10fc22584670886135c00e8031004e058411980030062007401187b7087e11540108a531486097c1118a7a80430c541df80e30042088c51f4027862a28bc42c8a4b03620a2c043817f02c228ec56280ef02d60d941e28037004e120c276866d072a191436181030cf900c60018039136a1f444ce801d00461edc2228475087e119c225845500f6263c0be817f0516058411989971366044c19d8189035205ac0b483bf023e035c07881ab06e2031200ec01d0006008c3db844700c601d41368031082610fc1fd831500fa0cf406e82ef023a0184022806d125e087c038406d83f20a04003806d16b624d2036c12500fe106c552842908fe1b2403686fb0df101f646988d511920b945ad827d03f2081c1378ad1119d01d6473833d03f205d45ad827f021a09c44724063803a000c01187b7088e113c209806300ea0cf414b80fb01ba047401d806080eb1edc223844f000601d44b9814d03b501d613687b7087e0fec03a895712ee0b945ad827d03f2081c137828680eb1edc223844f052d018e19e829703f205d44e4804396b609fc138809e803b000c00e89150006233446f804901ba037c0318910803b000c01187b7088e113c21f849108960fec00e804300ea29645438a510116037427980df148229e43eb819d0452090c53940758006008c3db843f08961244223844f003a01d407d80dd01be29f4031c21f00c501d600180230f6e10fc1fd806305ca2d6c109827d040e09bc5a9821f14e1018e001806314b6294c10c84f301be290c53d807382620672031c003029e0a740b381310229) (ReplayFast.packedGroup 1 0xa7800700022d6c0024001800607e400080d1000e082410382390046002451488fd13ba282c50980bd1316)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14860 : (runProg 6 (evenMask 217) (s14860,get4 s14860 0) p14860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h42 h44 h68 h84 h86 h88 h90 h92 h102 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u92 (R u90 Z1318 90) 92) 122)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s14860 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6182 u82 82) u89 89),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1834,(R Z7249 u82 82),Z1834,Z1834⟩,Z3321,(R Z4726 u120 120)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6562,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7754 u44 44),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3618,(R Z5016 u76 76)⟩,⟨⟨(R u15 Z734 15),(R (R (R Z6807 u68 68) u89 89) u94 94),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u113 Z2530 113),Z3880,(R Z5653 u96 96)⟩,⟨⟨Z1357,(R (R Z7044 u74 74) u82 82),Z1357,Z1357⟩,(R (R u122 (R Z3012 u106 106) 122) u124 124),(R (R Z4328 u87 87) u96 96),(R (R Z6011 u44 44) u68 68)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6223 u82 82) u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3399,(R Z4764 u72 72)⟩,⟨⟨(R u79 Z551 79),(R Z6619 u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2351,(R (R Z7846 u44 44) u116 116),Z2351,Z2351⟩,Z3668,(R Z5136 u124 124)⟩,⟨⟨(R u15 Z761 15),(R Z6854 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u49 Z2596 49),(R Z3980 u72 72),(R (R Z5747 u96 96) u120 120)⟩,⟨⟨Z1503,(R (R Z7120 u74 74) u94 94),Z1503,Z1503⟩,(R u63 Z3127 63),(R (R Z4428 u91 91) u96 96),Z6067⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z6298 u89 89),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z2002 u40 40),(R Z7448 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3489,(R (R Z4854 u72 72) u96 96)⟩,⟨⟨(R u79 Z646 79),(R Z6702 u116 116),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2390,Z3764,(R Z5187 u120 120)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z6893 u74 74),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,(R u113 Z2732 113),(R (R Z4042 u72 72) u124 124),(R Z5787 u120 120)⟩,⟨⟨(R Z1630 u24 24),(R (R Z7149 u74 74) u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R Z3199 u58 58),(R Z4508 u124 124),(R (R Z6106 u74 74) u83 83)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z6503 u94 94),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z2133 u106 106),(R (R Z7707 u44 44) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3540,(R (R Z4954 u76 76) u87 87)⟩,⟨⟨Z690,(R (R Z6739 u68 68) u74 74),Z690,Z690⟩,(R Z2478 u40 40),Z3828,(R (R Z5460 u87 87) u96 96)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z6992,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,(R (R Z2855 u87 87) u120 120),(R Z4130 u87 87),Z5947⟩,⟨⟨(R Z1762 u106 106),(R Z7192 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u63 Z3265 63),Z4572,(R Z6140 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6198 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u104 Z1855 104),(R (R Z7254 u82 82) u116 116),(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z3352,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u1 Z423 1),Z6587,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z2319,(R Z7761 u44 44),Z2319,Z2319⟩,Z3633,(R (R Z5051 u76 76) u120 120)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z6834 u44 44) u68 68) u94 94),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u113 Z2540 113),Z3886,(R Z5669 u120 120)⟩,⟨⟨Z1452,(R (R (R Z7050 u74 74) u82 82) u116 116),Z1452,Z1452⟩,(R u63 Z3025 63),(R Z4346 u87 87),(R Z6023 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),(R Z6228 u82 82),(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨(R u102 Z1959 102),(R (R Z7290 u82 82) u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3434,(R (R Z4801 u72 72) u87 87)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z6659,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z2358,Z3686,(R (R Z5145 u96 96) u120 120)⟩,⟨⟨(R u15 Z765 15),(R Z6870 u68 68),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u49 Z2610 49),(R (R Z4000 u72 72) u91 91),(R (R Z5752 u96 96) u124 124)⟩,⟨⟨(R (R Z1521 u22 22) u26 26),(R (R Z7126 u74 74) u94 94),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,(R u63 Z3139 63),(R Z4456 u91 91),Z6079⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6334,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u104 Z2061 104),(R (R Z7480 u44 44) u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3496,(R (R Z4865 u72 72) u120 120)⟩,⟨⟨(R u79 Z657 79),(R (R Z6715 u68 68) u83 83),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3773,(R (R Z5431 u87 87) u91 91)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6901 u82 82) u83 83),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z2755,(R (R Z4062 u76 76) u87 87),Z5853⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7164 u44 44) u74 74) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z3233 63),(R Z4524 u96 96),(R (R Z6118 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u102 (R u86 Z292 86) 102),(R Z6519 u94 94),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u42 Z2143 42),(R (R Z7725 u44 44) u94 94),(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3557,(R (R Z4962 u76 76) u87 87)⟩,⟨⟨Z695,(R (R Z6744 u68 68) u74 74),Z695,Z695⟩,(R u104 Z2498 104),Z3832,(R Z5465 u87 87)⟩,⟨⟨Z1141,(R Z6998 u116 116),Z1141,Z1141⟩,(R (R Z2883 u24 24) u40 40),(R Z4146 u96 96),(R (R Z5959 u68 68) u74 74)⟩,⟨⟨Z1788,(R (R Z7217 u82 82) u89 89),Z1788,Z1788⟩,(R u63 Z3269 63),(R Z4584 u124 124),(R (R Z6150 u44 44) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6210 u82 82),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1894 u38 38),(R (R Z7262 u82 82) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3375,(R (R Z4747 u72 72) u76 76)⟩,⟨⟨Z460,Z6606,Z460,Z460⟩,⟨Z2339,(R (R Z7788 u44 44) u116 116),Z2339,Z2339⟩,Z3642,(R (R Z5091 u87 87) u96 96)⟩,⟨⟨(R u79 Z747 79),(R Z6840 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u49 Z2545 49),Z3950,(R Z5707 u124 124)⟩,⟨⟨Z1465,(R (R Z7060 u74 74) u83 83),Z1465,Z1465⟩,(R u127 Z3061 127),(R Z4354 u87 87),(R Z6032 u74 74)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6254 u83 83),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z7345 u83 83) u94 94),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3452,(R (R (R Z4811 u72 72) u87 87) u124 124)⟩,⟨⟨Z618,(R Z6676 u44 44),Z618,Z618⟩,(R u42 Z2367 42),Z3739,Z5153⟩,⟨⟨(R u79 Z788 79),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,(R Z2669 u20 20),(R (R Z4008 u72 72) u96 96),(R Z5765 u120 120)⟩,⟨⟨Z1553,(R (R Z7132 u44 44) u74 74),Z1553,Z1553⟩,(R u127 Z3154 127),(R Z4470 u96 96),Z6087⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6418 u89 89),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u42 Z2084 42),(R (R Z7592 u44 44) u89 89),(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3505,(R (R Z4896 u72 72) u124 124)⟩,⟨⟨Z671,(R Z6723 u68 68),Z671,Z671⟩,(R u127 (R u79 Z2437 79) 127),Z3799,(R (R (R Z5440 u87 87) u91 91) u120 120)⟩,⟨⟨(R Z941 u20 20),(R (R Z6912 u44 44) u82 82),(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R Z2777 u22 22) u38 38),(R (R Z4080 u76 76) u96 96),Z5879⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7170 u74 74) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3241 63),(R Z4540 u96 96),(R Z6129 u74 74)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z6535,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z2217,Z7733,Z2217,Z2217⟩,Z3598,(R (R Z4991 u76 76) u96 96)⟩,⟨⟨(R Z721 u94 94),(R (R (R Z6753 u68 68) u82 82) u94 94),(R Z721 u94 94),(R Z721 u94 94)⟩,(R u49 Z2511 49),Z3861,(R (R (R Z5506 u87 87) u120 120) u124 124)⟩,⟨⟨(R Z1153 u24 24),(R Z7027 u44 44),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2930 49),Z4172,(R (R Z5966 u68 68) u83 83)⟩,⟨⟨Z1813,(R (R Z7239 u82 82) u94 94),Z1813,Z1813⟩,(R u63 Z3273 63),Z4696,(R Z6156 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6218 u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1911,(R Z7270 u82 82),Z1911,Z1911⟩,Z3393,(R (R Z4753 u72 72) u87 87)⟩,⟨⟨Z512,(R Z6611 u44 44),Z512,Z512⟩,⟨Z2345,(R Z7810 u44 44),Z2345,Z2345⟩,Z3651,(R Z5127 u96 96)⟩,⟨⟨(R u79 Z754 79),(R (R Z6845 u68 68) u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u122 (R u113 Z2572 113) 122),(R (R Z3973 u72 72) u76 76),(R (R Z5714 u96 96) u120 120)⟩,⟨⟨(R (R Z1494 u89 89) u94 94),(R (R Z7077 u44 44) u74 74),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R (R Z3096 u28 28) u44 44),(R (R Z4364 u87 87) u124 124),(R Z6050 u89 89)⟩⟩,⟨⟨⟨Z146,(R (R Z6274 u44 44) u83 83),Z146,Z146⟩,⟨(R u102 Z1968 102),(R (R Z7412 u89 89) u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3464,(R Z4844 u72 72)⟩,⟨⟨(R u15 Z630 15),(R Z6690 u116 116),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u102 Z2382 102),Z3760,(R Z5170 u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6881 u68 68) u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2706 49),(R Z4034 u72 72),(R Z5783 u120 120)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R Z7139 u74 74),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3177,Z4498,Z6095⟩⟩,⟨⟨⟨Z244,(R Z6493 u94 94),Z244,Z244⟩,⟨Z2122,(R (R Z7692 u44 44) u94 94),Z2122,Z2122⟩,Z3521,(R Z4911 u76 76)⟩,⟨⟨Z682,(R Z6729 u68 68),Z682,Z682⟩,Z2454,Z3817,(R Z5444 u87 87)⟩,⟨⟨(R Z1045 u22 22),(R Z6982 u94 94),(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u63 Z2814 63),(R Z4108 u76 76),(R Z5891 u83 83)⟩,⟨⟨(R u42 Z1726 42),(R (R (R Z7183 u44 44) u82 82) u83 83),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u127 Z3252 127),(R (R Z4548 u96 96) u124 124),(R Z6135 u74 74)⟩⟩,⟨⟨⟨Z354,(R Z6551 u44 44),Z354,Z354⟩,⟨Z2273,(R Z7743 u44 44),Z2273,Z2273⟩,Z3614,(R (R Z5008 u76 76) u96 96)⟩,⟨⟨(R u15 Z728 15),(R (R Z6760 u68 68) u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u49 Z2524 49),Z3868,(R (R (R Z5605 u91 91) u96 96) u120 120)⟩,⟨⟨(R Z1256 u26 26),Z7032,(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u122 (R u113 Z2946 113) 122),(R Z4184 u124 124),(R Z5991 u68 68)⟩,⟨⟨Z1818,(R (R Z7244 u82 82) u94 94),Z1818,Z1818⟩,Z3317,(R Z4712 u120 120),(R Z6163 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6190 u82 82) u94 94),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u104 Z1845 104),(R Z7251 u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3325,(R Z4732 u124 124)⟩,⟨⟨Z406,Z6563,Z406,Z406⟩,⟨Z2295,(R Z7756 u116 116),Z2295,Z2295⟩,Z3619,(R (R Z5018 u76 76) u120 120)⟩,⟨⟨(R u15 Z735 15),(R (R Z6814 u68 68) u89 89),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u113 Z2531 113),Z3881,(R Z5659 u96 96)⟩,⟨⟨(R Z1364 u28 28),(R (R Z7047 u74 74) u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z3018,(R Z4330 u87 87),(R Z6015 u68 68)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6225 u82 82),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z7285 u44 44) u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3413,(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R u79 Z556 79),Z6622,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2352,(R Z7849 u116 116),Z2352,Z2352⟩,Z3670,(R Z5138 u96 96)⟩,⟨⟨(R u15 Z762 15),(R (R Z6858 u44 44) u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u49 Z2597 49),(R (R Z3990 u72 72) u87 87),(R (R Z5748 u96 96) u124 124)⟩,⟨⟨Z1504,(R (R (R Z7123 u44 44) u74 74) u94 94),Z1504,Z1504⟩,(R u63 Z3128 63),(R Z4432 u91 91),Z6070⟩⟩,⟨⟨⟨Z194,(R Z6306 u94 94),Z194,Z194⟩,⟨(R u104 Z2004 104),Z7449,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3491,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨(R u79 Z647 79),(R Z6703 u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u102 Z2394 102),Z3765,Z5189⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z6896 u44 44) u74 74),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,(R u113 Z2733 113),(R (R Z4044 u72 72) u124 124),(R Z5788 u124 124)⟩,⟨⟨(R (R Z1631 u24 24) u28 28),(R Z7159 u74 74),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R Z3200 u58 58),(R Z4514 u96 96),(R (R Z6108 u74 74) u83 83)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z6514 u44 44) u94 94),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z2134 u106 106),(R (R Z7709 u94 94) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3542,(R (R (R Z4955 u76 76) u87 87) u96 96)⟩,⟨⟨Z691,(R (R Z6740 u68 68) u74 74),Z691,Z691⟩,(R (R Z2479 u40 40) u44 44),Z3829,(R (R (R Z5461 u87 87) u96 96) u120 120)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6993,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,Z2860,(R Z4138 u91 91),(R Z5954 u68 68)⟩,⟨⟨Z1765,(R Z7194 u82 82),Z1765,Z1765⟩,(R u63 Z3266 63),Z4574,(R Z6146 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6199 u82 82),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z7255 u82 82),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,Z3357,(R (R (R Z4740 u72 72) u76 76) u96 96)⟩,⟨⟨(R u1 Z426 1),(R Z6591 u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2321,(R Z7763 u116 116),Z2321,Z2321⟩,Z3635,(R (R Z5055 u76 76) u120 120)⟩,⟨⟨(R u79 Z743 79),(R (R Z6835 u68 68) u94 94),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2541,(R Z3895 u72 72),Z5671⟩,⟨⟨Z1454,(R (R Z7051 u74 74) u82 82),Z1454,Z1454⟩,(R u63 Z3030 63),(R Z4348 u87 87),(R Z6024 u68 68)⟩⟩,⟨⟨⟨Z88,(R Z6234 u83 83),Z88,Z88⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z7296 u83 83) u94 94),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3437,(R (R (R Z4802 u72 72) u87 87) u96 96)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z6667,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u42 Z2360 42),Z3688,(R (R Z5146 u96 96) u124 124)⟩,⟨⟨(R u15 Z766 15),(R (R Z6871 u68 68) u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2652,(R Z4002 u72 72),Z5762⟩,⟨⟨(R (R Z1522 u22 22) u26 26),(R Z7128 u74 74),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,(R u63 Z3140 63),(R (R Z4458 u91 91) u120 120),(R Z6082 u44 44)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6338 u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z7578 u89 89) u94 94),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,Z3498,(R (R Z4866 u72 72) u124 124)⟩,⟨⟨(R u79 Z659 79),(R (R Z6720 u68 68) u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3774,(R (R (R Z5432 u87 87) u91 91) u96 96)⟩,⟨⟨Z934,(R (R Z6906 u82 82) u94 94),Z934,Z934⟩,Z2764,(R (R Z4072 u76 76) u91 91),(R (R Z5869 u120 120) u124 124)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7165 u44 44) u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3235 63),(R Z4534 u96 96),(R (R Z6126 u74 74) u94 94)⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z6522 u94 94) u116 116),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u42 Z2145 42),(R (R Z7727 u94 94) u116 116),(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3575,(R (R (R Z4964 u76 76) u87 87) u124 124)⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R (R Z6745 u68 68) u74 74) u116 116),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,Z2503,Z3854,(R (R Z5471 u87 87) u124 124)⟩,⟨⟨Z1142,Z6999,Z1142,Z1142⟩,(R (R Z2884 u24 24) u40 40),(R Z4147 u96 96),(R (R Z5960 u68 68) u74 74)⟩,⟨⟨Z1789,(R (R Z7223 u82 82) u89 89),Z1789,Z1789⟩,(R u63 Z3270 63),(R Z4638 u120 120),(R (R Z6151 u44 44) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6211 u82 82),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1896 u38 38),(R Z7263 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3378,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R u42 Z463 42),Z6607,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z2342,(R Z7791 u116 116),Z2342,Z2342⟩,Z3644,(R (R Z5100 u87 87) u124 124)⟩,⟨⟨(R u79 Z749 79),(R Z6842 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u49 Z2547 49),Z3954,(R Z5709 u96 96)⟩,⟨⟨Z1467,(R (R Z7064 u74 74) u83 83),Z1467,Z1467⟩,(R (R Z3092 u44 44) u58 58),(R Z4356 u87 87),(R Z6034 u82 82)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6258 u83 83),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z7351 u83 83) u94 94),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3456,(R (R Z4828 u72 72) u91 91)⟩,⟨⟨(R u15 Z619 15),(R (R Z6680 u44 44) u116 116),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u102 Z2376 102),Z3756,(R Z5154 u120 120)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R Z6876 u44 44) u68 68),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,(R Z2670 u20 20),(R Z4012 u72 72),Z5775⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R Z7133 u74 74),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3162 127),(R Z4472 u96 96),(R Z6090 u116 116)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6430 u44 44) u89 89),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u42 Z2089 42),(R Z7593 u89 89),(R u42 Z2089 42),(R u42 Z2089 42)⟩,Z3506,(R (R Z4899 u72 72) u124 124)⟩,⟨⟨Z676,(R (R Z6726 u44 44) u68 68),Z676,Z676⟩,(R u127 (R u79 Z2443 79) 127),Z3800,(R (R (R Z5441 u87 87) u91 91) u124 124)⟩,⟨⟨Z1023,(R (R Z6914 u82 82) u116 116),Z1023,Z1023⟩,(R (R Z2778 u22 22) u38 38),(R Z4084 u76 76),(R Z5882 u74 74)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7177 u82 82) u83 83) u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3244 63),(R (R Z4542 u96 96) u120 120),(R Z6130 u74 74)⟩⟩,⟨⟨⟨(R u15 Z317 15),Z6538,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z2230,(R Z7736 u44 44),Z2230,Z2230⟩,Z3601,(R (R Z5000 u76 76) u124 124)⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z6754 u68 68) u82 82),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,(R u49 Z2514 49),Z3863,(R (R Z5508 u87 87) u124 124)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7028 u44 44) u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2932 49),Z4174,(R Z5970 u68 68)⟩,⟨⟨Z1814,(R (R Z7240 u82 82) u94 94),Z1814,Z1814⟩,(R u63 Z3274 63),(R Z4700 u120 120),(R (R Z6158 u74 74) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6219 u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1923,(R (R Z7278 u44 44) u82 82),Z1923,Z1923⟩,Z3394,(R Z4756 u72 72)⟩,⟨⟨(R u15 Z518 15),Z6614,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2347,(R Z7837 u116 116),Z2347,Z2347⟩,Z3661,Z5128⟩,⟨⟨(R u79 Z757 79),(R Z6846 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u122 (R u113 Z2575 113) 122),(R (R Z3974 u72 72) u76 76),(R (R Z5715 u96 96) u124 124)⟩,⟨⟨(R (R Z1495 u89 89) u94 94),(R (R (R Z7096 u74 74) u89 89) u94 94),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R (R (R Z3097 u28 28) u44 44) u58 58),(R Z4366 u87 87),(R Z6058 u94 94)⟩⟩,⟨⟨⟨Z159,(R Z6278 u83 83),Z159,Z159⟩,⟨(R u102 Z1975 102),(R Z7434 u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3465,(R (R Z4847 u72 72) u124 124)⟩,⟨⟨(R u15 Z632 15),(R Z6691 u116 116),(R u15 Z632 15),(R u15 Z632 15)⟩,(R u102 Z2383 102),Z3761,Z5179⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6884 u74 74) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2707 49),(R Z4036 u72 72),(R Z5784 u124 124)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R Z7141 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3186,Z4500,(R (R Z6102 u74 74) u82 82)⟩⟩,⟨⟨⟨Z247,(R Z6494 u94 94),Z247,Z247⟩,⟨Z2125,(R Z7693 u94 94),Z2125,Z2125⟩,Z3524,(R (R Z4918 u76 76) u120 120)⟩,⟨⟨Z683,(R (R (R Z6731 u68 68) u74 74) u82 82),Z683,Z683⟩,(R (R Z2475 u40 40) u44 44),Z3823,(R Z5450 u87 87)⟩,⟨⟨(R Z1046 u22 22),(R (R Z6987 u44 44) u94 94),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u63 Z2815 63),(R (R Z4110 u76 76) u120 120),Z5915⟩,⟨⟨(R Z1735 u38 38),(R (R (R Z7185 u82 82) u83 83) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u127 Z3253 127),(R Z4550 u96 96),(R Z6136 u74 74)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R Z6552 u44 44),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7744,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3615,(R (R (R Z5009 u76 76) u96 96) u120 120)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u113 Z2525 113),Z3874,(R (R (R Z5606 u91 91) u96 96) u124 124)⟩,⟨⟨(R Z1260 u26 26),(R (R (R Z7040 u74 74) u82 82) u89 89),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2952 113),(R (R Z4320 u87 87) u91 91),(R Z5995 u68 68)⟩,⟨⟨Z1821,(R (R (R Z7245 u82 82) u94 94) u116 116),Z1821,Z1821⟩,Z3318,(R Z4716 u124 124),(R Z6164 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6194 u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1846,(R (R Z7252 u44 44) u82 82),Z1846,Z1846⟩,Z3326,(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u1 Z408 1),Z6564,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z2300,(R Z7759 u44 44),Z2300,Z2300⟩,Z3620,(R Z5020 u76 76)⟩,⟨⟨(R u15 Z739 15),(R (R Z6829 u68 68) u94 94),(R u15 Z739 15),(R u15 Z739 15)⟩,(R u113 Z2534 113),Z3884,(R (R Z5660 u96 96) u120 120)⟩,⟨⟨(R Z1366 u28 28),(R (R (R Z7048 u44 44) u74 74) u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u63 Z3023 63),(R Z4332 u87 87),(R (R Z6018 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6226 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u102 Z1955 102),(R (R Z7287 u82 82) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3417,(R (R Z4766 u72 72) u124 124)⟩,⟨⟨Z567,(R Z6654 u44 44),Z567,Z567⟩,(R u42 Z2354 42),Z3680,(R Z5140 u96 96)⟩,⟨⟨(R u15 Z763 15),(R (R Z6860 u68 68) u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u49 Z2598 49),(R (R Z3992 u72 72) u87 87),(R Z5749 u96 96)⟩,⟨⟨Z1510,(R (R Z7124 u74 74) u94 94),Z1510,Z1510⟩,(R u63 Z3136 63),(R Z4440 u91 91),Z6071⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6310,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z7450 u116 116),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,Z3493,(R (R (R Z4857 u72 72) u96 96) u124 124)⟩,⟨⟨(R u79 Z648 79),(R (R Z6713 u68 68) u74 74),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z2397 u106 106),Z3767,(R Z5191 u120 120)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z6897 u74 74),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,(R u113 Z2745 113),(R Z4046 u72 72),Z5824⟩,⟨⟨Z1659,(R (R Z7160 u74 74) u116 116),Z1659,Z1659⟩,(R u122 Z3220 122),(R Z4516 u96 96),(R Z6110 u74 74)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z6515 u44 44) u94 94),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z2135,(R (R Z7723 u44 44) u94 94),Z2135,Z2135⟩,Z3543,(R (R Z4956 u76 76) u87 87)⟩,⟨⟨Z692,(R (R Z6742 u68 68) u74 74),Z692,Z692⟩,(R u104 Z2491 104),Z3830,(R (R (R Z5462 u87 87) u96 96) u124 124)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6996 u44 44),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,Z2870,(R Z4140 u91 91),(R Z5955 u68 68)⟩,⟨⟨Z1786,(R (R Z7199 u82 82) u116 116),Z1786,Z1786⟩,(R u63 Z3267 63),(R Z4578 u120 120),(R Z6147 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6202 u82 82),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1892 u38 38),(R (R Z7260 u44 44) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3359,(R (R Z4743 u72 72) u76 76)⟩,⟨⟨(R u65 Z447 65),Z6595,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2326,(R Z7766 u116 116),Z2326,Z2326⟩,Z3639,(R (R Z5056 u76 76) u124 124)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u49 Z2542 49),Z3903,Z5704⟩,⟨⟨Z1455,(R (R (R Z7057 u74 74) u83 83) u94 94),Z1455,Z1455⟩,(R u63 Z3031 63),(R Z4350 u87 87),(R Z6030 u74 74)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6242 u83 83) u89 89),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R (R Z7321 u83 83) u89 89) u94 94),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3439,(R (R Z4808 u72 72) u87 87)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z6674 u44 44),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u42 Z2361 42),Z3733,Z5149⟩,⟨⟨(R u15 Z767 15),(R Z6872 u68 68),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2658,(R Z4004 u72 72),Z5763⟩,⟨⟨(R (R Z1525 u22 22) u26 26),(R Z7129 u74 74),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u127 Z3152 127),(R (R Z4460 u91 91) u120 120),(R Z6083 u44 44)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z6406 u89 89) u94 94),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R (R Z7585 u89 89) u94 94) u116 116),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,Z3500,(R Z4867 u72 72)⟩,⟨⟨(R u79 Z660 79),(R Z6721 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3793,(R (R Z5438 u87 87) u91 91)⟩,⟨⟨Z935,(R Z6907 u82 82),Z935,Z935⟩,(R Z2775 u22 22),(R Z4076 u76 76),(R Z5870 u120 120)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7167 u74 74) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3238 63),(R Z4536 u96 96),(R (R Z6127 u74 74) u94 94)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z6526 u94 94),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u42 Z2154 42),(R Z7728 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3579,(R (R Z4979 u76 76) u91 91)⟩,⟨⟨(R Z719 u74 74),(R (R Z6746 u68 68) u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u49 Z2509 49),Z3858,(R (R Z5501 u87 87) u124 124)⟩,⟨⟨Z1145,(R Z7006 u116 116),Z1145,Z1145⟩,Z2912,(R Z4148 u96 96),(R (R Z5962 u68 68) u82 82)⟩,⟨⟨Z1808,(R (R Z7225 u82 82) u89 89),Z1808,Z1808⟩,(R u63 Z3271 63),(R Z4640 u120 120),(R Z6154 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6214 u44 44) u82 82),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1897,(R (R Z7267 u44 44) u82 82),Z1897,Z1897⟩,Z3380,(R (R (R Z4749 u72 72) u76 76) u124 124)⟩,⟨⟨(R u42 Z472 42),(R Z6609 u44 44),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z2343,(R Z7794 u116 116),Z2343,Z2343⟩,Z3645,(R Z5115 u91 91)⟩,⟨⟨(R u79 Z750 79),(R (R Z6843 u44 44) u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u49 Z2548 49),(R Z3963 u120 120),(R Z5712 u96 96)⟩,⟨⟨Z1470,(R (R Z7071 u74 74) u94 94),Z1470,Z1470⟩,(R (R (R Z3094 u28 28) u44 44) u58 58),(R (R Z4358 u87 87) u120 120),(R Z6038 u83 83)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6262 u83 83),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z7357 u44 44) u83 83),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3460,(R (R Z4833 u72 72) u91 91)⟩,⟨⟨(R u15 Z621 15),(R Z6682 u44 44),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2377,Z3758,Z5156⟩,⟨⟨Z811,(R (R Z6878 u68 68) u116 116),Z811,Z811⟩,(R Z2671 u20 20),(R Z4020 u72 72),Z5779⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7134 u74 74) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z3164 127),Z4476,(R Z6091 u116 116)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6434 u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z2099,(R (R Z7594 u89 89) u116 116),Z2099,Z2099⟩,Z3517,(R Z4909 u76 76)⟩,⟨⟨Z677,(R Z6727 u68 68),Z677,Z677⟩,(R u127 (R u79 Z2446 79) 127),Z3810,(R (R Z5442 u87 87) u91 91)⟩,⟨⟨Z1038,(R Z6915 u82 82),Z1038,Z1038⟩,(R (R Z2779 u22 22) u38 38),(R Z4092 u76 76),(R Z5883 u74 74)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7178 u82 82) u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3247 63),(R (R Z4544 u96 96) u120 120),(R Z6131 u74 74)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z6539,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z2240,Z7737,Z2240,Z2240⟩,Z3602,(R Z5001 u76 76)⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z6755 u68 68) u82 82),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,(R u49 Z2515 49),Z3864,(R (R Z5598 u91 91) u96 96)⟩,⟨⟨Z1247,(R Z7029 u44 44),Z1247,Z1247⟩,(R u122 (R u113 Z2940 113) 122),Z4176,(R (R Z5986 u68 68) u94 94)⟩,⟨⟨Z1815,(R (R Z7242 u82 82) u94 94),Z1815,Z1815⟩,(R u127 Z3293 127),(R Z4704 u124 124),(R (R Z6159 u74 74) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6221 u82 82) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7279 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3395,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R u15 Z519 15),Z6615,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2348,(R Z7840 u116 116),Z2348,Z2348⟩,Z3663,Z5134⟩,⟨⟨(R u15 Z759 15),(R (R Z6851 u44 44) u68 68),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2594,(R (R Z3975 u72 72) u76 76),(R Z5716 u96 96)⟩,⟨⟨(R (R Z1496 u89 89) u94 94),(R (R Z7097 u74 74) u89 89),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z3124,(R Z4424 u91 91),Z6062⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6282 u83 83) u116 116),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1977,(R (R Z7441 u94 94) u116 116),Z1977,Z1977⟩,Z3467,(R Z4848 u72 72)⟩,⟨⟨(R u15 Z634 15),Z6694,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u102 Z2388 102),Z3762,Z5183⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6890 u74 74) u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2717 49),(R (R Z4038 u72 72) u120 120),Z5785⟩,⟨⟨(R (R Z1628 u24 24) u28 28),(R (R Z7142 u74 74) u116 116),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,Z3192,(R Z4502 u120 120),(R (R Z6103 u74 74) u82 82)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z6495 u94 94),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z2130 u106 106),(R (R Z7694 u94 94) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3536,(R (R Z4919 u76 76) u124 124)⟩,⟨⟨Z688,(R (R (R Z6737 u68 68) u74 74) u94 94),Z688,Z688⟩,(R (R Z2476 u40 40) u44 44),Z3826,(R (R Z5452 u87 87) u124 124)⟩,⟨⟨(R Z1048 u22 22),(R (R Z6989 u94 94) u116 116),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u63 Z2821 63),(R (R Z4112 u76 76) u120 120),Z5939⟩,⟨⟨(R u102 Z1750 102),(R (R Z7186 u82 82) u83 83),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u127 Z3256 127),(R Z4552 u96 96),(R Z6138 u74 74)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),Z6555,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7745 u116 116),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3616,(R (R (R Z5010 u76 76) u96 96) u124 124)⟩,⟨⟨(R u15 Z731 15),(R (R Z6762 u68 68) u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u113 Z2526 113),Z3875,(R (R Z5607 u91 91) u96 96)⟩,⟨⟨Z1355,(R (R (R Z7042 u74 74) u82 82) u94 94),Z1355,Z1355⟩,(R u113 Z2955 113),(R Z4322 u87 87),(R Z5998 u68 68)⟩,⟨⟨Z1822,(R (R Z7246 u82 82) u94 94),Z1822,Z1822⟩,Z3319,(R (R Z4722 u120 120) u124 124),(R (R Z6170 u82 82) u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6195 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u104 Z1849 104),(R Z7253 u82 82),(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z3328,(R (R (R Z4736 u72 72) u76 76) u87 87)⟩,⟨⟨(R u1 Z414 1),Z6571,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2318,(R (R Z7760 u44 44) u116 116),Z2318,Z2318⟩,Z3632,(R Z5032 u76 76)⟩,⟨⟨(R u15 Z741 15),(R (R Z6831 u68 68) u94 94),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u113 Z2537 113),Z3885,(R (R Z5661 u96 96) u124 124)⟩,⟨⟨Z1447,(R (R Z7049 u74 74) u82 82),Z1447,Z1447⟩,(R u63 Z3024 63),(R Z4340 u87 87),(R (R Z6019 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6227 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u102 Z1957 102),(R Z7288 u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3418,(R Z4767 u72 72)⟩,⟨⟨Z576,(R Z6656 u44 44),Z576,Z576⟩,(R u42 Z2355 42),Z3684,(R Z5144 u96 96)⟩,⟨⟨(R u15 Z764 15),(R Z6861 u68 68),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u49 Z2609 49),(R (R Z3998 u72 72) u91 91),(R (R Z5751 u96 96) u120 120)⟩,⟨⟨Z1516,(R (R (R Z7125 u74 74) u94 94) u116 116),Z1516,Z1516⟩,(R u63 Z3137 63),(R Z4452 u91 91),Z6078⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6330 u44 44),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z7451,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,Z3495,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R u79 Z656 79),(R (R Z6714 u68 68) u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2401,Z3769,(R Z5192 u124 124)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z6899 u74 74),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2753,(R Z4052 u76 76),Z5828⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7163 u44 44) u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z3227 u94 94),(R Z4522 u96 96),(R Z6112 u74 74)⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),(R Z6518 u94 94),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u42 Z2141 42),(R (R (R Z7724 u44 44) u94 94) u116 116),(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3553,(R (R Z4958 u76 76) u87 87)⟩,⟨⟨Z694,(R (R (R Z6743 u44 44) u68 68) u74 74),Z694,Z694⟩,(R u104 Z2497 104),Z3831,(R (R Z5463 u87 87) u96 96)⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z6997,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,(R Z2880 u40 40),Z4142,(R (R Z5958 u68 68) u74 74)⟩,⟨⟨Z1787,(R (R (R Z7216 u82 82) u89 89) u94 94),Z1787,Z1787⟩,(R u63 Z3268 63),(R Z4580 u120 120),(R Z6148 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6203 u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1893 u38 38),(R Z7261 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3372,(R (R Z4746 u72 72) u76 76)⟩,⟨⟨(R u65 Z450 65),Z6596,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2328,Z7783,Z2328,Z2328⟩,Z3641,(R (R Z5089 u87 87) u91 91)⟩,⟨⟨(R u79 Z746 79),(R (R Z6837 u68 68) u94 94),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u49 Z2544 49),(R Z3930 u96 96),(R Z5706 u120 120)⟩,⟨⟨Z1464,(R (R Z7058 u74 74) u83 83),Z1464,Z1464⟩,(R u127 Z3056 127),(R Z4352 u87 87),(R Z6031 u74 74)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6250 u83 83) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z7343 u83 83) u94 94),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3446,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z6675 u44 44),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z2364,Z3735,Z5152⟩,⟨⟨(R u15 Z768 15),(R (R Z6874 u44 44) u68 68),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2664,(R (R Z4006 u72 72) u96 96),Z5764⟩,⟨⟨(R (R Z1526 u22 22) u26 26),(R Z7131 u74 74),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,(R u127 Z3153 127),(R (R Z4464 u91 91) u124 124),Z6086⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6410 u89 89),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z2083,(R (R Z7586 u89 89) u94 94),Z2083,Z2083⟩,Z3501,(R (R Z4895 u72 72) u120 120)⟩,⟨⟨Z669,(R Z6722 u68 68),Z669,Z669⟩,(R u63 (R u15 Z2421 15) 63),Z3794,(R (R Z5439 u87 87) u91 91)⟩,⟨⟨(R Z940 u20 20),(R Z6908 u82 82),(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2776 u22 22) u38 38),(R (R Z4078 u76 76) u96 96),(R (R Z5872 u120 120) u124 124)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R Z7168 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3239 63),(R Z4538 u96 96),(R (R Z6128 u74 74) u94 94)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z6527 u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z2189,(R (R Z7730 u94 94) u116 116),Z2189,Z2189⟩,Z3589,(R (R (R Z4980 u76 76) u91 91) u96 96)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R (R Z6748 u68 68) u82 82) u83 83),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,(R u49 Z2510 49),Z3860,(R (R Z5504 u87 87) u124 124)⟩,⟨⟨(R Z1151 u24 24),(R Z7011 u44 44),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u49 Z2927 49),Z4152,(R (R Z5963 u68 68) u82 82)⟩,⟨⟨Z1812,(R (R Z7238 u82 82) u94 94),Z1812,Z1812⟩,(R u63 Z3272 63),(R Z4644 u124 124),(R Z6155 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6215 u44 44) u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u102 Z1899 102),(R (R Z7269 u82 82) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3392,(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R Z480 u26 26),(R Z6610 u44 44),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z2344,(R (R Z7809 u44 44) u116 116),Z2344,Z2344⟩,Z3649,(R (R Z5116 u91 91) u96 96)⟩,⟨⟨(R u79 Z752 79),(R Z6844 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u49 Z2551 49),(R Z3966 u124 124),(R Z5713 u96 96)⟩,⟨⟨Z1471,(R Z7072 u74 74),Z1471,Z1471⟩,(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R Z4362 u87 87) u124 124),Z6042⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6270 u83 83),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u102 Z1967 102),(R Z7360 u83 83),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z3463,(R (R Z4838 u72 72) u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z6683 u44 44),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2378,Z3759,Z5168⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6879 u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2700,(R Z4032 u72 72),(R Z5780 u120 120)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R Z7135 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3166 127),Z4496,Z6094⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6438 u89 89) u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z2102,(R Z7595 u89 89),Z2102,Z2102⟩,Z3519,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z681,(R (R Z6728 u68 68) u116 116),Z681,Z681⟩,(R u127 (R u79 Z2447 79) 127),Z3813,(R (R Z5443 u87 87) u96 96)⟩,⟨⟨(R Z1044 u22 22),(R (R Z6929 u83 83) u116 116),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u102 (R u86 Z2799 86) 102),(R Z4104 u76 76),(R Z5887 u82 82)⟩,⟨⟨Z1712,(R (R Z7179 u82 82) u83 83),Z1712,Z1712⟩,(R u127 Z3249 127),(R (R Z4546 u96 96) u124 124),(R Z6132 u74 74)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),Z6547,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z2241,Z7739,Z2241,Z2241⟩,Z3613,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u49 Z2518 49),Z3866,(R (R Z5604 u91 91) u96 96)⟩,⟨⟨Z1248,(R Z7031 u116 116),Z1248,Z1248⟩,(R u122 (R u113 Z2943 113) 122),(R Z4178 u120 120),(R Z5990 u68 68)⟩,⟨⟨Z1817,(R (R (R Z7243 u44 44) u82 82) u94 94),Z1817,Z1817⟩,(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z4710 u120 120),(R Z6162 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6222 u82 82) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z7283 u44 44) u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3397,(R Z4758 u72 72)⟩,⟨⟨(R u15 Z524 15),(R Z6618 u116 116),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u42 Z2349 42),(R (R Z7843 u44 44) u116 116),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3665,(R Z5135 u120 120)⟩,⟨⟨(R u15 Z760 15),(R Z6852 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u49 Z2595 49),(R Z3978 u72 72),(R (R Z5730 u96 96) u124 124)⟩,⟨⟨(R Z1497 u94 94),(R (R Z7118 u74 74) u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u63 Z3125 63),(R (R Z4426 u91 91) u96 96),Z6063⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6286 u83 83),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z2001 u40 40),Z7445,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3488,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨Z643,Z6695,Z643,Z643⟩,(R u102 Z2389 102),Z3763,Z5186⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6891 u74 74),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u49 Z2719 49),(R (R Z4040 u72 72) u120 120),(R (R Z5786 u120 120) u124 124)⟩,⟨⟨(R Z1629 u28 28),(R (R Z7147 u44 44) u74 74),(R Z1629 u28 28),(R Z1629 u28 28)⟩,Z3197,(R Z4504 u120 120),(R (R Z6104 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z6502 u94 94),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z2131 u106 106),(R Z7695 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3539,(R Z4920 u76 76)⟩,⟨⟨Z689,(R (R Z6738 u68 68) u74 74),Z689,Z689⟩,(R Z2477 u44 44),Z3827,(R (R Z5454 u87 87) u96 96)⟩,⟨⟨(R Z1075 u87 87),(R Z6990 u94 94),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u63 Z2826 63),(R (R Z4116 u76 76) u124 124),(R Z5943 u116 116)⟩,⟨⟨(R u102 Z1751 102),(R (R Z7191 u82 82) u94 94),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u127 Z3263 127),Z4560,(R Z6139 u74 74)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R Z6559 u116 116),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7746,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3617,(R (R Z5011 u76 76) u96 96)⟩,⟨⟨(R u15 Z732 15),(R (R Z6782 u68 68) u94 94),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u113 Z2528 113),Z3879,(R Z5616 u91 91)⟩,⟨⟨Z1356,(R (R Z7043 u74 74) u82 82),Z1356,Z1356⟩,(R u122 (R u90 Z2998 90) 122),(R (R Z4326 u87 87) u96 96),(R Z5999 u68 68)⟩,⟨⟨Z1828,(R Z7248 u82 82),Z1828,Z1828⟩,Z3320,(R (R Z4724 u120 120) u124 124),(R Z6174 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14860 ok14860)
