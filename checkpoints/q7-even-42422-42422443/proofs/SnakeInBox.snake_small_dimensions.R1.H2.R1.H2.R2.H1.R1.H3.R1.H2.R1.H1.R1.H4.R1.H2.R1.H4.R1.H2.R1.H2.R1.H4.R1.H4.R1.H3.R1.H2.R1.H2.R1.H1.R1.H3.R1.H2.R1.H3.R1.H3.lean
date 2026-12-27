import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s30286 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 2214830097) (lf 981870486713892892) (lf 2214830097) (lf 2214830097)) (node (lf 7047094341) (lf 981902372551442516) (lf 7047094341) (lf 7047094341)) (node (lf 7449976939) (lf 129753513033766) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3195205) (lf 10403029131) (lf 10403029131)) (node (lf 129205167055019) (lf 8855256902879259574312) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297806) (lf 14966931530) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014928) (lf 134153707094086) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013707411) (lf 3375481) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 981897974504865836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 8559919828922833928200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 8117513256112264724548) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 1116971880478507024) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 1080977167783411764) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 107761535320076) (lf 1925349) (lf 1925349)) (lf 139105067049149))) (node (node (node (lf 1409359877) (lf 3326231) (lf 1409359877) (lf 1409359877)) (node (lf 1376388) (lf 1134992876326256668) (lf 1376388) (lf 1376388)) (node (lf 12175328519691862294538) (lf 1004379691844468744) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 7305793452179133595690) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997286160605188) (lf 3490127) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971407) (lf 981877083783987240) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948497) (lf 16376127604) (lf 16174948497) (lf 16174948497)) (node (lf 16577880275) (lf 134154915053656) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 864770297587589136) (lf 10537312403) (lf 10537312403)) (node (lf 11511308769138242404392) (lf 864786790262145070) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1794139) (lf 101164197019656) (lf 1794139) (lf 1794139)) (node (lf 141303956283609) (lf 9003056058540317540434) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85835946946058649289785356) (lf 7084369458605781860368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 8043645207327418089526) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 8560036929110215540756) (lf 15638241477) (lf 15638241477)) (lf 9445872510601273245884))) (node (node (node (lf 2617434119) (lf 3326251) (lf 2617434119) (lf 2617434119)) (node (lf 127004935774343) (lf 927827290783072284) (lf 127004935774343) (lf 127004935774343)) (node (lf 14832771269) (lf 14966489108) (lf 14832771269) (lf 14832771269)) (node (lf 1135039063399416036) (lf 107764488110136) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956875) (lf 3318163) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 1116988373152940076) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089988771729391762) (lf 1004411581708681284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 7969876246530466807864) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 981890277923356707) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 8855301942174068244526) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 8560117987306438590472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8389615731)) (node (node (lf 103914386137229) (lf 9150512881256066826256) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231119008) (lf 1080966172667183162) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 7231952420594004721684) (lf 16577798375) (lf 16577798375)) (lf 2056383))) (node (node (node (lf 1140924421) (lf 3277113) (lf 1140924421) (lf 1140924421)) (node (lf 12416524455) (lf 981877083783659560) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 12819185706) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 129754989428796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512712200) (lf 3244397) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11363716799950966136882) (lf 1080963973643681836) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327403610133) (lf 1004421477716131914) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896951) (lf 9002893916859104002108) (lf 7986896951) (lf 7986896951))) (node (node (lf 828750302433935496) (lf 6862945479326081286160) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738222026781) (lf 1116992771199516724) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 7969930263337716285448) (lf 1827035) (lf 1827035)) (lf 68727732084829)) (node (node (lf 1319067) (lf 6715371533333206204444) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 8855401031261475225664) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161833) (lf 9002956945263654748180) (lf 7584161833) (lf 7584161833)) (lf 8657969217)))) (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 270353) (lf 783712100559470620) (lf 270353) (lf 270353)) (node (lf 7046995977) (lf 1080983764853276756) (lf 7046995977) (lf 7046995977)) (node (lf 7449960523) (lf 8707908129171172032550) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 128655344099466) (lf 8855274917277769089064) (lf 128655344099466) (lf 128655344099466)) (node (lf 663631) (lf 14094426194) (lf 663631) (lf 663631)) (node (lf 1153054011731804368) (lf 118761215164496) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 131948912214060) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 7231790284410349322248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 8560280149878373056580) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111115) (lf 783705505637187600) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 131948912214068) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 120955675049996) (lf 1990887) (lf 1990887)) (lf 141304224653533))) (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 1867908) (lf 7084387479601361141788) (lf 1867908) (lf 1867908)) (node (lf 15772377291) (lf 1004406080123928584) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 101167015591986) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720901) (lf 3277139) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 8855401018067335692328) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 47834460741651) (lf 1099000916571226162) (lf 47834460741651) (lf 47834460741651)) (node (lf 16309182643) (lf 129757942218856) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 85767544397852) (lf 3691175955) (lf 3691175955)) (node (lf 12416639145) (lf 7084369475098456277038) (lf 12416639145) (lf 12416639145)) (node (lf 51133398212635) (lf 111059801817096) (lf 51133398212635) (lf 51133398212635)) (lf 136905641107641)) (node (node (lf 86322065875085) (lf 7084387473004291375120) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 981884780365381686) (lf 1581121) (lf 1581121)) (node (lf 1941733) (lf 103364025614356) (lf 1941733) (lf 1941733)) (lf 1007735))) (node (node (node (lf 11208302727) (lf 3506479) (lf 11208302727) (lf 11208302727)) (node (lf 1035923583082487942) (lf 1080949679992766492) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832771213) (lf 1004417076045676564) (lf 14832771213) (lf 14832771213)) (node (lf 7584211023) (lf 115461069619256) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3473761) (lf 11745222795) (lf 11745222795)) (node (lf 133053390676114) (lf 105557411659820) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327403610195) (lf 1004421477313478724) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187076642734132) (lf 7969885253729721565240) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416376969) (lf 6198808649475800924176) (lf 12416376969) (lf 12416376969)) (node (lf 103916399583387) (lf 963865983540953134) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869853) (lf 8560136001704948105224) (lf 6241869853) (lf 6241869853)) (lf 8255135803)) (node (node (lf 6936696433977169445004) (lf 1080943082922999824) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 9298276008120105762874) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 7231970434992514236436) (lf 16040911015) (lf 16040911015)) (lf 1958111))) (node (node (node (lf 11342520455) (lf 3391803) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402121) (lf 7084333443002902364200) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300615) (lf 1004413778987139114) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991999184976) (lf 114362363281476) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 720655664502898824) (lf 3375473) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 981886979388424236) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1099000918584492112) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 8560226102284798001212) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878685320429704) (lf 7895963147455695224848) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723570860085) (lf 963872580610506804) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337443753328720) (lf 8560262102494514708488) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 68727329366077)) (node (node (lf 1826977) (lf 8043537106642709839900) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 9298140903429819285568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 9003056024455457079316) (lf 132506789404841) (lf 132506789404841)) (lf 17249050817)))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 8855220867485170778140) (lf 12953329821) (lf 12953329821)) (node (lf 7047159817) (lf 1135039055815114836) (lf 7047159817) (lf 7047159817)) (node (lf 16846266603) (lf 107763548586026) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 7896071247040891846696) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465169) (lf 14765514844) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 134154378182736) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 1080981565829988396) (lf 35737953558569) (lf 35737953558569)) (node (lf 729175) (lf 91268592222216) (lf 729175) (lf 729175)) (node (lf 113643749955257345633878072) (lf 9003074065242245660740) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537051025421) (lf 837748699420852240) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135012671898730652) (lf 1135024762163740724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 7674647252368028483596) (lf 7315726437) (lf 7315726437)) (lf 139104664527037))) (node (node (node (lf 13221568645) (lf 3162407) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 9297996768450533867548) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832771275) (lf 1004413776705437704) (lf 14832771275) (lf 14832771275)) (node (lf 13429788193594314358828) (lf 114361155321906) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 702640716170477700) (lf 3359063) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284441139) (lf 9298239969427482083368) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 1004410481660166204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 8560172053591711318066) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237139) (lf 95663149137955) (lf 1237139) (lf 1237139)) (node (lf 16711688377) (lf 7084387489496965791790) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139091) (lf 120955406614536) (lf 138003542139091) (lf 138003542139091)) (lf 136904835801273)) (node (node (lf 121506572230797) (lf 864770298930003984) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 8855401025763917086774) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 115458653700116) (lf 1892455) (lf 1892455)) (lf 2105595))) (node (node (node (lf 11208417415) (lf 3326259) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 9150666010240467468316) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906414733) (lf 1099000914557960212) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 129754720993336) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3162467) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864371) (lf 119852807651372) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 1004413780866187334) (lf 64327135158341) (lf 64327135158341)) (node (lf 138555110105330) (lf 9002947957855609290808) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14563942549) (lf 7084252365015470014480) (lf 14563942549) (lf 14563942549)) (node (lf 7010609527555859234970) (lf 1135002771931168814) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820701) (lf 7969876220142187741192) (lf 6241820701) (lf 6241820701)) (lf 16980598971)) (node (node (lf 8117414155484147122316) (lf 9150566924451595370512) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 8117450179329202356244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 8658067577))) (node (node (node (lf 756683911430455428) (lf 3375425) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128105521160329) (lf 864783491727261736) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858267791) (lf 12819300408) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132188991568) (lf 127556503011396) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 936836693155233928) (lf 3482023) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424633258023) (lf 927847081589604396) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587207) (lf 1062972122102333528) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 7674737355146901635140) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378251) (lf 9297915697060171284496) (lf 1946378251) (lf 1946378251)) (node (lf 35738221977645) (lf 927847081589604404) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337443484827680) (lf 8559955859918876213260) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 114852675792889672658288700)) (node (node (lf 1826971) (lf 783712100156801052) (lf 1826971) (lf 1826971)) (node (lf 4765294601) (lf 981897974504915022) (lf 4765294601) (lf 4765294601)) (node (lf 136904835899561) (lf 101166210285606) (lf 136904835899561) (lf 136904835899561)) (lf 1157563659344281792)))) (node (node (node (node (lf 1204363) (lf 3178773) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 864776894657495068) (lf 319523) (lf 319523)) (node (lf 12101532535098593280008) (lf 9150666044325327929434) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16040943787) (lf 127554758180906) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887580933094851559428) (lf 3342667) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 9298023796645367906344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965201) (lf 15571083368) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 134154512400466) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 1117024657037197356) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 7231889363602151653384) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456473) (lf 9002983994349209714758) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537050976269) (lf 981863889644191760) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 1117024657037197364) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 8560172032700990390284) (lf 7315693637) (lf 7315693637)) (lf 9445872513900345131196))) (node (node (node (lf 1220741) (lf 3506473) (lf 1220741) (lf 1220741)) (node (lf 96218610196615) (lf 8043645193033766928412) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463941) (lf 12818939916) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091621) (lf 127555295051826) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3490135) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 837765192095219756) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 1004418178241675324) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 8560136028093227171896) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159251) (lf 136347495456820) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 9150422825756193669166) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 6789203534629336137736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9187586568371679461560)) (node (node (lf 121506840682645) (lf 9298023783451228373008) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118368) (lf 8855301948771138011194) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274535) (lf 129752305074196) (lf 7047274535) (lf 7047274535)) (lf 2105535))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 1333096278779019272) (lf 819747494782402600) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1062963874826322060) (lf 1004417077253636134) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943791) (lf 114361826410556) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907356971112272592904) (lf 3342691) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538930286613) (lf 837769590141796396) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672078421) (lf 1004423676470984774) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023543) (lf 7674728343549600366652) (lf 2023543) (lf 2023543))) (node (node (lf 12416458889) (lf 756683905188560912) (lf 12416458889) (lf 12416458889)) (node (lf 9224227823600260169882) (lf 837769590141796404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 7674737322161552801800) (lf 14832853149) (lf 14832853149)) (lf 16846250171)) (node (node (lf 221207) (lf 9298275985030361579536) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 1080969471202066496) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 8560199058696801173524) (lf 62129454227497) (lf 62129454227497)) (lf 8658034801))) (node (node (node (lf 5033271307) (lf 3506497) (lf 5033271307) (lf 5033271307)) (node (lf 58827831894059) (lf 1116985074618105896) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717199) (lf 13154902084) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419347177) (lf 118760544075846) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570207763) (lf 3277173) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1080969471201902636) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 76974940848136) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 8560199085085080240196) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 864770297587662864) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311917) (lf 1080969471201902644) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 93467883945996) (lf 942183) (lf 942183)) (lf 139105067245789)) (node (node (lf 1564815) (lf 864776894657429532) (lf 1564815) (lf 1564815)) (node (lf 7047159879) (lf 9150566958536455831630) (lf 7047159879) (lf 7047159879)) (node (lf 1117020816129425576) (lf 115459861659686) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3227907))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 4362346525) (lf 1080949679992438812) (lf 4362346525) (lf 4362346525)) (node (lf 5436383241) (lf 1080981565829988436) (lf 5436383241) (lf 5436383241)) (node (lf 8255283307) (lf 134151559610406) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 102266259726474) (lf 9150404808059149271080) (lf 102266259726474) (lf 102266259726474)) (node (lf 8781650092566125265038) (lf 13959299135) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837160) (lf 127556905664586) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1080977167783411756) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 81372987424776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 8560235113882099269700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 1134986279256424464) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 1117005965339246644) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 108861046964236) (lf 1990885) (lf 1990885)) (lf 141304224719085))) (node (node (node (lf 4630585349) (lf 3391773) (lf 4630585349) (lf 4630585349)) (node (lf 1867944) (lf 7084369465202851627036) (lf 1867944) (lf 1867944)) (node (lf 14698537163) (lf 1004384089891045384) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 7453367404769078444074) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321394720907) (lf 3539279) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 1080956277062533160) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422773392) (lf 16376389748) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880243) (lf 127558113624156) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 864770297789153296) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719529) (lf 95663149187118) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 103363220307976) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 9003056061838852423768) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127537679366701088780) (lf 819734302656217104) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 8855301946572114755638) (lf 1564859) (lf 1564859)) (node (lf 1908965) (lf 93468420816916) (lf 1908965) (lf 1908965)) (lf 1056891))) (node (node (node (lf 4765048839) (lf 3457325) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 8043708243428550230044) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906513093) (lf 1004410478975811604) (lf 15906513093) (lf 15906513093)) (node (lf 1957999) (lf 108863999754296) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3375457) (lf 9731956871) (lf 9731956871)) (node (lf 102266796662930) (lf 1135002771930857516) (lf 102266796662930) (lf 102266796662930)) (node (lf 1089990970752647314) (lf 1004413780731969604) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582258228) (lf 8560172056890246201400) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10134659209) (lf 981890277923381312) (lf 10134659209) (lf 10134659209)) (node (lf 103916399648939) (lf 9150449847353957941294) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 7231970428395444469768) (lf 1810525) (lf 1810525)) (lf 8389615723)) (node (node (lf 121506572181645) (lf 9298086833846011674640) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 1135009369000935482) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 7674674278363839266836) (lf 15638257863) (lf 15638257863)) (lf 2023663))) (node (node (node (lf 2751537157) (lf 3309881) (lf 2751537157) (lf 2751537157)) (node (lf 11342766217) (lf 1080956277062205480) (lf 11342766217) (lf 11342766217)) (node (lf 44535523139655) (lf 14966669354) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 134153036005436) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 3309933) (lf 114908697059469) (lf 114908697059469)) (node (lf 11363716799950764785684) (lf 1116992771199516716) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327672045637) (lf 1099000918181838922) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 7674737350748855124028) (lf 7986667575) (lf 7986667575))) (node (node (lf 972865490509791368) (lf 7084306408210998558736) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723839311931) (lf 1135007169977434164) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 8560226073697495678984) (lf 1827031) (lf 1827031)) (lf 68727732019293)) (node (node (lf 1319063) (lf 6862945485923151052828) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 9298122889031309770816) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032745) (lf 8560280123490093989908) (lf 8121032745) (lf 8121032745)) (lf 1056833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 532513) (lf 6862972507520915324956) (lf 532513) (lf 532513)) (node (lf 7047159889) (lf 1117012562409111636) (lf 7047159889) (lf 7047159889)) (node (lf 8255266891) (lf 97867943788586) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476885643) (lf 3162439) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064422538) (lf 9150422822457658785832) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7583965263) (lf 14966997074) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597586640) (lf 120960238452816) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 136347495596076) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 9003002007648207601732) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373275) (lf 8855220860888101011472) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 136347495596084) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 127552744914956) (lf 1990891) (lf 1990891)) (lf 141304224653501))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 837755298235498524) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 882810539452432392) (lf 14698504331) (lf 14698504331)) (node (lf 13429734148749317144620) (lf 103366038880306) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731940485) (lf 3293523) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664227982) (lf 8855419032465845207080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026200147) (lf 1004410481391730744) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 134155988795496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 85767544659996) (lf 5838659603) (lf 5838659603)) (node (lf 16711622839) (lf 819750795330633774) (lf 16711622839) (lf 16711622839)) (node (lf 12765696388745191374922) (lf 114358336749576) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 141303956185305)) (node (node (lf 103914386186389) (lf 837748701165731856) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 1080963973643927606) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 107762072190996) (lf 16443547845) (lf 16443547845)) (lf 1007727))) (node (node (node (lf 13355786375) (lf 3522863) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981128999046) (lf 1116978477548601372) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906513037) (lf 1004418175557320724) (lf 15906513037) (lf 15906513037)) (node (lf 7584210991) (lf 118759604551736) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3490145) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322962) (lf 113254932578348) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51132995625029) (lf 1004423676336767044) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 8560181064089500958776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14563860617) (lf 702640709660016656) (lf 14563860617) (lf 14563860617)) (node (lf 138001394393259) (lf 981880382318870574) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 7305793433487435923464) (lf 51133398294557) (lf 51133398294557)) (lf 16980599027)) (node (node (lf 8117288054694580748428) (lf 1116971880478834704) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 927847081992372288) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 9002857866071852417044) (lf 16577781959) (lf 16577781959)) (lf 1958079))) (node (node (node (lf 9731907717) (lf 3440955) (lf 9731907717) (lf 9731907717)) (node (lf 12416524425) (lf 783718699776720936) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967755) (lf 1004421475568648234) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488510992464) (lf 115461874925636) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674566190327676371080) (lf 3408241) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339772698647) (lf 1080966172666970156) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1004421478253002834) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 9002956967253887303740) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878685320413320) (lf 8043537100045640073232) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 33539064438813) (lf 1080966172666970164) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585317652275527712) (lf 9002983960264349253640) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 68727329235005)) (node (node (lf 1269911) (lf 8855193845887406506012) (lf 1269911) (lf 1269911)) (node (lf 5436399685) (lf 9150666030031676768320) (lf 5436399685) (lf 5436399685)) (node (lf 136904835915945) (lf 93469628776486) (lf 136904835915945) (lf 136904835915945)) (lf 17249018097)))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 1597573) (lf 1597573)) (node (lf 1319057) (lf 9150368772665060474908) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593296452) (lf 1135043453861691476) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 15906726091) (lf 108863060230186) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 8043645199630836695080) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434513) (lf 14967079004) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986896947) (lf 120960372670546) (lf 7986896947) (lf 7986896947))) (node (node (lf 29139004465171) (lf 3539325) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524816023607) (lf 1117010363385823276) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901719) (lf 6936723444023752441864) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554793) (lf 7969930297422576746566) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18143888187405) (lf 864770297587728400) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135012671898730652) (lf 1080983764853276724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 7969795157547918180364) (lf 7852597349) (lf 7852597349)) (lf 139104664395965))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 7600923335263932383260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906513099) (lf 1004417075240370184) (lf 15906513099) (lf 15906513099)) (node (lf 139104396091627) (lf 115460666966066) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3408215) (lf 1171471) (lf 1171471)) (node (lf 63225878454323) (lf 9298275998224501112872) (lf 63225878454323) (lf 63225878454323)) (node (lf 102158438020455122562727954) (lf 1004411581171810364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306159669) (lf 8560226096787239862322) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237127) (lf 105557411659811) (lf 1237127) (lf 1237127)) (node (lf 16711622825) (lf 837765193840148526) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 127552476479496) (lf 121510733439131) (lf 121510733439131)) (lf 9445854497302812360920)) (node (node (lf 121508719730843) (lf 8043645186436697161744) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 9150666024534118629430) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449944167) (lf 118757188632596) (lf 7449944167) (lf 7449944167)) (lf 2105591))) (node (node (node (lf 13355901063) (lf 3375413) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 9298275991627431346204) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611341) (lf 12819152934) (lf 15906611341) (lf 15906611341)) (node (lf 16175194319) (lf 134152767569976) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 3228003) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 131948911951916) (lf 33538661834773) (lf 33538661834773)) (node (lf 46734814781461) (lf 1004417079401119814) (lf 46734814781461) (lf 46734814781461)) (node (lf 136355885498596) (lf 9002956965054864048184) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12416360585) (lf 702640712344371216) (lf 12416360585) (lf 12416360585)) (node (lf 9224227824150620029098) (lf 9150666020136072118318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 8560172030501967134728) (lf 8389369885) (lf 8389369885)) (lf 16846315739)) (node (node (lf 8117414157133615890572) (lf 9298140877041540218896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 9298086860234290741312) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8560172037099036901396) (lf 1908841) (lf 1908841)) (lf 8658067569))) (node (node (node (lf 1138699) (lf 3408193) (lf 1138699) (lf 1138699)) (node (lf 1044936279962468488) (lf 92364614303784) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967695) (lf 14966784056) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 129755526299716) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936836693155217544) (lf 3506545) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93694038668630720082395158) (lf 105558753935404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104419557713788950) (lf 1099000919121363032) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781943) (lf 7969885260326791331908) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 783705503087034384) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 105558753935412) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 91268860657676) (lf 876645) (lf 876645)) (lf 114852675792889672121417788)) (node (node (lf 1237135) (lf 85765396987932) (lf 1237135) (lf 1237135)) (node (lf 5973352519) (lf 1080977167783460942) (lf 5973352519) (lf 5973352519)) (node (lf 136905372803241) (lf 103365233573926) (lf 136905372803241) (lf 136905372803241)) (lf 3162371)))) (node (node (node (node (lf 873778601320824964) (lf 3277077) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 352291) (lf 85767544537116) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 9298276025712291807322) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 129753781469226) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594819598) (lf 8855364989270316662824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965201) (lf 15839256684) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 120960775323736) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046450943836164) (lf 3473791) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524279119913) (lf 1135039055815114796) (lf 66524279119913) (lf 66524279119913)) (node (lf 991321) (lf 7305676339897124077576) (lf 991321) (lf 991321)) (node (lf 136905775456441) (lf 8707908146763358076998) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237020685) (lf 1080943082922737680) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 1135039055815114804) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 9002893890470824935436) (lf 7852564549) (lf 7852564549)) (lf 9445872513900345000124))) (node (node (node (lf 13221666949) (lf 3162411) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 8855301932278463594524) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624713357) (lf 14966423564) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 129754318340146) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301739535) (lf 3359067) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 864786790262095916) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361344659) (lf 1062972120223285308) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306045013) (lf 7305793459875714990136) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14429642899) (lf 136352529055796) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 9297996778346138517550) (lf 33539064422427) (lf 33539064422427)) (node (lf 8191345281055680184474) (lf 7231952413996934955016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445854497302006923448)) (node (node (lf 103914654638221) (lf 927820693713305616) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151800) (lf 9150449853951027707962) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 134150351650836) (lf 7986798631) (lf 7986798631)) (lf 2056439))) (node (node (node (lf 22541129293831) (lf 3473719) (lf 22541129293831) (lf 22541129293831)) (node (lf 1333122667058085896) (lf 837761893560320040) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1062970472298791052) (lf 1004421475300212774) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040911055) (lf 118759872987196) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389073414974177288) (lf 3211625) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325524332597) (lf 864791188308672556) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133264076821) (lf 1044943978019749958) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147507) (lf 7748515319844572790844) (lf 8121147507) (lf 8121147507))) (node (node (lf 14563942537) (lf 6420223621556246741008) (lf 14563942537) (lf 14563942537)) (node (lf 1548349) (lf 864791188308672564) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 7969885227341442498568) (lf 139103053766813) (lf 139103053766813)) (lf 16846119099)) (node (node (lf 221199) (lf 756690502258327580) (lf 221199) (lf 221199)) (node (lf 5839118407) (lf 1116998268757901376) (lf 5839118407) (lf 5839118407)) (node (lf 7047258153) (lf 8560226080294565445652) (lf 7047258153) (lf 7047258153)) (lf 1056889))) (node (node (node (lf 2885902347) (lf 3522881) (lf 2885902347) (lf 2885902347)) (node (lf 90068884478223274941366282) (lf 1134999473396023336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 14966882372) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856721) (lf 120959567364166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5570453523) (lf 3309941) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 1116998268757737516) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 6789032397843495747592) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393785) (lf 7969930296323065118788) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537361555) (lf 927820693310373904) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 1116998268757737524) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 97865930522636) (lf 942187) (lf 942187)) (lf 139105067245757)) (node (node (lf 1826959) (lf 927827290380140572) (lf 1826959) (lf 1826959)) (node (lf 5973270537) (lf 9298140911126400680014) (lf 5973270537) (lf 5973270537)) (node (lf 1117024664621465768) (lf 118758396592166) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3260675))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 270365) (lf 1116978477548273692) (lf 270365) (lf 270365)) (node (lf 7047159877) (lf 1117010363385823316) (lf 7047159877) (lf 7047159877)) (node (lf 7315742795) (lf 8560136018197622521894) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 128655344124075) (lf 9297978760649094119464) (lf 128655344124075) (lf 128655344124075)) (node (lf 8781650092016033906830) (lf 13960208464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1085498367919587536) (lf 134153975529546) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 117653516222508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 6567707497755597504520) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305946681) (lf 9002956971651933814852) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 6862972500923845558288) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 1135020364117164084) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 111060070252556) (lf 1876163) (lf 1876163)) (lf 141304224719069))) (node (node (node (lf 1409392645) (lf 3473693) (lf 1409392645) (lf 1409392645)) (node (lf 15302197380) (lf 819740899725983772) (lf 15302197380) (lf 15302197380)) (node (lf 15772278987) (lf 12818907144) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930661) (lf 8560172049193664806954) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940491) (lf 3162451) (lf 9731940491) (lf 9731940491)) (node (lf 855780147877691534) (lf 1116985074618368040) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 1004406082942500914) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 129757136912476) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 85764860043292) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526455) (lf 1116988373152989230) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278171) (lf 107761266884616) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905641238745) (lf 9003056064037875679324) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663781805736280084) (lf 7896026197850478526480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 9150449851752004452406) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 97866467393556) (lf 16443613413) (lf 16443613413)) (lf 1056887))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9597689991) (lf 9597689991)) (node (lf 819750800968704134) (lf 963856087936303132) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027366541) (lf 1004411578487455764) (lf 14027366541) (lf 14027366541)) (node (lf 7584211051) (lf 111063023042616) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745239183) (lf 3408225) (lf 11745239183) (lf 11745239183)) (node (lf 133053390700723) (lf 100059182432300) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133264076883) (lf 1004417079266902084) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434528969722038816768052) (lf 9002893914660080746552) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416376981) (lf 1117012562409111587) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648923) (lf 9298023799943902789678) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869909) (lf 7305757404690416893960) (lf 6241869909) (lf 6241869909)) (lf 8389615707)) (node (node (lf 121508719730837) (lf 963849490866536464) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 9150566947541339553850) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 7748461254658811691028) (lf 15638257831) (lf 15638257831)) (lf 2023647))) (node (node (node (lf 2751602697) (lf 3326265) (lf 2751602697) (lf 2751602697)) (node (lf 15637749927) (lf 1116985074618040360) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758551566) (lf 1004410480452206634) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856946281) (lf 108864805060676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 3342701) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966136852) (lf 864793387331960876) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51132995510293) (lf 1004418179583852624) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 7969885255928744820796) (lf 16712130803) (lf 16712130803))) (node (node (lf 972878685320429716) (lf 7600815242275805528080) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 33539064504365) (lf 864793387331960884) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 7969939270536971042824) (lf 1827023) (lf 1827023)) (lf 70926889558109)) (node (node (lf 1319055) (lf 7084306414808068325404) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 8855419045659984740416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487820840) (lf 9003001981259928535060) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 17249050873)))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (node (lf 1319069) (lf 7084333436405832597532) (lf 1319069) (lf 1319069)) (node (lf 5973352457) (lf 1135026961187029076) (lf 5973352457) (lf 5973352457)) (node (lf 7181262891) (lf 101166478721066) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3424585) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898317) (lf 7600923341861002149928) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465169) (lf 14497079384) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 127557308317776) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 3391869) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 138546787287084) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401685) (lf 8559955857719852957704) (lf 5973401685) (lf 5973401685)) (node (lf 113643491687329514818043960) (lf 8707908145663846449220) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8043618171440365453450) (lf 9297942718657935556624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565801365660) (lf 138546787287092) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990851) (lf 129751768203276) (lf 1990851) (lf 1990851)) (lf 141304224522429))) (node (node (node (lf 10000343173) (lf 3473695) (lf 10000343173) (lf 10000343173)) (node (lf 30239724216359) (lf 8855274910680699322396) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 891817738707189768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314407980) (lf 107764085456946) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537279629) (lf 3391829) (lf 10537279629) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 9150566937645734903848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 972882535221231672) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 134156257230956) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 3490021411) (lf 5838921751) (lf 5838921751)) (node (lf 12953526441) (lf 8855256906177794457646) (lf 12953526441) (lf 12953526441)) (node (lf 12765696388745191374874) (lf 115457848393736) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 141303956185273)) (node (node (lf 121506572230805) (lf 9297996761853464100880) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 1116992771199762486) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2007269) (lf 108861583835156) (lf 2007269) (lf 2007269)) (lf 974959))) (node (node (node (lf 11208351879) (lf 3162419) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652230) (lf 1134992876326518812) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906611397) (lf 1004423673115541524) (lf 15906611397) (lf 15906611397)) (node (lf 7449731119) (lf 120958627840056) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3514795) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286643) (lf 5637570604) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045651) (lf 1062972120760156228) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 7748569360841078079544) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14564139159) (lf 6420169578360718196752) (lf 14564139159) (lf 14564139159)) (node (lf 138001260109995) (lf 1080959575597416494) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 7674728314962298044424) (lf 68725718605853) (lf 68725718605853)) (lf 16980599019)) (node (node (lf 8117414157133615939732) (lf 1134986279256752144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 8043708263219759530048) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 7305793440084505690132) (lf 16577781927) (lf 16577781927)) (lf 9445859000902036996286))) (node (node (node (lf 11342520453) (lf 3506491) (lf 11342520453) (lf 11342520453)) (node (lf 15637881001) (lf 819747494782468136) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300559) (lf 12819251250) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132323242064) (lf 118760409858116) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 936828446616682632) (lf 3441009) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508519) (lf 1116994970222805036) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 1004423677276291154) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880279) (lf 8560262131081817030716) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 8855193839290336739344) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1116994970222805044) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585337443753328672) (lf 8707908112678497615880) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 68726792364093)) (node (node (lf 1269903) (lf 9150341751067296202780) (lf 1269903) (lf 1269903)) (node (lf 5973270597) (lf 9298239982621621616704) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803301) (lf 8560054953404329705510) (lf 136905372803301) (lf 136905372803301)) (lf 17249018049)))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 1138823) (lf 1138823)) (node (lf 1581217) (lf 819740897712701468) (lf 1581217) (lf 1581217)) (node (lf 12101460473105837752328) (lf 9298140915524447191126) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 15906726059) (lf 111062083518506) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559941) (lf 3260747) (lf 15944059559941) (lf 15944059559941)) (node (lf 1351139265865949196) (lf 8855301938875533361192) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 925777) (lf 15570108479) (lf 925777) (lf 925777)) (node (lf 8255332435) (lf 127557442535506) (lf 8255332435) (lf 8255332435))) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524279136297) (lf 1080983764853276716) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901719) (lf 8707610875103090622472) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 8560226107782356140102) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 33537319477269) (lf 927820693310439440) (lf 33537319477269) (lf 33537319477269)) (node (lf 138551150198940) (lf 1117012562409111604) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 8560117989505461846028) (lf 7047258181) (lf 7047258181)) (lf 139104127525053))) (node (node (node (lf 1155205) (lf 3326247) (lf 1155205) (lf 1155205)) (node (lf 88859811120685952352403462) (lf 864776895999770652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027415693) (lf 1004418174752014344) (lf 14027415693) (lf 14027415693)) (node (lf 16175177963) (lf 118759201898546) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973579) (lf 3424599) (lf 1140973579) (lf 1140973579)) (node (lf 92484965266054652776169490) (lf 95661001654316) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020456222074355730) (lf 1004413780195098684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329415221) (lf 7231970454783723536440) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1499287) (lf 105557613084724) (lf 1499287) (lf 1499287)) (node (lf 1116998273120780456) (lf 8043618181331607306286) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003542139083) (lf 129751499767816) (lf 138003542139083) (lf 138003542139083)) (lf 9445854497302812360888)) (node (node (lf 88521223348365) (lf 8855301925681393827856) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171361) (lf 864793388674187322) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986815079) (lf 120956211920916) (lf 7986815079) (lf 7986815079)) (lf 2105583))) (node (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 783718697226567720) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298791108) (lf 14966636582) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175194287) (lf 107764756545596) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 3260771) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 136347495333932) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 1004418178912763974) (lf 64327135158293) (lf 64327135158293)) (node (lf 138554908754148) (lf 8560262128882793775160) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14563844233) (lf 8855139796094808195088) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150620029082) (lf 9298239972726016966702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 8707745983091911983112) (lf 68725718556701) (lf 68725718556701)) (lf 16846315707)) (node (node (lf 270359) (lf 9150666003643397701648) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 963875879145603136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642343) (lf 9002893894868871446548) (lf 66528037642343) (lf 66528037642343)) (lf 1056893))) (node (node (node (lf 1006739467) (lf 3440961) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 981877083783725096) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 12819333180) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107217) (lf 134153572876356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1204243) (lf 3539313) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 963875879145439276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713690646) (lf 1099000919389798492) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577650871) (lf 8560181070686570725444) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 79168327221264) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 963875879145439284) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 6789149493632830849036) (lf 942181) (lf 942181)) (lf 114852675792886373586534460)) (node (node (lf 1564823) (lf 819740897712635932) (lf 1564823) (lf 1564823)) (node (lf 7047094343) (lf 1117005965339295822) (lf 7047094343) (lf 7047094343)) (node (lf 1117024664621465828) (lf 107763280150566) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 3293461) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 1080949679992504348) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 9298276037806919712880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250155) (lf 134151828045866) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997286160605194) (lf 3440975) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 96218744414351) (lf 9150512894450206359592) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948559) (lf 15839518828) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 127557845188696) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 1135043453861691436) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885015) (lf 8560054936911655288840) (lf 16711885015) (lf 16711885015)) (node (lf 136905775325369) (lf 8560262142076933308496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569877) (lf 1116971880478572560) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 1135043453861691444) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 8560181039900245147660) (lf 15906709733) (lf 15906709733)) (lf 9445872513899808129212))) (node (node (node (lf 1613957) (lf 3244331) (lf 1613957) (lf 1613957)) (node (lf 100616656707719) (lf 9150449837458353291292) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611403) (lf 1004413776973873164) (lf 15906611403) (lf 15906611403)) (node (lf 16980517101) (lf 134152364916786) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154239495) (lf 3391835) (lf 3154239495) (lf 3154239495)) (node (lf 133603213631667) (lf 95663149137964) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 1099000917242314812) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305913909) (lf 7674728341350577111096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 105558753935395) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232299) (lf 864786791604420654) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675162) (lf 7305739390291907379208) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445854496202495295672)) (node (node (lf 121506840682637) (lf 8043708236831480463376) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 9298023806540972556346) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 7231925398996240449556) (lf 6912794663) (lf 6912794663)) (lf 2056431))) (node (node (node (lf 1140924423) (lf 3506487) (lf 1140924423) (lf 1140924423)) (node (lf 10920940896786378440712) (lf 864783491727196200) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1062970471896088716) (lf 1004423674323501094) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911023) (lf 120958896275516) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512728588) (lf 3260777) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325255864341) (lf 100061195714604) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1099000917913403462) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 7969876248729490063420) (lf 8121147479) (lf 8121147479))) (node (node (lf 14564139169) (lf 756683905725431824) (lf 14564139169) (lf 14564139169)) (node (lf 35738222026805) (lf 100061195714612) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353181) (lf 8560181037701221892104) (lf 16980353181) (lf 16980353181)) (lf 9298289549712696230074)) (node (node (lf 188431) (lf 6420223628153316507676) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 1135012667535818816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121098345) (lf 8117513229723985657876) (lf 8121098345) (lf 8121098345)) (lf 8658034753))) (node (node (node (lf 5033517067) (lf 3547567) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 7084369471799921393704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 14966898758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347153) (lf 127556637229126) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10134659219) (lf 3342709) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 1135012667535654956) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 7231754255613330292744) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 8560226106682844512324) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537361547) (lf 79170474704912) (lf 10537361547) (lf 10537361547)) (node (lf 33538661785629) (lf 1135012667535654964) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 101164465455116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139105067180253)) (node (node (lf 8191210140627507527822) (lf 85767544471580) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047012361) (lf 9150666037728258162766) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621449384) (lf 120957419880486) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3285391))))) (node (node (node (node (node (lf 155659) (lf 3178761) (lf 155659) (lf 155659)) (node (lf 4362346513) (lf 1134992876326191132) (lf 4362346513) (lf 4362346513)) (node (lf 5973254153) (lf 1135024762163740756) (lf 5973254153) (lf 5973254153)) (node (lf 7315742763) (lf 8560172046994641551398) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 128654538793098) (lf 7084387486198430908456) (lf 128654538793098) (lf 128654538793098)) (node (lf 1712209) (lf 14966980688) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 115462680232016) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 119852807913516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 6936642379230459625480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66527500640313) (lf 8560262135479863541828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 7084333429808762830864) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 119852807913524) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351)) (lf 141304224719037))) (node (node (node (lf 4630618117) (lf 3490077) (lf 4630618117) (lf 4630618117)) (node (lf 15302197380) (lf 9150404801462079504412) (lf 15302197380) (lf 15302197380)) (node (lf 13893197963) (lf 14966390792) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 8560181056392919564330) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537246859) (lf 3227987) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 1134999473396285480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 1004410480989077554) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 134155183489116) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 85766403620892) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 1135002771930906670) (lf 136902151184567) (lf 136902151184567)) (node (lf 67626206978123) (lf 108860778528776) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238713) (lf 9003074085033454960744) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280076) (lf 9150404794865009737744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 9298023804341949300790) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 101165002326036) (lf 15906676933) (lf 15906676933)) (lf 1056879))) (node (node (node (lf 10134560903) (lf 3457327) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531660455) (lf 981870486714220572) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15906611409) (lf 1004413777510744084) (lf 15906611409) (lf 15906611409)) (node (lf 7584211047) (lf 114361557975096) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 3440993) (lf 13892722831) (lf 13892722831)) (node (lf 133053122240658) (lf 102258474123308) (lf 133053122240658) (lf 133053122240658)) (node (lf 48933972369477) (lf 1004418178778546244) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676543674628493180980) (lf 7674737348549831868472) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14563860629) (lf 1117012562409111619) (lf 14563860629) (lf 14563860629)) (node (lf 138001394393267) (lf 927837186387722286) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369947) (lf 7674692286165279014920) (lf 8389369947) (lf 8389369947)) (lf 8389615675)) (node (node (lf 121508719730829) (lf 981863889644453904) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 9298239979323086733370) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 9002839851673342902292) (lf 16040911047) (lf 16040911047)) (lf 2023615))) (node (node (node (lf 9740061023700435124228) (lf 3359035) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716168335497) (lf 1134999473395957800) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920481182758518798) (lf 1004411579963850794) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722695761) (lf 111063828348996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817677) (lf 3285391) (lf 114909770817677) (lf 114909770817677)) (node (lf 1499191) (lf 102260219002924) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 1004421478118785104) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 8560181066288524214332) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878684649324680) (lf 756683907872915472) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 33539064504349) (lf 102260219002932) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241853521) (lf 9002956938666584981512) (lf 6241853521) (lf 6241853521)) (lf 68727329366109)) (node (node (lf 1564833) (lf 756690504942682140) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 9150566950839874437184) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 8707908119275567382548) (lf 136905372803303) (lf 136905372803303)) (lf 17249050865)))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 783712102706954268) (lf 10805813393) (lf 10805813393)) (node (lf 7047094281) (lf 1117024657037197396) (lf 7047094281) (lf 7047094281)) (node (lf 16040960235) (lf 103365502009386) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3457353) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723179) (lf 864783493069537320) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965263) (lf 14967046232) (lf 7583965263) (lf 7583965263)) (node (lf 7852679251) (lf 129756331606096) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 981902372551442476) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 6272640657369000624136) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445145505848) (lf 9003056050843736145988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 819734300642934800) (lf 1286173) (lf 1286173)) (node (lf 138551351550138) (lf 1117010363385823284) (lf 138551351550138) (lf 138551351550138)) (node (lf 1089999768121016514) (lf 134149814779916) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 139104664527069))) (node (node (node (lf 1122437) (lf 3490079) (lf 1122437) (lf 1122437)) (node (lf 30239724199943) (lf 9150422815860589019164) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027415749) (lf 1004411577682149384) (lf 14027415749) (lf 14027415749)) (node (lf 13429788191944845590572) (lf 108863597101106) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246853) (lf 3424597) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 9150666016837537234984) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 1004421476508172344) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 7231970451485188653106) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10256777044238822162438) (lf 4496719916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184553) (lf 9150404811357684154414) (lf 136902151184553) (lf 136902151184553)) (node (lf 12765696388745191309338) (lf 118756383326216) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 141303956054201)) (node (node (lf 103914386186381) (lf 7600923328666862616592) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 1135007169977679926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876165) (lf 114359142055956) (lf 1876165) (lf 1876165)) (lf 14093889000144529899582))) (node (node (node (lf 13355835527) (lf 3309875) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 9298140883638609985564) (lf 1384489) (lf 1384489)) (node (lf 14832672909) (lf 1062972117538930708) (lf 14832672909) (lf 14832672909)) (node (lf 16175194347) (lf 127555697705016) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3539297) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 117653515960364) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995624981) (lf 1099000917779185732) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 8560226100085774745656) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805747849) (lf 702640710196887568) (lf 10805747849) (lf 10805747849)) (node (lf 138001260109979) (lf 1116988373153251374) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369941) (lf 7748515291257270468616) (lf 8389369941) (lf 8389369941)) (lf 16980599003)) (node (node (lf 8117414157133615939724) (lf 8855419019271705673744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 7748515297854340235284) (lf 15503777959) (lf 15503777959)) (lf 2105473))) (node (node (node (lf 11342585993) (lf 3350935) (lf 11342585993) (lf 11342585993)) (node (lf 15637749897) (lf 837761893560385576) (lf 15637749897) (lf 15637749897)) (node (lf 131405666967751) (lf 14966734898) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323209296) (lf 120959433146436) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 936836693155233932) (lf 3457393) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424767508503) (lf 1135009369000722476) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1099000918718709842) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 8707854098070271393852) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378259) (lf 9150341744470226436112) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860061) (lf 1135009369000722484) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585337443753263136) (lf 81373255860236) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 114852675792889672658419804)) (node (node (lf 1564827) (lf 9297915703657241051164) (lf 1564827) (lf 1564827)) (node (lf 7047012421) (lf 9298276011418640646208) (lf 7047012421) (lf 7047012421)) (node (lf 132506789388457) (lf 97867675353126) (lf 132506789388457) (lf 132506789388457)) (lf 17248952513)))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 1204359) (lf 1204359)) (node (lf 12953329809) (lf 837755296490618908) (lf 12953329809) (lf 12953329809)) (node (lf 12101532535098593296392) (lf 9150666042126304673878) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16040943819) (lf 120957688315946) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 3293515) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 9150449844055423057960) (lf 1433647) (lf 1433647)) (node (lf 663569) (lf 15570821224) (lf 663569) (lf 663569)) (node (lf 7718199347) (lf 129756465823826) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 1135026961187029036) (lf 35737953542185) (lf 35737953542185)) (node (lf 729173) (lf 93467615510536) (lf 729173) (lf 729173)) (node (lf 136905775554745) (lf 8560262136579375169606) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 33537319477261) (lf 79170474770448) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551351550108) (lf 1135026961187029044) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852630117) (lf 7305793435686459179020) (lf 7852630117) (lf 7852630117)) (lf 9445872513900345131228))) (node (node (node (lf 13221601413) (lf 3424553) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 7896071240443822080028) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722117) (lf 1099000913752653832) (lf 14832722117) (lf 14832722117)) (node (lf 16980484331) (lf 120958225186866) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973575) (lf 3473751) (lf 1140973575) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 819750793317302316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 1004417078730031164) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 7305757431078695960632) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1761431) (lf 136347495333923) (lf 1761431) (lf 1761431)) (node (lf 1531963) (lf 8855274920576303972398) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 134149546344456) (lf 138003407855771) (lf 138003407855771)) (lf 9445854497302812229816)) (node (node (lf 103914654638229) (lf 9150449830861283524624) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197728441) (lf 8043645209526441345082) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 127553281785876) (lf 7047274567) (lf 7047274567)) (lf 2105567))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 92362466754600) (lf 57728185999369) (lf 57728185999369)) (node (lf 990906280788394124) (lf 1004410480183771174) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943823) (lf 108864268189756) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 3309923) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 138546787024940) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076869) (lf 1004421477447696454) (lf 51133264076869) (lf 51133264076869)) (node (lf 138555110105316) (lf 7305793462074738245692) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14564139157) (lf 9297861653864642740240) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150619963546) (lf 9298276001523035996206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 9002893888271801679880) (lf 16980353243) (lf 16980353243)) (lf 16846250203)) (node (node (lf 270351) (lf 9298239956233342550032) (lf 270351) (lf 270351)) (node (lf 125357547602052) (lf 981890277923520576) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584161895) (lf 8560181044298291658772) (lf 7584161895) (lf 7584161895)) (lf 8658067521))) (node (node (node (lf 2885787659) (lf 3473729) (lf 2885787659) (lf 2885787659)) (node (lf 32438747504683) (lf 1080956277062271016) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 14966816828) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074449) (lf 114362497499206) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 3178869) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 981890277923356716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 6124949611188743929864) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 8707755023276515573828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959644179) (lf 819734300642869264) (lf 3959644179) (lf 3959644179)) (node (lf 35738221912093) (lf 981890277923356724) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 8560036924712169029644) (lf 876647) (lf 876647)) (lf 139105067245805)) (node (node (lf 1826967) (lf 837755296490553372) (lf 1826967) (lf 1826967)) (node (lf 5436399625) (lf 1135020364117213262) (lf 5436399625) (lf 5436399625)) (node (lf 1080992019110461608) (lf 114360350015526) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 3326229) (lf 872488965) (lf 872488965)) (node (lf 15369314437) (lf 1116978477548339228) (lf 15369314437) (lf 15369314437)) (node (lf 12175328513094792527882) (lf 122610042732607) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772246187) (lf 7453331375972059414570) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997285959254020) (lf 3457359) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 963862685006069800) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448465) (lf 16375513151) (lf 14027448465) (lf 14027448465)) (node (lf 16443662515) (lf 129756868477016) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 3539327) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511308765289750364200) (lf 819750793317351470) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16644776150) (lf 97865662087176) (lf 16644776150) (lf 16644776150)) (node (lf 141303956283625) (lf 9003002015344788996178) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569869) (lf 1134986279256490000) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 864791189650931766) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 91269397528596) (lf 16443580645) (lf 16443580645)) (lf 9335178535360133824700))) (node (node (node (lf 2617319431) (lf 3309867) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 9298023790048298139676) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906463885) (lf 12819005460) (lf 15906463885) (lf 15906463885)) (node (lf 16980484325) (lf 103366441533496) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 3490139) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 981880382318559276) (lf 133602945163411) (lf 133602945163411)) (node (lf 981902380672499858) (lf 891820491177246788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329169461) (lf 7748515317645549535288) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 105558753960000) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 8043645202929371578414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 7674674271766769500168) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056315)) (node (node (lf 121508719763613) (lf 8855364976076177129488) (lf 121508719763613) (lf 121508719763613)) (node (lf 1153027620231151776) (lf 981886979388637242) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040927463) (lf 8560090972305744085012) (lf 16040927463) (lf 16040927463)) (lf 2056415))) (node (node (node (lf 2751537159) (lf 3178809) (lf 2751537159) (lf 2751537159)) (node (lf 1333122668064743432) (lf 92364614238248) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1062970472298741900) (lf 1099000915765919782) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040714415) (lf 127555966140476) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389081661512728584) (lf 3178861) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325524299797) (lf 981884780365135916) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972254741) (lf 1004417079669555274) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 8560172059089269456956) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139145) (lf 6715371526736136437776) (lf 14564139145) (lf 14564139145)) (node (lf 35738222026797) (lf 1080963973643681844) (lf 35738222026797) (lf 35738222026797)) (node (lf 138553297944732) (lf 8707754990291166740488) (lf 138553297944732) (lf 138553297944732)) (lf 2072701)) (node (node (lf 10551816850932691550222) (lf 756690502795198492) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127008023109831) (lf 8043744292016778559552) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 8560235087493820203028) (lf 66528037642281) (lf 66528037642281)) (lf 1056881))) (node (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 819747496795750440) (lf 102816082649227) (lf 102816082649227)) (node (lf 8191291231262545068174) (lf 13557555274) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419314385) (lf 129755660517446) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 113255335444524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 7305541231908302716936) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122617) (lf 9002947964452679057476) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12550643867) (lf 1080943082922672144) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810925) (lf 113255335444532) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 103363488743436) (lf 1892581) (lf 1892581)) (lf 139105067180221)) (node (node (lf 1318945) (lf 963856087935975452) (lf 1318945) (lf 1318945)) (node (lf 5973352517) (lf 9298239990318203011150) (lf 5973352517) (lf 5973352517)) (node (lf 1925227) (lf 127554489745446) (lf 1925227) (lf 1925227)) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p30286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x334064801aa0bb0e9437581350605416e3f1856c9b1336d472e81991b1113061e884c0a0b30ddc82bc551206d3c0e101836102e60692780c4d51e0122ce27484d51e0507563ed9053094e22ec45e8917121e230c459882b03aa13ca82ac2051053233c0d2887d105140de1059036a0a705e43a49051894e14b2827c21302c10d4e3a8835283473f040d143d780620f5a826c5630a3d412e2e285f8a0931944327858ea08f0e9409a82fe9e3f231c481c90512053c2e10285510ad92f865ec8be1094e2f92775cde51e16134c78f4aed8f661eec3cb44c18d521302517caed147a28bc1af8a049b97372c77584d31dc1411673a8dbb09a63a62260c10d098140de3f1856d1f6a3d02576d03715f60d84576435587460d52420c1e103d6058213dc60700ee15f413d88d910de2102821c1e903ee0582820d039207f08340f581cca07b15842b184bca07717342e487cc856f087415b5039841a058281bc36b06ee2eea81ac3d102061302819c75106a93ea63f38fa8a0631fa41de502f87a21302816c21302d13eee09a83049ed70f342e183e4908b1714123480581720e7432587df09363eec349c66f1ed621122ddc0b905350bc62dd869305e215f4119880511b10d5e1d18356a0570e8c3a88356a05305fc0e750278c3e023c14450258fa21ae43b842ab874e0aaa811c3a104220ee2810c5ad0451405e80b901aa03f35e46bf828f1b194076153865d8cba19642c7501b843601dc13e4f179e2e3c1c1fe8ef290770a4441d4f1788120fc478b501984c20c0c126446b885a11ac22f50179ed2202280ac7bb0f621cea809c7d30ee140466fa82551ce1403e09b8504a01b0e8c34d869f06b1402e0139004a01307840f58162a00f0e8c34d869f06a540162cc83d49077166430383c3043601dc013827d10760f52443c8c1110d400e0f081eb02d13fe62d78ff8903b230440e5001806a08827ffc03504513ff63c986d09ff70f0c0cd8f871f46222440fc86f103d3fe601e82249fef161c2c4875c9e8f173c7a34ff5822e069241ec5c51f8d20ae28c856c90271fa43ce4129893608243ef864b073e02e419b88c31192245c478882b108a245440988ef1fe60a6c06e80df0cda19bc13a85b9007e01dc00f86070b2209f441f883d118223fc3ff88d31066002c2be823302521b840ef87af02da1cfc1ab4ff38c960e7c05c82989fe303140774fef87163fb63f483be87631f541cc820b06f20ec27f5c64b0c4e19b27f4c7d7075d3f9e3ef849b0add3f9610b83be9ecf165c7b34fe381e62062426cfc70fca1f32396c3cd0aca158c1f4471b8e361cb43e640f392162132076c0f303ca03b27f0c039044d3f7e109816b818e03aa0b3c16703c605aa17ac39d05e93f762d182249f630e647d84fdb80363d4415f83029fb300d41124fd790e23f5648b88449fa715bc0d18fd1918a208e48788229f9f08547e6c13702d13f2e3ef864908ce19bc7e4cf6b11353f1e3a6874b0b1d3f1606280f09f87185c33043c187420f027e0c1db01b93efe0ba852e9f7b192c3374fbb8c9608b414d44818aca03442404fb984163ec47dbc56f1f6b21e4465c8cd11953ece1ce83111f63082c1d94faf826a085419281689f5b1d240bc833e9f570e8c3ac8fa98c9e1f327d3c6a9021a0b1a7d2c0c5042e03a20e9c6990b1e1b9c36941d183a207840e94f958afa3e543174fa385ae13a407b811e9f431954343473d8ea21f3239cc73d0f661ce27cfc7e70f2d3e763a787969f371d9c3174f998b0a15fc1f24f978afa3e5646f890b11a13e4e302862a903708340b247fd910a1ff440d811a9f230d240fe4f8b9106238647f88e081cb06ec07280b090773e2c41d4f8f8dea05041814f8d88023b527c5c90b10fd3e260a7814303f93e1e2cd802909d20f5233cc6790ce61f327c2c6f5028214127c1c8e710352246448890b10113e06389871f0f993dfe24e8f7d8ca61a1a7bdc1e503c60aac3e183049ef319541554f778b46088a7bac08301613dce2fa86318e321cac3e6462d80a2092a2b9c6310ae618b2345c14503f91a1634287b50d1503fe302862e81fb03fc07e81fc9ee309841104f6f909a242c47b44818cbe1202154c3a705511e862b2865f09091e7e3cf87b10f4120d62b28480900b201441a4f6d8f5e19bc48a8f6b922e23a2445c90b11211fd63fa888a9ed3242c41d4f678ed218ba7b2c13703f9219640288649c47181c3028e2291b716bc1e5801d07ad22a63fe88a88fef1fdc46d4f638b5e08a27b0c62f1ebf224448588de912f39542228e58854b0e9c15248019002225a418c90b10613d76418890b10bd3d6e1e583d69eb323fc41e4f5781c23d564648f5391e2204a09dc13b027e006a7a8c13d0272006a7a7c1330262006a1dfc3a1077d3d363a781810a793d2e05c80de9e931a1c2ce86889e8f01541254f458ac2127421184809e870e1410883be9e830e641d846d782020b1a368c6d70b061b42541cf4106320c2c18b8a829e833d045d2830d152d3d06187831b14f93cfe14e828295d33cfc1b8835d15d215145734f3f9e7e3d041b2854515ed3d062a28bb69e7f2bcc79ec36517693cee0808f398d3e0b1a79bc1e303d6073a79ac1e503da073a799c3ef081210146ad4f319cc2199c72f4f2f8f721edc796c04d00a207f2795c03302493ca6149828f1af1) (ReplayFast.packedGroup 6 0x42bc8558b7b070e0f04184832512722e6431e84a11eee1a1249ccb6d02e608148558b7b14f217843ef856f118e231441b882304be069c02c8093127142be24a8489215b2e645c1863d1efd42ae3f18fb71e8142a60b381350669429e05d8464a14b167c2fc50a391de19ba850cb991efe2e0a838c64907b6119a7d2c87b11e93e8e0178fdc9bd70e742b8405f80be2e7412cc54f1715017e5ce825916f61f5c1ad805f133a081c7a088791196125c2b7405f973a09645bd87d700be08341ad8ad5071e0e8c0bf820b076240dc43c851111962e3c2b78563026e12240fe80c717052d860ed834084b32e743ea805f070a2db43a3820d14f20d6c1e08309064a2d846f5899d092e0194104856f118e231441b88f904b2097c3b9822d0ba617843109071164937ae02f820d07820c941c29001127201ac110493996c22db456a8a791f4a03a459280c3018209dc1168245050637aa49bc04700e1017e02f8396909f05d43a290508dc32e0c2f086490cdd017e02f901c876b15bc1cec8cb11e5049e44d881080c7197c154405f872e287c5ce805f0aaa2e2a02fc32516c20ed41848a1f173a29e43ea82052002017c285815f0ada231c46188c9106e3f547a98063133a125c03280df1a56097c05d85e1170612745cc40639f4a03a459280b3018e08b45c1864d0535017e8008ff9040a1f541928b61076a0c2453c835b00be3f6c6928d2f07fe10142b78fa304bd017e102805900ca017c031899d1f4a03b45928487045a049c2b742f38a2e2e2a0b8c5a10b8617e2093c39d127224dc46388c510b2208c0938163022206940ec817302de05c417982f70ffe1b8442782b8a13f037c7fd866ea13b069c84dc0e121333d4c41250979152221284ac7450a593efe5ca841b1f7d424e0f98168a12315b4847c773211b23e4462508b9fce42267aa80dea10f02b40e55085910e2082841c0391fb942067288e0d1c8220ec6be507f83022e52023c045008e07f283ec7ff1041407610a83c09eaf126c7ab8fe6a033077c46b500581ba19b47fdc81711e93fc632986809fd702ec06f4fe98ca61a227edc02f04413f4e3ea85530ad93f2e2688daa9f7733e469a82911a2d3ee66c58ea9052238627d9c8ef0cd93ea608686a905913e8e465883888d7003400b812482530e8c09442a3874e0a8a13dc21b04f50f3e1e7846a9f3740641244f7b874a3f6a0eac6dd03a9247e1d28fba85e30864178491d874e407248dc2051fa520ae3ed882a92331f4c7f549178b2e3e6a48ac3991f71243e2478fca921b08447f8490b8e9a3ea22ddc39f0b7524161cc8fe891ff0f0c80248f180523fea466c1e71ef523063f18fb281cb00ac07248bf80523e8a15ac21d05690ece1cc83b285330e7c14c427d843609f243ec2071e950bde1ce82f6846708641194231843208c211ac21904690a6e1cf829a883f0f1c20f42f3873a0bca15cc21d05710ebe1cc83ae875b0e641d643ab87320eaa1eac3c307a912c61e484b087bb0f141ee44af879212ba25ac3c9096921ee43e887a909721f4425481790fa205a0efc8cd03bd209e466882691432334450486f919a22fa40ac8cd102904be437812e801721bc005480f90de203a428c86f10a11ffe46087fe901b230440648ab918222aa477c8f111dd227e478889e911f23c4447484791e2211a421c8f1108522be48288ae90ab241442a48b5920a22d2446c905111923e6487890c917b243c45e48ad921e22b2434c90f10d1234e48b88d29177245c45d48b1922e22c244dc9171135219e48b886690af245c42b48e791ce23e2430c8e710c1224e47f8892901723fc405482f921620ba3f9c90b0fe5229648588a48f5f246c3d748d9923e1eba46bc91d0f5d235648c87ae91a724543d7457d91aa15f2468c8d30af920be468857c905b23642be482191ae15f20efc82f03bd200e41681de825f2084097400b9006002a3ffc7ff00151fee3fd800a8ff31fe400547f38fe6002a82dc42d08d2117a19fc39b067d0d061cd8340883b0f1c20e4421878e1082259c3c909650f5e105905a86a70e8c1a943cb87960f5a818c3a12061403e2b1900ea0670e8c8194fe784123f9a7d8c7e31f613e1e1e18f869f33012c7cc4fad87363eb27bcc3a71ef141ee2d08f5a9e9b156c7a64f7180723dc2153c3a7054d0ab61d382ac890b159424245398ac214e2216c3cf085911fe2b2847e88fb159423e44838aca120a180c3a506010c161d28304860f0e9418344bd87a212f21acc3a306b10d461d183509e7f021c79f44bf87a212fa1f3c3cd07cd14262b185088a0f158c28345058ac6141217fc3a505fd0c0e1d283029e870e8c7a143e5879a0f921f0c3cd07c10f8e1e683e289870f4426145018ac61402281c5630a050eee1d083ba877b0e841de43b987420ee27a2c6531e8915062b085408a7b158429e453b8ac214ea29fc5610a7d0fa61e683e8a0bb0cac82e503d87a240f283cc5ad1fc13fbe1088fee9f0b158c7c24f8f874a3e3a83bc6550d113fc60568ff0824f049c09a813716c22e3c37182f6a0eb06ac0fe50738b121b3a41bc905106d22e646688b890b3241442c5071973241be32a8682a0db05fc0e4506b910e23ea834c215077d419e40e88faa0cb013482f8248a0c717342e28734a0c318cc31c858e85471f3415181fc87d301542e783e8a0bf)) (q (ReplayFast.packedGroup 6 0x44ae3aa835522531a8c3e64811842220426c6cf5b08b920463f783be8ce32e644088ad505e6017c3388b9d0aba3634057844b223340843cf51158412017c8598e5510f2232c40a8571080e03826c6c2f315aa19c45ce8fef16f6157402f8d7f06be2db410690288ce3017c3138d8d089210d42258ea51cc2151c1b68b9516da06043384d8d80be35fc6c6837906da111c5bd8b6d042240a2408c99d041220445cc82f300be024c56a9115173a3fbc2ae8b7b03a23cd488c911d16da05fc3a89127086614fc5ca85451715449e3cf91238072408288ecad50fbe017c19b835f216621e443b88cb11de15c488e9027224639843358443224b101472a5123812618843cf845d224316b488fc03b045144761548e0f0c86446e148866ca23342ac1498ea50c7e445e01c8228a22b2b544ce8209222a2dec864c3792191445656a8b990c4e267404982f300be0844811907f1fce2324477866b0bc2444e1968a78a1b321e446585709faf009c04f481190222c9248cd02906be2db247ac75906ad20465cc899d01720bcc3ef891916f623d406e911121ce20447ea8ff3051e2b5247ac91916f61f7c3258ad51fae19b447488f51faa21ec7f9828d21653f5e149829121663f5c7f949198fbe3fbc5ce89190126436488849199fde2e74108907f1fce2324477891915a941fe02f85430a8e41fc0e751118172192c80250ad82e60d840d34b6186f61f5c7a042f3943e0bcc4ce820100be2d848568f531192443c5ce87e70c7a43d42b787e3221a2dea887c55321c71f542b750ada1c629e25b0ca1f133a017c5cc8b61173a44348568b7aa21b1fa483450fd919223bc7a988c31faa02e43258fbd0b76095406f505986f643f2179c2f316f62e2c28b905915a943d602f85430a921e743a78b94a15b42b4867c37715a942b64ce90ad17310bce10a82f296c32d841c18ad496c343fc56a42f380be0cb41dc42958c2a0a1202fcb61052a0bcc02f80ad21e92d865b084a105e53d962b18f6485e7433c179510b8fde1a22884c8f910e5223e44788c8a203048c090801a85e726748808b7b0fc608241ad82f3216544065b090fb00bd235646a90ef916a13d25b0cb990fbe125414a8b6107162dec105835b02e20bce43c88cb05e615c2857c18121952d865ce8b99215e2d8412c8b7b041644025b0c29515aa0e145b6805f015a0d6c5b090ee9bd737ac33650af973a2e641ad899d041242bc5bd825921d942be14a835b070a2b545b686270e8e0964847c7df211e3f9a14ac2952212442c5cc87e7215d442e24a91088cb30a9415586590511442650f820506b6442c8848a1f040a0a541ad87e9221743345bd5109a132017a883cf550ae144160f98160a20702fc233510186b642aa856c203215a43b287fc553214143f6101855321d90a565ce8a1f00be2b541cb8295173243ee3f79098a1f31d6c2a05099842a426214ac49506b6154c31387d5040a0a542b750f782de0692850c2050936025c7f390a11192076c7a980dca1eb01bc07650f38a220f6c878c6e3025a13d2877cb25018a01bc10980e8a1db126c85550eb826a0c0a853c649214d43a62c182c6a1cf02e4872cf41216a0372862c75503060b041ac50b7831614fa84cc32d078105e60bc8749068123ae0d3909901b9017e47590b70fce017a85bd0c5216e2dec1058b9d06b64322871c49d170601947f550e182f214ba862d0e1219e121c10780ad01de031c86250e1a16e0e5a86fc1e503e6058a86ec0490491433e24b899c8a77108c29d50c589122e0a85dd08f0add42de47587ef00bd23ae53c835b1732017c3e790cf11d62dec3f8820b1e820e2443c887110ee2db456a881510ce23bc85b90bb133942de475805f219e1fc41c48b6d015a083c85b48eba19e017c3e78b9914f20d6c3f48385173a2b545b686270e8e43142f0866b11d623e412c8772a1b716a411150d1830214fa867cb9906b6287c10290d1219e2dea868ca1f040a017c3e78b990fd22e742a984950ade434486cc62715a9435e03280dea1ab05d42a690d38e8a14ba868c35b0529433e24a90cda15a42aa865c4230a7d428610290a0a19309648554091884e0242863c42309012d863a389190c9609dc4748fd510ce2d8414c50c58422121c24d848f133a2e0c06380ad01dd430e0af83c0a183108c85fc18b0ce31d6c29f466b8ce21e9c33550bd840a15ba85cc20302e10a5646288c911f223bc3b987ab0cd905c63f08f4080bf29e41ad805f052a0e2c5bd855d0fc6082c7a08879102a42e44ce90bd0c7a125c03280e101be21f404980b301762c945c18655093a120c340817108bd42f685c899d00be0a541c58b7b06b629e456a820b0fc63d0443b88ef10e2219c43c881507122db45cc90bb893601942f080e101be19bc338829103b61eac1a050b980be0a541c5855d07122db410780ad216e18f42508ff908bd42de5bd835b041629e456a87e31e8221dc47788711faa2e6485b80ef0dc3121c24f86e0a16f02cc0628b250c9609dc14c50b5902a21e2859c7e31e8142c60178226852b0a5450f90ad8aa22e2a49cc19b1b6d0a5650f805f12720a544ce50a19fce210e7e881a6852b08141ad90ad21562dec1c38ad516da025c0b981a7104a208c7a98843118a037414a8fe70176188485050ad8922126c856493980be287c109820506b6) (ReplayFast.packedGroup 6 0x2702898c65f01a2120a048c17d019602425c1c12d170521ce0db80fc90d33d044348872a25718541434f3587123cd2859c20b216543863a490e0a23b125c24489c0934f0c2c4d351198d3e1b4a88ac1750a963fd22fec8d3222917ee2fd857f0bf943de88790f59eaa0372592c7df04122c923fdc7fb115212ca84dd09b034142ee85d8185058543be01f82329717197c5c550bb9f4e42ec16250d38c3a0a22867c7450ee542ee353853c9f67153c7d942ff82720bfa232c465215b227c46450ab85623eb2847c2b1067d41fe08082c2a027153c3a38fb3a02642347f34f45826e141a5cec56d173342343b84b958faa42ea5c5c0d105552e0e37182f496f712048138062885710ac5b6c1890a7d2276877889c95ab1d1c3a28bc4933b0c8c1e087ff8f661ed43ff493b8c4e126c3ea8fe7211e23243d58fb291cb00fc2dc907c91030abc181486f83da14fa3fbc237054e0a943e187f6904f10c42a047ff846e0aac3fbc1f306091b862e7805507cd018e068806284b3203c44441ff84fa00fc3ff883e82d7044c87b406b8fee220202fc05f1276209c5c58b9900d607fc4ce820f11ca42ac5bd8b830aca031c56a837906be2e745b687e707461b82035c06b090e209c5c58b9900be09648558b8310de2e743f38653041e02b431e816b03a21e7c340845f005a167c7ad486f84b242ac5c180c700d6121c5cc8653106a106c4138b8b00be23945bd820b216621e4437820f015a3d140e7907f172a05b486950ab891201aa5ccd0ab17312e2e413805f0aba2e745c5825921562e644728b7b06f22b527dfc3a32255287e0168047003522f6846856c904f44745ce9119143e22f45bd820300be3efc0498ad506ee42cc43c882721562e643f3863d0f3a43d43a890ad16d93efe45e8b7b143e433c88e8b9d2232287c45e8b7b040601ac243805f216621e443790ab17321f9c31e879d08b643d439f874f1f7d447645e8b7b2232287c02f9132a23707b40785119917a2dec50f90cf17172e2c2a188bd16f6145c81b51138c3e20d2865c5cb07cd42ae24a806a9fdb167c369490d8e9e432a45ec06b04b2017c4728495173109664ce81ff892e01aa054c13502c9028e10590aa80d7096445e820f03fe017c49d8c87190a396456a890d16f60de41af8b9d16da05fc3a88355205601ac05180a914f20a1c06280f103fa011c082801a80d705fc10780ed01de011c060806a921b2b5402f81ff1cb2096445e820f1fda23941df8b9d17321ec41b6862716da3a3c0bf83570c2a02b44868287018203ba45ec8bd15a943362c0858b0da543262d68222a16f0a1c141861f216d41a61108223001e160414348bd917a287c12c81ff00be3fb472c837716f522f65ce8a1f03fe017c45e4fe58b463ffa7d0c02f171f16a411448bd95aa0e0c72c46a3917a2312179c0bb01b909664ce81ff00be24ec12c8b7b15aa321c6428e5906ee0de41af8a1f173a2db40bf8751205640cc179808314f20a1c5c786550fce3e8434487cd0d4617048304b8f84b22dec4ce8b9900be2b540ff8e5906ee287c1af8b6d02fe0de45ce902b05e6020c53c828701261f8c1049131015e4464310843f09022e0c592c6490176401253cc5811ffd0bce0ff8ad500be39641bb8a1f06f22e741048d8705263a3c898863f222e074212cc99d03fe017c17982111fde20441df8b9d17321ec456a82590c4e39645928e8f06da2db40bf8357050216a432049198fde41a2487c5a304da3f82179ca1f00be07fc56a8e59070644345ce406b841e01ac00d817b024207220ffc2f3094207fa472c7ef1fc91b860bf90290ea207f41aa81cd014602a4472879a842f05ec0be801a83ff2e6410b81d703fe08141058a1f16f60bcc056849f17061f7c02f90231fde0efc1968b9d0f6629e483f85e10dc2243c47983d907b6232c5c78569026e142c283421785e6127c5c18b99123202cc05f8b25042e287c17980ad041e017c8668b7b15aa43248988b9d03a240a45b6911d06be35fa866c2f3015a083c07487df00be408c7f783bf173a1ed483f82ab0ade099c4648a7911de1b8210bc2f3093e2e0c48c80bf164a02cc5cc821716f6433456a421785e61f7c02f82171fda0ee41df8b9d0f6a443c15588c911de1b841308a7892332e6488d82f3015a083c24f8b83226a017c8898b7b21662b548988918a2270bcc056820f0fbe017c8118fef173a41fc889856ea26b19243ef887910ee232c45088ef0ae2119c1fc866ea2372e6488d8a1f05e6017c56a9135173a3fb45bd90cd86ee43327f6c2171fd944d62a983831cb944ce2a9837b1cb9444e46488ef0dc2444a88dc2f3093e2e0c32487df0a8611042b788c31192226c47784670cde1b841f783fd14f201bc692511591d219b284fc5e100ca427a79ac17f205523967a88f3a84b31f7c104883d04b23f9a41ec64b0172230c4648fd51ea623bc7f9911b01b919c640788e485e726741798671107a2b54899805f10222dec3f18209088a3cd488a513380be20445bd82091afe3cd6864835f173a2db43a887e700be44c431e879c907b017c179867110222dec4ce82091276024c56a91311e6a43245ce87e70c7a1e7c3ce87bd0e9a1d443418b6d0b3e0d7c899883d1ef144ce5b68ad500be2c9414282771c1d44c62a1855d21560de45ce512f8dda1f32896c64d08c9))) (q (q (ReplayFast.packedGroup 6 0x3114920840f1845118e2b18561248d03ae92a8c9308c61d84075923d241a32643db87c50ac21ccc25785670a46131460545678f7e1edc2b08cef09b2302c2a38567182633942218796895f15842b28c1f19e633ac2918bf9128a12bc302848919e2110c67340eb992649542318761241a1d942b1856101d633cc67784c519b903ae0498c990f7e1edc2b0870119d6133429180eb08861e5c9248cf08ecb1be4826476199321d8491e8ce08ec310441fc8c31248233422dac4910176082488380de8013148c1e38cbf112a20044548821001212ca2d9c5630aca16e42db8c5707d23302257c4cd0a461a3c2c983c7197e225440088e71152208436084af096616cc2da85b70ec21d9409588d499af158c2b28c5b07d2335a66ec5230a26300262fc5630aca317c1f48cdca47b1edc3e2923c99b3169c7ad4c5d8ac615942dc85b718ba0fa466c5255a246310262cc4cb18f513c630a864088c7024c901845c81d7148c0fd81e90ac215945f884f10ace118c2488cd701d6271a278c5610ac6300464c87b70f8a159467384f10a26334c60583e924821cec62c8c330666095455052438b560f2c92152538d3e494608082c8a16309ac858524f8b5a49360178228a07b0a448c2825911fd1cb625f903d002e162439647f98ff2224c8f3524b9e3e1c3a453c605114e22a444988850842000447f40eba48203aa924c7671819491e25f903d0022160c7ad524587964484921d0430e524132920c5630aca480291fc48f181148f60ab8735209948ee0fb85630f8a15941f483e1060a48e62c482c6922f0a4448b51c5a38a222291bc561149a152460652358ac21594919c08f0c3e10b2918c7930abd1ff601280f90792134c3fe900aa45f0054058522d83d207c4915d2032312072a914c5ad1ffd489e1a1838ea44b158c2b0856507c20f8c2c380150859488e1a1838ca4430474833d0670d8d487e31e84a2a43b081490dd2110add486631e8682a42f158c2b085470a9e300260ac5630ac2301c2a28c14a42b428c1d952138fbe126c7f39211873a19ba907c80b0ff1428e8518876a21344243b8520d8ac61584904520b8d3a40f2904c103097d481e2d490b0a40b0b3c08e52038b52445a900c04b07c51dd63ea8774a3ff29348fec547148d47ee30291bd8b3246f28fcc21506620f028fbc54f0d6e20ac8facf1f0e1547ce3f5873a8e7b1f9c39e51f186520c127f1c0f70d220b5c08e8fe3057147be39885f8a33f15ec25946958d2a1a5c19f4f979f2e467a8f6c74f0a7147ae03c809aa3d305740a681fca3cf01e4302841ea037181c148901aa3cb0be412551e38b7243ba8f0c2f9058d44ee37a913a9ec301e43028f61083d09c60b1827102c9477e3f1856ea3bb1ca47fe51db81f61a5c25951d98f1e475e2d286d4a3ab03dc08c51d3800e0ae28e8c6070c5d473e1b18ac8a39b1ca436951cb90f62422428c2b910a220b28e4c7dd0765471e16b91c69f07047c7c1888507a9471e2cd8029238e22241ea51c781ee471640f811ca387040c79545798af20ada8dcd1b911c618ba8e0c3a3074a0b142c18fff187146fe303862aa37b0f547c5862aa37713441ea51b9910e3e1a8c5c3a3074a462a8dbc4f507b2120a8d2c3a3074a41fa8b1c7030d89336e26983d4922f181c48b4cbf80f2148c2104c5380f2107a615cc7908a2326a422c845232231e241fcc2b07fa32fa406c83f101a4612422cc5322c630944228c53234a10241f88cdaa36b1a7481751b383ea079c0b44845874a314c1d38265108946c639285f4985b0fbc2048c2ca3430e8c1d283a7050a4684141516384c6458a8d7c70300bd46b62c586cea2eb0e941d09174a35701dc04d428b8c3e023c14551a98c0e20ba306c60d083d469e05f81dea34b0e941d391a38b9e015412651a18b0e0054126519f8cce18aa8cec4f72337012c1f3519980fa1834210519780f2027a8cac3a3074a043435482caa0f700ec83d51938d12112c341518187460e9c8c05191807a3d8a8c7c11d20ce1b128c6c1f503ce05828c5c69f058946262d48ffea30f0d845b7518580ee027a8c1ca19142e0d8c510518181060a0a8bfc4f7206945f627b917b8b860f9a8bcc75f031e0e428bbc3a3074a0b1416185830022089a8bad16b066945ce2d583caa2e329cc1888b72a2df16841e5516d9eaa451a8b5c7b90f8e45a639a81570e65459e01791658b5a089a8b1c3a5074e45860248244a2bf192c336515d86ea24128adc39b0e8e234a8acc7e121cb081c87251578fd617cc34151298d4e44a23b9c7470ee5455632584990cdd44b605f912c916f1ecc3e186829163022403f845888cb082405d84650ae1227e056820f039d1e9e05d88b71162227c46184670f4e451a8a9c215077145460c5875b0a792e763ea8b9ca29f0304061801aa29b42d41d9514b8faa151c2b751498fc6451a797c7b51e5e0aaa179c20909220bca8a3c209092e15c217bc6e3025a0bda89fc32f227d45162a981a6a28739f41f88e70a283154c553513f8fda0f0289ec20502ea1524421c8430ad944ee0a08508972b1d145ca51398dba1c2a0bdc17b0391041e085810703f944de2f08416a26b0e8c0bf81fca26705fc1ab5113830210a429f4f498f621d543ac8f490b1d2fd65fa8491139527561438657222527064e089d509222ff24e0c49b091e) (ReplayFast.packedGroup 6 0xdd45694669919223bc33451af85b646ba577d22506ea0d74577522595ca0da457e52178d7e1af458e51f983c207b407451f7841e07228f8c69123c703dc15c51d988de339a8e6ca99070627928ddc039044146a60068220a34f083c074519f81ee30ca17cc2f917fa4792480c9010e1545c600a82869ef70a7c1424f498f7a3d2213dc29104f50f3e30b83ce8b1b16347bd51638b26458a632c54518c91d962cb876499b700a466d4f158fa23c525cac54717291e9e24687a688cb12442324b2589262c928a2c2052289439e10390e683ab144c0ea4cf18b7e33c2666c109199932ae1048caa98cf1524633473d87461cf28b4c02707a9305690b8c1481ff166407f4c2d873e469a41fcc2d107d3cbe0668f2ea1ff0e0c87f5071891641c2876c20921d9213e2a5884e99bb1fbc1e0413d827a3372889c3772171443e12a91e2a20f04d48f850f58ab2444a5b0c20316c142be102910e921b155c48650858ab242ba805c3c320153e8e3f183ac97f304445fc4f4d8ac23d327cbc38f072e05fc1ac4f71807207140924f6381fa04927abc5bf0b821f3278ac51923ed3bce36f82f49de3168c1394de3810601fc1544d5d8ade42b42334d5b830214f24dec497091226f26acc05307c5352e6a5840307ee3bca6a5cd5b07d6354267ac1eb03c6072a679c617085933c6307859d0b1d26fe24b8495091226fa676c5590985339e2e383e499c3013c0fe4cdd847a0c1266bc4e309d2378a669cce119a633741fe8cd699a733846698d4d07ea354a670cce719ba338466b4ce799a6352a670ccdd081e3bc266bccd71df93376201840907e23c5266bc40f07ee3bd2669ccd31ac60fbc6ac4cd388020fac6ae4cd184de3e8a666c1f103de332e89482c89993159406381fc879b0f342e78fc6998346243424cbf8cae163a655c0b9093643d47f349158fc62452654c0bb092619242334ca781060a2264ec7b50f7a1e5a63ec7e50e6531de3f691f898d708441de4c698c92484a633c17518c5319628690530d4615aa0d2c2050349318e10281a698bf233c43d8fb098671a4415b43e98ba609646198c1b07d13176192816487d3044461883e918f6316e2d5924498af447c6204c5597e612444e44c4f84c601c2619c5d318660962626c5ad0da50fa61f783e8989345c45ae4c3387d230cc1f78c56988f148c8cf8cbe986704446238c5b2486311c62d87b70ac61f142e9851f18661cd2623c3f907d131162d691cc89b7136c2678cea8e5b158c2b0872c98670ccc7fc43e98ac6159463e83e918a930c60fb81e902c5308e1c4879a983f0b748d746c589aa1b1260dc26322cd2ff600b82c697f7020c143494597e2153c5fd45b18ac21594042842c84b32fe464c894504b2113c22485b118852fe64a2825908a6326412c894517f211242d887c90f6e1124340844f19321f142b28ccd1956331433391230e6a333c381848917f92fe612c8945038600d464c85630aca04940ab844f002e054c1f18bf91e6633025fcc3f907de33224a2c0091875236e1048f568b6f086c2c891a884b300243df87b704b216dc3cb85ad1ffe30ea2dbcc4104b200242db8c3b11b61edc0e0900121320e5a46dcc9d18ee1db464948d5820243a488b462f858e0d622dbcc410f6e00e464c87c50ac240842db87351926328c63987031836151460945b78072445c11085af04d631ec2d9c409184d09660049189187500260048259087210cc64c85b118f509666208c99193a1644004923500760964906862f0b66326464e80090076096420285b68c5f16dc91a840511a916de90692350b6e235446d862f19d5236e34791230c5e33ca46ad20d0f7e07c4663868f0d2e333c65388d506ae494a2dbd20d0b2248d42db85b398ca16cc663821b0522181c1e48f97086233122dbd2350b6e18bc63545b7878648342c8821b0c0e18bc675912319e61344805887f105e16e42db8cd684b300ec91a825918ca48d464c83ef244a319a3b2c7670d81096601d8c7b193200ec9068259128a16443b288db0d1a448c67784cb0d2e20ec654833724a1251664c85b90b6e448c62f48db804e0f0c3038291043623444178f95101621fc8c2855520151d968918cf484b3181c10d85910eca0f0c12c8c5d19da1344347908520151d9630382910436164466385b319960f243b3868f1f2918be1f78409244a055461742598786138c48b8f8b2015002600488db004e31ea039c0730ec201e403b8c6881d70f5412c809e801303ac0048c99193a113463d84470b6103ae62080eb0072408465140eb801231043b28c8119321644906862f01d600ee01d8f6281d71ab464c859101d631ea317c60500f215844448883101e18ba3b2c6ad188200243e481fb05260a4463b8c63007207140928229044200642c0828705563dc413187648c5f238404f862f031e1d7c2af48d5838a15849184765988207dc0f4923d02d11d8630a82888b6310241f7840119a6490461940eb99321edc3e2916901d5159e34f91d881d7101482680ea898b082c3f183b31f6a0f5a075ccc919e646ec6754009993249540758c4d188e002462184c5188a49042048c22898b0fbc62144af895e302a004cc5100123262257c549149500262c9846318961a3c26684af098a31142db8008898b158c2b283e10b62002600484430c0a313a257cc4907ea)) (q (ReplayFast.packedGroup 6 0x39929acc51f026e142290dc7df24354d5e75e8d3f08123b3a774cee91a92350c2008d469dd33ba420784091db13ba676f84031dd14bfe14f92fea6ab34bc2018e6c88eb11d47e14d679e9e05a2263c4c709ba359a98ac6a926293f7e24f8fdea6a70fc473b53519c82390c1f88d20a69f39cc73f83f11a694d369a6934f1cfa0fb4738534f87f21014732534d9cf239b41f78e9c9e673c5c799933f9a66101c7384f3388223ccc6924f299e524cfc73883eb1cf93ca67348e7707de3a32707ce0f0522398270dc28d1e52386a9a5c7df2421428e3f090a321714b5e96b816087eb4aac20083f51d754d2608384bea68f4a5c2ee9210a68b177433752898f86171c09f930c9bbb1f2c3e492889ba337742688dd0834b05d42a481a4a6871f841d953418fc219b27e5cfcb1b614cfe1fa84011cc94cf686c8fb0a677392c74e87031d4136761f88d9ca67312543344deb8fbe37aa99bc20b266b1f8c2b88fb521654b767d28170a0670d4c96e90328a9b1d140ba854d0a592f261ae8bc8a667121c34251f58fb647d2998cef3265f076419f532d8d6e14642a78b9ca65712244ca5329a11a40928e5d1cb24c94c9e4dc838113254c661ba9318a64b0d9c1b48a3e97770dd41b48bba90b7211c42d532396fa0c3c5d353218a8e28e298fcb4516420da4598531d841615c298dc55125214c661b48bb8a62f23e43b740d981b215ba386c9030d721c3298ac10d09854a1618c8313163d2cbe1858b2e934f269c94289b6934f269c18c8313131d269e4d3805ea62749b428452e98d7a4ba2920c2090fb6125c9205311a6220dd41bd894ea623255c1b9899ea60f19cc98349a58dba269276ac48913853b261e081e306093b067648ed507de3b0245ec55311794c0e13582630609099e1818267060d223e44784169e272dd45b28b7720a62dca77dd30316f22ee41b38a3a97631b7436f8bb09ac30e045f74d4b9a96358477d83f11e253c766b08efb08123c72987c01905914c362e383e0a4ab078c92a530b947e15245f4530986ba0dcc1ba8a30a5b7078c96d53078b3a4b2a982cb9b06f62872529c37306ea294a504ca0906f62c9a981d303143a0d845b5530386e60d7451652f98f961ef43e487b525f10f3e1e7845ca5ef020403f81fca4bf1f2c3e4829f0542497a7c8c7cb0f924bdc95a8f90a603003400780d2868b04241a282c2a4db013c1f244f58dba0f6c93684f4a5ff18641434b8385622e0a97ec08b03f94bee1ce9294a5f340ec126529f801a08a288dc1e1223545162a9929f22894bde30c8284a5eb00540668658a5e700d47ba42f78f7a1ed43cc84530f3508b611682f6a4c3171c93052f189120f6c2b890ad220525ee24b897aa5df02fc2448466a5db445c0b052eb84060dcc1d752d7a5ae059a974c9030e1949462a79250a5230c6494852e7a49a09ca972c5890b161982970c55d25c14b8e7ec8225005e03b2970c63d19394b7e96f89f306c22b1a96fc37306ba27da96ec187050d4b6e0f980f0a5b318f43cb52d7826e147a96ad1f903954b4e0b983671fe94b463078640a59f18645fd52cd9e3e1c32965c5bf0be932fe32d8cbea5931b2c3cb52c7870227e2962c23900ad1aee35d8f94827f1414280813f07c90f461e886a90b1d2676191899d119b08dc46652c38f6a1f0c09b851d0e661a742824b13862602723d2c51b0a222c4a388c69d0da51c3638887a50e194b0609b851d0a0d4afe0c081caa56718ec95952bd81a607f295bc6b90fb64ada95dc20512a114fe2ab853ea5731afc08b84ea954f1af435c8aa6a56f4adc2b4497b891225ea95bc8c7118a240c47c870b0f524092631cc630ad520a62448517040a154441452b5810e0a1a959c4a10d094ac605f8467825a119a957c6bf00bd4ab635c86b714e522f645e877288cf0f6c3718466a4a30dd492852ab9d9e3b1c1f78ebca41f483c04f52a98fb615c2414c8290ad54a9e00c801701a54a9645e8774a54704b42795055a0aa15ba950c3270e694a7e7e8856ca53b1f6c5574c639fa2318a44ec7d50a9e15b2233c89d08cd4a6e29f8539030a40ba94cc37124953ede3f18fb71f454a5e3ef8570a52b1f7c2b4526d83ba119a78bcf1724d9497e92f81fca527122492546698fbe19a42b8529186e64942947c18b0306130a946c14106094a2e24b87db25153c6e6b68f0d07e23c6a945c2090a3615c406ccf5501b12416101837b12094a2608384c2a50f0f9406682a497032e04248899aa50b26841878992a4c702049315283838e1152940cca7070a3dd293fc17d030e0e5293ec26b1fb549ee3ed9240a4f3155c3cb527783160d6293ac055049149ce9258bd8a4e3492c5bc51f58d7247d42b8526f8dbe3c52936cd691e66354292fc1ed24be0a92935c18b03020e52934c05309fe0f9a933cdd319ae37a2932c7d10d721c2a917c00d245d496e92d8ae306162bea931c1af0161492e105924aa4c311bc02a83e4911f223c2b8525f8692022c32c525d86920a2292dc30f06322b6a92cc3db09e9495e36f870aa4ab07cc0744ef787fa102477b525187ae3ed47d1524b8fc643647d15249805e01bc1105247959a2c3435c8b0aa48b006405852438aae0632920c51b249615c2419c237220d02864058832813b1b7c38740018142000404e523d80963daa91acf1f0ae148c622480e8a44b) (ReplayFast.packedGroup 6 0x484241ec7df27ae126c41e45318a6212f26e0cebf1b8129ee9568a7aa87b4c5489d42b781f60ada233c48b0c92119aa1dc5eb0be2163aa1cc7bb0a11115e22b93cb08bd3c9e2cc85950b363c9aa1bc21703914ac6824868296b30b345ac50a5804a066404f4d7f8e4a42920cfc64d256106760cf8d6f033a35faa1ac67123091fce10d80770fe541f610c907ca54b1144343506b89a245a4835936c90af1f243db868308861a22429c7d5254912ce34784b285c30c3c15887470d72215c42982e0a6631fbc341485790ae219c9985433a4ea034479654318aa608145ce542fa7ae3ed49a14843840a210aa16c5c307c150862ab842a83130624a10542b826e50a61068162a84b062c87c84c12849509e0c594258eb60d52a11c3310775116e22a803708b550860c2801aa83f11f423f87c303e61422a0ec21326b521be23e847f0f7a21ba87cc18b21f1506e3a987570b1d50663298834a5b31f9c96c54178b821bb42c75415806a02c201bc0371eb5458e16e9162a8271fac34054118fd61ba4399540f80fe021441a41778206006a03dcf6900f609f40bb87f2856f1a5c15b540d8fd20eea210c6050841502e7bb8cd10b46445c1368166a81319242a8848f2439419e28e9066a80f1f7c2b74fb784163eda627c02f0092313aa02c6cb0d9a32faa01c3a50dd61f32a00c22b05554e3632a938ca7ff1f849e94f2d80aa4ffa712c5ed0bce163a710cf2d049934667108e2507fa34629ffc5cf07c94ff63788506a1a70d2c86953fba2520b129fcc3ed1a4d4abe35b92aea7ef1a9435087cca7eb09b47bb53f38b8a092a34dc69b0d321f320d3c2010706025c0d353f18b5a1b529f7c75106b14fb610383791e814fae103848d21ad4fa6103835f1e8132be1aa810f0eb61d5425e4b998faa153c35f8747173215a2656ccaf195a07f29f3c59d0be94cf63f0820b092a4cf29f2c6e70dca163a9f1c7eb20c21b943658734a29b081c8a653e18656247a8f5d1eb1122479a8a6d14d01bd4f7e3758832a7af1f7c9eb53dd8fca1e5a9edc7d909364f5c46388c9120623bc38493d98f5a19ba9ebc209093615c29eac7950395419e3748506897712ec2a048bf8b3622fc3489066a7a7192c05c909ea7a3161c2c584c3002e0f92697d33f1a5e3a742048e6ca79f3a8475384d71ce94cfe99f8411080a34929e6c15f26994f2e309842ca7930f8498693c78b961f329d9cf570be936366c6803d08b92a9e55393b2a78b09ac7fc4cd988b6336422b53c384da17ea9e0c3f11ce94efe7268e510ece394a6c6c45d0b5e3632476c51511d94ef62c09116a7771b8415593b98cbe4c329dbc6e122854ed60918121074e417c0fe817d22014ece02f8aa50d7e2aca5c0c5dd14ed26565c08499091626529d8d02705594b1603492c4a70b081c7a053458fb24d12476c6490fb2177433788ed11e622d49c253af826a05829d6c5890da54eae2cf85f50b123fb29c2c8a109e946b62d291ad0c814dc69b585c30be93cf679e9371159a0d74573537186e20d7c5b34f3d95e63cf45b94de99bd23c3a270d38526e2138292cc6dd0a2a49629d4c58924d94e069c08e6f1d4e13a46da53a789ca39aa9d2c57f0b0e19029d1c49322b14e861f0939f87ce013c41a51cf95de2b1c8e78ad6a73b012c038539b9cde10246985399954a177455153979cde3a4c2698db4a65f184432042f590ea21c442c8867265e0bd29cac7bd0f621a0a9a3c7d9092a4d1a86cc7dd04163ec428d90d8a72717b42f38fc6a72304d4183538f8bd217bc7e343e987d232629c6c5f327171fac34453898b8617da90ec7df2439067e0cd819f1b5124e649c8d8aa70f1f7c3ea8beca6c315442a28a3893d315444f452ab8bc219aa767cebd080a3b3a1fad2ab07ea3b0c1f58eca83ab15140ea51038c9a440a7bdc6191ef54a3637a928ca4eb173c93a50f58eae43d2428c21d10a1427e24c909e9c87393c72083ef1c854d2e9a592968e0f19cc9b047058fb615b22dfd33b0e0a1c1c75545a18b7e16842fb538589c2137426f8dbaa6df097441b8874a08b012c6734f21946a15245eb4de99e42134c6f44fcba6de3f2c82253838b5208929c0d3811b76138c6d5538189ce139473a4e098b92091a1dac7df076a19b2687cd211c9e09546f84d019a3a094c6874cf79a02094c67b4d6d94ba29941898a589a2b38246b682531a29382612b82511c1140b692a902ca6ff171c2378660a6fb49540b1460d8c1a05c29bdc20b040a27929bcce4f1c821024690537788de450a67fccff07de34029bac5e30bc2303a306cfa5268101f603e860c93d315144f4507d808641f26e3cf4f209d371601191fa9b8337046e384d11b894dce18e831515b53b4e22787969d8b3ab42748db89d7f3afc27484d31da53afe76284d51d7d4dc675084e91b65138673a8e6d09c236aa9b7d04509aa13a4735536d8d1e1b1a9b5d36d1cd24dac692536da6a64dac1f58d26a6a74d4c695536b87ee100c7324d4ba6d2352a73cce791cda0fc46975369a6d210341ff8d24a6d334ac9b3c4071cd14d569aa8e88a6cb39e469783fd1d394d8e6978e9d04aa37ea631c20518c54d862df859d0bed4d769ae935f9a563a342048e68a6bb4d74200840f1a494d7669984031ce14d6e96d911b01e233249365143a28634cc69383ef1a49450e8a183fd0812)))) (q (q (q (ReplayFast.packedGroup 6 0xc648e5915c8027004ca3b548580265212a3cc01328f152b600994ac81c3004c070543b802650eaa0dc0132835505e0099416a563004c958418980260622a1bc013286d085e0098216a71f004c9c7539380264e4a9f1c01327c54f9600993e4a76b004c9da540580265012712c0131c49359e0098d669b8f004c6e34cbf802632fa678c01319e1453e009914ea203004c880465d802619727a4c0131e91287e0098a1ea0cb004c832506180264182824c01320912476009891c909b004c42641d38026074a7e3c0131f8d3d460098f509e9f004c7a7413b802604ea00dc0130035163e009858eaa370da485554e78d7e153c3b8485181ee1a4442854bfaa361162a2ec7bd0d114c260f793088a2b081428a5145840a4512a17c20529cd16161b68584a7ff192ca5f52418dbe49028c3c3a9230d4f568c493d4a7d7082ca17531d840e4ffa962c0bb27d5497e06692c49f23497c7c8464d8a221932409c18310251a963f1931c8a631a94298453f8e9e14fa8b4c59b22d14e1e192945c8977081c9a14185830a12ea82fc7e3270d4156009905e917b081482a40d98412036228ac7d5117913d628a84f48b7f0c242df4f918c323e42978c51125e11636377858ca64b0d749924b138fba2c4aa8dc45f0ab210b2314c5990c5154660638834a2231f7c8884279867e09e41a042f1804e461213cc27905e1545e2ef866ea0cf04dc8335515854a1ed40f283c0a7db4fbc1c647d78fae4fb2a89c553014554462f09214a68319242479340aa1f125c86c45858fa6161299ec517267954360bf838f03a15386a70914890270aec1ac47fb8716204a08ac113022a1feaa85c4f70dc154261aa83510c3a2feaa83c7150e421f32a82c6750cfa1a6aa81d497123d540624d8996a9ff1f0c3da8732a9fb1b9c2e851098fae44241d64d89893a362283ec0130eaa1d647124d898ca61fac34483331eed16f62de907c833b06746c454fb8ca64e2aa7cc36f16f953de00981f30196033c0b480e102c948563f09214a9eb53d46a183fd1dbd53d61f883ef1a914446104849b222153ce1fe8ebaa9e3085489f52ef8fd641ba326c64d25dd317e3f18c5e9a7b34f41f78d40a9df0fc42048ecaa9ab1b8ca6a54ed8cf6450a99ac20b266953ae22481c8a9d3121425154e78aa24b4aa72c7eb0be61cd299ac4952669538e3de879a9c4f102471354e19eaa21f2a6fc6eb060953763ea856ca9b70e146355095842a0c943f483870779076627981d9212953663ed8568a9af1b7c189870aa9ab129c95154d3893619b2a68c20d0391533e1ba805ea99b0c7486c52418bc60c549204c5f98be4c72a65c5dd0cd553261f78daa907b082441e4fa386ea0c647d154c784124222978c64d25e13ef62f084951f794c5e98b88c4845b0c3411654c5841a0724a61c1eb02c953061ed9102a97f1f84337530983e21f32776c17f06a13b9677283ef1dd9461e9849186825304a424d90fca28b1f548a254bd8fda0eeaa5dc265049552e619482c6a96f1eec3d88736909f1cd43dd87988d47154c10287d50a1a213c351856ca19f188486754b58592521aa59c211227d521e10a8325026a521c18153e98fd240723b9c387284516163138772802716140098228a68f08441c59030a1e71fa484c44a98a364d1a095c12b095213ca3d3c3db21e614443d34fb58fc645247da93e8a963194c23e47a181a21e82a57c59b20d552b62bf85890bce4ac2054c32b015152ae7a38b8aa9532974532831914ad529e1069134a6130dec8c15187a3064c248c354a5842a1fbc19283c0a57f083495f54a3893a3cb2a50c51b0a2e2a92a4fc51b0a2e2f6a676cced03955276a298fa920b9526e3c4877d0f99526628d83192495525e2e586f5233552563ef85dd0a36223a421c5511085524e102854920a952462e586e92335523e28e919aa91b1474900548b8ca64112a44c60f0c221f3295ed2f72579255e1bb8956a90f1ecc1e054858cba163c30a82a8a9071ec435554818fca1ceaa3fc10d1f0951f634e84c2a8f71f0c3da873aa8f31b2c366858ea8ef08349da8164a8eb0e045de54738f264fc2a38c26b22cd51be89187388ec318543b0422584c60892a36c7e70d1151ae4b1831312bd474e3d987c30d1109f619c91d304f91d863b08285010e0aaaa34c0c50555514e09b86e90a3a1412856c17528a541c605d851120e242b49eb5467840a15242b75465862a2d6a89bc495252e231c4468495226d4aa610492a8a8c718f4a30c7e720dd386e1ad8e1b203d2036406901aa8bf3ab46c782911c39517610a93aea8b71c5428f545988d23cb2a2bc7251f954f8637593e0a16b42d406d5455865a454a349c6931fe5508e3f69422a8a708142a494070d4614b2a28c5810b161b528c1d18326124c9451453d58746079c0f783a1071a4f541c7516989c645a2a27c0292389430e10a90c2a25f158c897544d8b12160c2fc544ba2520b2a8c7c37300bd41d6969805e83af1a3c07c918e82ef03f4092814720e90386016817681b7036c0eb80e0a7b31f6443a8877120623bc9ec870ea89315b427688ad915a23129d1c0bb274514be2b786a30a5d511e329849d0d1110a6214929aa88b1fbc1dd54438ea2204aa20c643053150fe2bf85890da94bf61bf893a85c30da417052ad8506021c97e52118c963afe3ef93d70936) (ReplayFast.packedGroup 6 0x15941968f2105561f74a6b8907121222e443d92eb148a29045238a0f041604b49518525185901ce0f88bf9001207c41f48c9918e6094c1cd83db00e6158c821806d0a3e1b3411445fd8132073c2b08529944a15245d444d783ee07a40b443db87b6136c28d8c8e87b700240f887b70f8a1ceca3881f100120fa464c83db04aa309a1edc1f10f6e1f1439d8333073507c600488330ac202640e787b703d2135c1e08f2103e2135c1ed839b0be607a40fb856502d201bc44f8527937e321a0f8c1f11fda00220f8c4d70132002403981fb03ee07a40f886cb0b62136c18c851b1959136e04c81cf0ac212ba26bc3db04da0e6a1edc24f0012167c1ed8099039e1edc0f485610b620f04790831718e50f6e39386d300121c9ca26439b8132073c2b089e70a922a8204cc009073616ac04c84cf18ad0e6e62c80998012482c04c8cc709ca135c6258ceb02aa30d43a480ef8812326204cc009241616ac04c911f18950266004920b18b6136a004c0730a861efc3db85630ac215943cb8009279610e400c84bf013203bc67784cb199d03be26683da81331edc3df854300e61e5c00484330aca10fc20d86210c7a07ec0f4856101322fc4604894501de271a04cc1cf0f6e1efc2a180730f2e18f4004841b087e10cc2a4862103f607a42b28a4114922514077895280e7073c04c8073246d02662a285610aa2153c5274009839e002404c84890736152c2b085650aa2290a1cdc5610aca151452140998a4e0264906839b09ce21a21cdcc5119d213941cd4527899a132c674839b8886333a04cccef19ca138c2218cc6801318840e785430f7e1edc2b0856500e648dc3cd863d06b6002404c8a41148e29242938529091e1924aa28f21070e28ac1cd85651482192424787df0ac629140fb87c50cda17f447486dd0dc6219c5258a25067e0c9c44040998f7e1edc2a181cf00e648dc3cd835b0c7a18842b085650a9208145f88b25181219243068f210fbe15842b18c01013223cc46585710a2631dc60540998ac215945f886490fbe19b2004c1cf00e6002491b4073839e15842a991fc8013338c2a187bf0f6e1e6c31e86210ac615842b280730a9208146008bf1164a302466f8649089630f40cd85110012174c334407386b618f431081cf0ac615842b28a49148a29042478cdf0896110c61e8cc322d2009c444880f128a026403983870a224cdc79049458c92123c3ef90a71f92534a2d8c1cf0ac22e1c2a48a1a839f073c640854303e207a4aa481cb015e16c4231c5810451073e2a181f103d255240e592290a8607c40f49549039602bc2b18561039e12f417ac5830451073e231854303e207a4aa481cb015a024c17a81cf06b61f243df87b70ac215949168fff0f2e168c4a28c8b0a462fc44e38c0d017608243ea88a721ca30249988bd688c7150c0f881e92a92072c9148462914f02ec32486272009227e2b285f30945118eaa4886909ce133c2728cef08c6333a434cc51099a138c6258463188520ce392904c8e934834826872520f633bc1edc4e3198d0bd617a81cf0ac2153c2a28ad10e920f6c58b838b15ed1d262b18561161d0f6e17a850d0a8a073c1ad85610aca2c0494985610aca2c043f1820b0f8a0c2c18b8adf14c220cc9788abe85eb158417a8b06877f082c28986dd22b90bd62a38b0d039e0d6c1c58af30ac62c1456687e307122b9c3a4820b05ea2b742a181f70f8a0efc18182af10d23eb21dfc563160a2b343f1874904160bd456e832918750ebe4878bf8839f15841d781cf077e2c342a38b06877f153c2a28b16839f07c42a181e9039e07341d7889f182a0f6c453854f0a8a1edc0f48561172e0dc41df8be8914f07c42a181e9039e07341d7889f182a0f6c3db88a70a8e2e341b883bf17b9274e4648f532a69229e2b08c0d06fe2e1a1edd20d0ac2159465c8cb7088a10d42258cb1196a32ec2658523114e2fc460691db0ece329465e81011e761b44195923b07b632ca44fc3af0a8607c444f89458aca25142a2854717ee12444e649458ac215944e984911289274e4e3854f13a50ebe2a181e903e2073490681cf0126227c3df87b70aca1e74310844b087e18f422889bf075d2c962b08565247e2fc21d7c5610aca337c6628ce50a46132c5f88c09164a271a17ac6e306160ac417a83aeaa93445c2d18bf8987707a40f88f772002072c61d81110011551e00a8070aa8b082c3064f0b8a323c2aaa1c6bf0aaa1dc2951c6e325454f369e68e429ed318d431d858e91ef18dc31f93e484fb1a442cb87690c0e1b1c47b8f6901e609f20ebc2dd03ad12c607c84d3096155067d390f8a1ef025c87b553f98ee017aa9ec8c92a773d4c7a552798e9e49e2a9cc809230954de374873691d7080404b88eaaa6b082406e55338fbe19ba451c0b911c5205e10480b90fbe192c451889b102e230c47480df27ae10443375531a3a23d7c8cc552f9046069a843c5590302421aa96c59f0da933862ce864080a7014c67050bd8fbe42f2a95c2170395187e047861f050d421e1079086aa5308340e65527841a21040e45525819e006aa91c37701454cb6104932c890349d42408f2ca11705d4102852e91c7126c104908a915722ac47155218e9e1e62a8fcb2116e22d6c0cf8b74aa3b1a0ca3bc7c30f6a1cd29e3c58f121617d28e5c5c7278d40961bf9024a2bb)) (q (ReplayFast.packedGroup 6 0x4c327e4c655074e1fac9f282b89b3319e41254d979b2e36641fe8cfc9f7f13946144fab985213a47754f8983ca07b49154f818eaa163a7b9d12f0de2163a7b7c6df061e47d206cd28b01b2151c5f34f638b160a2278ac209265a1ea478a4f578a8a153c5f44f51a8f251da78dc7590b1d3bde86283590eb612f276bc48f137537363f292789b37366c3818d98820f041c8174d0d8f1a0ae2685cc0107c934266848dd31a1a0fc46eb4d099a1210241f78d0a9a1334241fe8dcc8de71bcc377858e8e471c5c39182b89a8b0e9c144813b1a870d240fe4ce58efe1e2c15c43f78e3a1cbc15c43eb99ca0fdc6a283eb1a850fde1fb84031dad3b9e27e82b89dbf079c0fc80f09c4f03c40fc935a9abf021c0694d558f721f2c3414d1d9a3a3b7c1fc8ed69a3b0fb42028ee69a373c6c77b8d5507de357a68ccd191a3a389c68d4d1d87de0fc468e4f4989ee0f8a79dd3e50e693b8e0a3815103f933a6a7a8ce91dad3b664d4836d13713b568fc91f69cff02040584e21a8ee455a6f2c5a909e133be2bf824a92af255c67747c5845621143e282fd1602163a6f0c22b108a07f47a888729bab1f943cc4489891226ba6e8c1ed03ca07326e7c7bb0f621cd26a3c1bd036207f2526cd4706f20ddc526495786f2255a6a3cbdd070628d2677c951070626e2675d501171127be8e6837706f227ba674cee70812351265ec20d1ec92fc631c87e717e21ddc65e4ce59dc6351c1f88ed899c74f942b24cdf9e9e2b7a66dc7830d35335634d858e999f13fc1f1415982b205240fe4ccba5ca33c2663cf4906ad331633c824c998719449f14cbd8cf2163a65dd1f30e7216949f24cb982b6052c0fe4cb7842e07f265ac101003532ce25092e30b464aca3b6c7670eda398a658d017235532b60bf81ca90373d3c40d4ca5a4b62b145648ca38626017a64cc97912ee0c4c4c04c93831214f2647c497134d1a1e3d987c30d0d322ea6f83050b8217d209fc6e9027d20ce0468089106516867bc85a10555321e3e282c691a3186c21645378a6e4c221d9d36f0765224e24b8ed48afb0e8c83e82b88843165c30283c70a461a3c468857d112622a42104c81830e006a63dc107003531ce0c38183003531be2888b7498b73ca4822935c98b3192c9a24c57892a1a92628c49718bd312e0f2910498870e9409a81fc98831fac61ec5f320dd30ee06580c1094530de2ce9388986b0d0c7d44c31857200248ec4c2fa0aa0ab215bc2d1056d0146028804d03f912c634784b0985b1ba428e8736985330a46168de109c6373a616c4cb099a3752614cdd11bc9309e04581fc98431bac9504c158e8e0dbca184c0b8176192484f4c05842205fc1c281c894db3aa4739840907de34d48228e7e80a72a0c536805f062629c2004c00900a5300600491ca97f300249e34bf180125412592c0092a0d2c5e00493fa961f002495e4b018012522256fc009294d2afe004949a802700240094177801205da318c0090c612a8600491e894c300249564a458012512a521c0092691287e0048cca928b00249d9493780124ed2485c00925ed242600493f68d37002434d489f80124f22439c0091c4121a6004893690af0024a01484d80123d8a419c0091f111f360048f568e7b002439e47c5801244a23dbc00910e51cb60049134820f0024083471b8012287a350c0091f7d011e004804685470024151468b8012242a33cc009207516ce004871a8acb0024426456380123e022b0c0090cf1135e0048faa87d300247b943af80121a2a07ec00901f90ae600487cc83fb00240fe4267841a33d40b242598012014c1f24003800e000c04d41fb80121ddc3c186372076163a0fbc5890d420c1c13390dc801307dcaa481fb0aca158c0049201113e0fa43db87c51882326401483ef209a057c39a920b19aa134c07c91c510ad07ee64781f71932101444f41f799a200220f8c511180907a634b82b8839f05d4a49411f8d220ba48cf8f6f22c5002608f800903f607dc0f487c5039e2fe401c85a3044e05a482694e510d207c20e7c0092085047e08f8c991066002426b411f8012174c5fc904280130024136811f0b66326208fcc7b001209b40e740ef94f22fea004c0091ff231ea004d001075e096464c80ef1842165401483e90012324c2b0872d01f2134c42b8889103e047c0c781990abe30a43af879320d630da396cc350e5a0fbc61740ef875e03ba474c68f0b6d0ebe1d788e9209a30c2474c1e903ee22fe398816287d30fa493e8c2707d24fd464c8409113f464463d48698012324c0fd81e90aca48c425148578b2a336a3e4c2c7002240821f4c3e918e51efe00c828887d30c240fb83e90b4633440f492ec8e93003412443e984b20b743a483e919451d2612c82dd19460964167822b061231bc2d687c503ee0c1434f82c7002208a2363cb770a8e2df2336c2dd00bd19a607b92048bfb168c1328fe08b6333440b042b785d20ada293c5c52975149622292a489b717142fb44b3a4a6072a210c421000e12ca1edc6c70af63d9a1cdc2d7117d07c60f480f10aca149a0e7c85703f607a42b281cf088a03c429341cf83f607a42b280e90946149a04cc5dd0bc227b2039d44f1f0d002600485ad044600240f883e904561f140fb807307b61ca42d69119060e17f404c85b109b60c2428586ad039e1f240fd85630ac2) (ReplayFast.packedGroup 6 0x3a42a6bc7bb0f621ccaa56c49b16114f3e7318da909d2395299dc1ed055139b67298da709d23902533ce411b4e134c72444d9a79e136473684e31d35136626e84d91cdd294626289b08e03160c32045158a2a276a04cc09914a2178c4f545bf8b7e4cec72787011ca51456533851514b53ae665f84829d6f36040128daa9d6b3adc75c83ef1d6952562f085dd152d3c2678784e71e11522624f95189c2b461404f80791c2951d61938ec8a83b078c0e4457d8fd615f20fdc63f03f5047e16e811e83af13540eb508b8a92422a95cc555257109f616a827ca7ab0e04aa153698faa539a96fc1e529ed24de1068936a5674da496f4afda5662bf29b4c3712839410e14e904298b3126462c4ccb8ce6332a0fbc6a903ed205e24d881691db122c476439b89d20e6a81ec02720794d5635394889fa708147e94f0b8fb63c2a853c493214d4c3e90193d4a4bf04cc92f41858ea60612657c3430b06160498782888cf308ac33c407b843601ea0c1c183195d2e6624a9494901b0a44406436986d22e62992d36926a94c5e24b94e09f7f003caa34d618fb61f545f74a3d9ac228f2782c4cf1f7e3c12763c9090a093af6a3c87368c5f04240fe43f387e63af41f68ec6830f00640c3862ea57b28f418a8a22a25f393c2008e409f5753e45b24f01a64a51d2546c58b0c3a4af415c4a7d8fce52b4341864f28f253fa534ca91151a29f43268a689dd73bac7d58f01185107c628b851b03e1015e09d84f700ad38863ea93170add35563749480998718e43f390611f8e44ba5f8c5f3198635545f894c89aab1f9c6aa8e2099871f9c3448cc30d09388645b94ad1c421a2ca3c4bf1845621143f386390c662fc479d54d3a0920ae2a64cfa104e53dce7b982b8a9774e4c2d952c78fd652b276dc22b108a012488d80509a932b5c76d8ac895fb35249638afc8a2b0dbc28a54a78fce1e72a4dc24f1eed524e18d946515f552261a382c48493014412452cd8fb61af49668f0aa8ff1a6c7f65465862e0c7402f4edb86f627ca702c74f057135261ba8373140d344e6898d4904a23812689c25704a6344a3eec4e909aa3b6a1d6c7dd0759517616393eda7da0e5a9b9d37315f60c4457153e3842e4f8a1f9c3ff07e63aeaa27d1510982472a123c22b048e19e6422867889af161c2c586f709ad512e35c874522113fc6600907c99671a047f88cf28943128465953619c22102468b50778fd641da8a0d3611e41279e8a089e694434acc50c837914410dae1b58a18a83b0d7c1bb8a16974f2f4c5d38be30c9a2d12848c7d5212139ee73d8ea29a4f10446935411858e3e5aa01c73502be31f27c6cf8f0b1e0af41c74e7b9a620ff473d46f187fe3e322e8c6f10ba12a0e1d181fc80a72a0c02953fda8f21e629fdc51d26194d5e019884c93c327b44f0831313c9293e2a28a4e9a834d5c6a0840f08063b0a827d1bb209d350669d84011a814fde8b98734a7c731cc1c94749844608842bf8748a0e715fc8395231a462359a0ebc02103ad4dbe7a7801b01fa0592518c61d050916f69b78a3114520db451f43c580f20f142de53c98fd61ccc3e393c8999f002466781fca7931fac399941127914f2e67f8d190522346a9e4c7bb113d014e029805f063a5192542ca8515320c4c55953c78a86028a9dac4091a694bde72f8d2308123952971ce5f1a4609546f9501f9c1a39441478e3e9c3735f472882931c7d383e70d8e0f203d4af62e086f694630d7c1bc8a3089434af49da845109424b8c76f935d25ee4daa9dac4a1257a1a149d9c5ef1ffd4af625080ed04de4af29b7c37707060dac5de535b98f230942048c96a6931f9c3cc53219b160a3470c53099b160a4c75452f78bd25072971c4a119a24af67d08684a5670dc41be837f147d4ab674e84011cd94a966db94c91b594a8615d838ea52738446c082911ce54a2e2ca85911ce549de7068e51052235f292ec40b1ce1496e3098834a47f1bcc1814cdd842a337291dc6f321d5022e045925c80e713a4039427183ca07cc13852398422337291bc59d23b548c601981669e37168c7ec470f8fb21c3a6e3c0ab014a371a3aac3590eaa3c6a916c59f0d9f1a6c367522b8b46445a906cef11ffd482e2ce93e7274a1e2c3bf8944a40b4f741cb51fd8f861ed439b47598eaa1d64a1d51f7a8fe3e3a8fac5c327f93e061d182b909ae3e026a1cd4314c13bfe75e87031dfd47a69f287328ddb1f9c37682b8a12f12747cc82289da31f9c90c4ecd8aa64c826e1cdc31d9a3b4475e8f870963425c2584bb984ee2ee28edcb010c81473683187350dd609328aec61d22b9472e3ad9276a38b1f9c34151a19b3a215a8cfc63f0c6e1bca6cbc1b71b2d1bb660083e70dda41828b1cf8f0dc145761a58284a26b05740ab81caa253109c41a42fb85f6321a88cc7eb2a3944160f381f901d143763d8945c88c70a0c142800f08c543162bf88729b2f445c0d58d96a13f120c4df4c218fda308283ec00907cd41ae028824497fb15fc88b42fd85fa08a4006801124720f9217ec57f0b062ff41f2420f841e072a17dc2fd05f609ca826c7bb068e0c1a686c7811a19410e8d081e52085039e07380e303f9410e95a858710e540ee37982b89b3b1eec1a383029b2f15fc12c4cff9b2e33fc2048d9ca05f00241f150178fca215a677c22104460034677500589ee))) (q (q (ReplayFast.packedGroup 6 0x33ec24384d704e6524c2858cdd151a12849bc83150c7618d422395751ada0e4c4f089ef0de62a121c9c273144e4dcc1cb819c862b135c66e937919f6121c13994930a162a3425088b7123e35b41c986c31a2a289c18a8293012e154c99b89b899f7135c9ae4a27a57a0c741888a2693df27bc6b649e19ada51ac04b89e0998726e42a989509343082487b43938942524c4f0946b2aca2a142858383012e125c37943159a2a1b0c68082931a260e4c1a19047206e4af404b89a1062a26da546c73d09ae112c9ae473d89ae09cc66e88b7123e014c26b93788e13181c3028e1e8de72784a35820521ee076c8a246ef80fe3b8a166c2cd05b638f2350c7e3039d19fe3ed92350fb61c2233dc05f16e60c4c5ae45ef88e2096226bd22b09ae16f6420918d189632f428f816689af48ac2de81670d4233741cb838d0ea2463433f87cd0de61bbc66185bd1d6e19dc39e83370ebe312c7bc918d1082059c66e867b0cfe198c02985ef0452003c0088c8727de0a1c2ff84d709fa13e4a3f934f1f9618a467d46f38cf611249068d7f1f3d1a862de918d10821bbc66e867b0cee19fc6838ca5208e247c2e085a304521bcca3f801113aa287c350918d151a059a683c5bd18963de48c6884102ce19ec33b867f198e383c2d18f770452118c2f480111f021eec1aa8cc3190d331e9d98f76951b48b45468cc3a51a147a546c61d05722a3427c8fcb2ae5299e01480231a0d1bbe2de85a3222e312c7bc8229001a46347bb85e91ffe502c66e867b0cee19fc331850b090e369c9a886ef07ce13dc7b58ee714ce37124eacfc70f311d8607b80728ddf35f471f8e1b0332317c4fc4687801207f412c80cb003516f62d1911728163ddc2f485bd207249a49b545bd9eee17a42d18229001a445c8c68cdd0b7a0e5c3f3936b1ed645ec3298cc31ef916f67bb85e91fca34842d1911718963de41148011001e00348c6884119ba1a1caae936b2af23dac8bd865313aa331c7078cc30b791a1e823891f0dde1ecc3e186870de60b243b088f496272c4c4fa55799cb2348c2018e54aaef168c11455758de6247aaaed55d21f63292ab9cadd16160c4c5795561892e4c42795cf4f207113162a884c4984f021c6134cf7a48a3caa350c6a119ed49160089244aabb5584aae805f062a2b12ab8c0af014e3d3aa77c101143d34f6381859303ad2f0e5a88277178534ee69d94ef1a7955be27187670c5155b624b89929a03345436182911a013c1e3738f06aad71dec59255698c9e19447a854eba9d6073254ccc5f1531559e62f8a5c9cbb398c73087671cb953ce6f982511a45537610494dc9e3b362c2048cf88c5318a447f47618c2a3c743b051bd9b72368c1488d6e9a4339048de8d20a82f35f4706828d1c7d4c9e92589629b8b4d442348e411a4239446e28e44a6234c449938950a37b100c7234ee7a4ee457477393509a773b0ca798d3a9bdb181c8de4d019a02095c1288dec93bb277413b89e2a3eb1d441c65127a24e074276cced906f226e41af89ac9f17131454746299f1618a2763d1f50b1e505c7634909921212f29cfd39f28594dce01c93829adb4dcc6b64fd99e5a3f6253fc105058d29ce53f8a8f061629caab2ca6512b2297452c95638a36125c1898c5ea2e30f9c9dd9170953f144428b8a9eaac3299452c830f14ad424e0f29092a8d751ac4b7555f8b8641f2a49d1bb02cd5196a3294931591557618d830d15c5556e168805eaab3061c1ca53b18cbe1e8406893b09fc71f342c74fd9a51a0f846ac85cb060935de32f8d769e3b1bcc7c04f078dd20f9a6b4cf1d1e0e35a42008d509e0f103c2018f069aef03441564cf791ea163a361c6c319ee095c1288d769b2b447c22c46f78572300437b4d759ce639541498d8099f739d46d58fe31c591b262d68fd88d87365467d82551ae915d636485750d851ad635a882eaaa31b9caa855578e3e1c4c2b2869b2a59487624a921c8c5b0dc481b45cd8dc23e147a385010a06173431655558c4e19aaaa9c64b1bd555463728f68aa9f0414164554d8fda31aaaa5ccbf08f9293e2a8854f149d55265ee85531469090e375865d048514d622f84590a6a2342380c58b0e01551e5f6854717c9270e1b6909089231244247849b1385090e1218564961b29345868af306f627f2a4ac7830eee40ea659ccb308b150760f5941c837f06fc0d981fc9e0b199c6dc4eeb8f8e1ee43994bff837606bc0fe49d78b7e017a317c2c925ca287a248c9d709222ffa082c1050c5d30a67758c2909ce3c12792c7c70f721cd2760d4951e493aee75d8ec0aa87169458087770c81090e12194fcaa3b317c53855198ef21d3c468845ca55b36ac2658db09e7336dc75582d71c712a0e79c869f021304240828a8305892e0602f85e31701499e6d38e5305ae38a281ed03d1c193c263f2873499af499c66b8f08a4bb49749564e058fd23812a83d2e50d35541616f8eaa8c3713145b946178c2e186c1fb4eb79d6e00a40138d6e9963181c658525daa0a4974734550587fe54062028e8ca9f30e0c1bb8b7ca95b1b342b254758fda1baca3a4ecba95a25f275dcebb1d860fb47654ebb87f2101475d54958bc652545f54f25a92a2a5266bd26719ae139479254f78fca3cea81dc3a5207552aea559130a9eb30fc63691c789d2471aa73c063204e1e82a70cdaf09ce) (ReplayFast.packedGroup 6 0x441a88c1711663e9c17e82fb26b122ce8fc8c81220a084c07480c51a9a22ca1a8c39727da1e2c3bf86371f4e35da06ad191042603a406391f901aa4a6c1a893cd1166209c9364351866e32c41a848b389424f3427b92f71e7a28bc4598efaa53746448fc80d5071a4fb419b8cb185fa32c2921c2c3058a0bd600882f4a3eb40dc53843538f3e0d4c92151d986d62b344f99057159132069f6835081fb051c07e8ee3190229828dcc22b108a4ebc4208872a2f71e5c8fa879ea0671c942fd4fdfa51a4f8428f4f27862e0c3456d48278afe4eb23adc75b104d3c463a7929a9e1f4cdc5794827904e454273eca2127f240dc5644d4d8da212842d28fdf1a9935de28f8d0b144e142253fc10514fd352e0298c709a933c9c6a48f0f0b2e3c326a4c5910b263c4268dcd230812397a68ccdb70812340a684c5972371288657e8a2087ff0ffc8bd8d4a815702940558f4e99ff47648a14bb386160c645d94ca399462d7a643c13702c913c681984f0944328846a44a7f94fe4b946434ae595ca0d9c4fc42ad8dc20ab46bb930c996333fc68480252796346467f8cb11a352bd63dd87b12a850d961b2836a833f4f04a358c5f15e2067c57a43fb9a660fec73e53d9a2a2409c14487570a710eb61d685dd27b129a662f8a689dc347b41cb49a58dbe2692757c1f3021e3b9a6e4cee11d5e0b5c6e4552584aa3aaaa83c7d50ae14c2e4d9854713713b36766930aa3af1c048eb5501846e2e2aa7cc91516e52886a7c8a20a2532d8c8788b909f7b006c7de80b0990f44a464354e99b6a38dc16b8ea6a9c73a1475385231d31132e27184cb1d3153862a78970a80701fc069524b98be26c24e1c7471385410e9258af29bf309546fc4d7399f209546b94b5985d22d62749c5bf1dfe017a6afce9309a23a9a690c29d1abd345668a8d209f7b085c08748a78fa6229a085c4c1021509f6147827c977b1f7c7de4aef977a2bba048c0a70121103632d840c9c0b0e8470247a983da410a150c619054103663ea80d884f31ea413c41298fbe04a217dc7b305f504561e4811480af003402b4d459a8a0a1a210c4cd08414ff61bc9036914f124c45353cda79a450a428c2d710a14b3628c92cca3ff1f949fe4ef78fca500a085c10b1ded293e52791fe94a7286c5b9837714a552a63228647105d2ab62a48aac9daf025c06d4c5598aa126c76b547f91ce15d260bcc1725a151ae62f8abaa8cb4e94380948486cb0df4959836514514fe656b855313e52ef61b8836506fe2ef29f7c61319c14f0e4fc8a0327d6252a819c61520660a529e0cc5f15b50d361a682b8a777317c5ed53b3865a50321b5d2b316ca0dac56442a185424ad233dc67b0c354ea619493ae8ab7156c2615391846e4a32513c7b3144d4dfe1048992a577082495d4effa7224dfa77eceff1df94e9e01c884ca73738fc72982d51c514e469c88dbb05b2398a9c8c2db05ba36a29bfce3f1ca60b7c6d35373820a0b0a51eca3d00bd4c8e41a847f0cb60f9a8f2c2551b3d3e967a387a11f493baea708e8a9dcb3a4c6da84d51d4d3b761d28eeb0669347668e8ee51db9478600891e10b1247924e0ce8107de3aaa459c5dd116526564e08994a57b3b9c241525d892a125c4cd512987460b0a865c01b1dce44a2858c5a9216140be92e902e950b1ecc54290ca991b31e46468405192d4a1e2e3919aa05f3a24a808e689e3b3a049e08d369993332481749e99e3a36021dbc3b70fe1279e4f489e6a46b24748d14e799cf248b6916840727f148b669283fb1cc948364af896105c225c248ec063123946369dd80cd01a20f8a8c3c239126d460e9cd8ea2923b2474796857f250d4516aa082c4a1ef1cc49e15091809e034a6b5c7770f0625126b2cd6b09a235927d5cdeb0f5642427c0c2050ae1274e4e985688e171f6c3854d699cd639d42668e6e9ac74e5c26793a69a9b1e0ca8386d293c70d744f14d0796e62ed41b38a3494a7492c5b9491d80c63cb448e93a905490286887801f014246123e3c1ed03ca0722208d00f0f8e341a1ffcd6907fe294c20284111a99294e1ff8efd080e358a51eca5314793c067c09183230e3c027d2d275048a382402684849f03461c7d591829efb125c24a896c9ee7192c46b49c189221ae44e04ee78196549270fcb0126fe0ae26f4c04d0905354e65f840c982f1ed4a714bb1a7220cd25b4c50d16ea2da41b18b908ba32ec45d986e3182d10361ef85d0830b061416143ff881a0ffc2058d52837306e40d681fc9bbf3f1c3cd4dc5a0fe1b5c3539132869f07f41a7954e827704ec0c6801b0a12013c0fe4d21971a151c5c34d158a8a153c5cb4a6f94de4d0a689d4531f0a0cd2683c1370a0a34063d98a8499f7177c3354bad886653a2553c751162d2a3662f8a8e950b1eec3e18f7294f7082487e4a6f9f4a19aa522c4bd25ca2422513c7bb0f861f1c7b9410982120b1a4f7d465295127868809038837b06f40d88b0e8f7f29bc4ef836114e10c564f087bf13c209cc18a48b39bd222cc6ef84d11ba50c564f083150fd622dc86487348f7f09cc86d434d8c3a0d343df8a4493c30c5439ec5f31eed135e5538a7b00bd0c5626b831504e646ea361c6c30cf60c641858bac862b059c18a918d041a21046258f650a3d1bce9918bee8d8719ec5cf830f17b50c5618a863d0e790e4e45b891e862b)) (q (ReplayFast.packedGroup 6 0xc2466e885d12c50efe250895d094214643ed8685090e4e5435e83bf294a257c36f870b120e232c7c094d91292150c3fd94e0877f1284342848712c64a644ac432792ba25c44b3925118ee258a05fc4a1064e25bc3ed80bf12e21f9c42d868320de258c329895b04164bc44b240bf89420c9c3af80bf2662258c1df896e864f12843f5868320de256c27a89710faa128432989650c9a4bc44af820b064e258a27ac7eb0d06193c9638685090e4e54250956910b647fc53e830906b6142c9934327864e337205fc4a10caa256c1cf87b50c8625c434284f5120a252405f88b889eb12844b7865312ca190c27a490592de1b743e888d70e8e25847a18963077f0efc4ae48b9894225bc4b1865512b6194c4b2890510bb0c644ae40bf894219544ad839f0ca6259405f864312e213bc66e8c77294a2574184896f12be48344d287d1025a22e4424885d11ae5104779874504ea0abc8e5896a9173128432989650c861a1427ac4871172228427a485ba662337418484a10caa256c3298965017e2464a52838712ba25644af896104ee2e0c42d9440920b1a14243890510f22284a604d09802a003c038c05700e1335e132826f062933267a78cc881fb051c0918121041a332400a8087126e03f2664c289050e415456f4cb5a31a1e82658c2d723e132062ae81d0849b468c6f4824c98f7004400b807098932adc56d931712ed30c602280d289f313e40f68eae98533b147394bfb8bc230725c0ce751a6e10247554ae58aba1e7a556c7b329052a9e9da8e72945f1874143490b9612177458548d19e6e40a4530483f8f5a49ea3b6c7e501e22a9c6ea467b892a280a27dc4511da5127e8ae8f91057111d62e3847487f74cdc4fc43f9839648121f6cc5f15f50ede1fd83f91a4d0ebe3748c7c86d74acc1b28ae506d508ceaa78306820f13ec08342138ed61db475640ed9d4a1da475340c79a3236aa060c5970b223aaa056c5b9046501be93c88d10f2d015e076806f20f201bc02b80ed02463f7403780ed01820e941d0917522d6352a037c057015a01bc063420f8e4a4eaa076c0ed00de459c06080ed00de46448bb849f18f103b602b80ad018f4414060c057015a031c668805701da03048d340c383560eba060c0570182030c88090de81db128406380ed0bf61cc402b91a724aa030406189e081db01bc02b91a70182030c880805700de469c063826d1895031e9248057015a03b41f680c682d3098480040c780ae031c0908123229e469a063c21326fa015c76a8057107e031c28e80570426053496a8057042606cc66484412285031e109937d04264b5c02b80c71da903c63da87bd0f31031e0b4814d0612015c10984a1234e47e4063820f076e421c2ae84410a3e03c460293cd04b213f433d40f186120cd41c793cd0dea03c233dcff7186105a602b8ed506b60cb410993a90612142c24380570942469c8fc8169018e083c2a1851f08824f3427b82fd1f9619ec9dd92730bba3ce241fcc4b234d0fb6056805682d347e476a91dd041d058e1d094711db902ae72b8e5507da396a02bd24902c6015c1098169015620fa36ac73929021b52459d52d0ef2158a41fc16300ae40b20b1c83f1fb6058a062cc0107cd02660628099022e2e020b1c83f2002015c109883f24aa46ec0b144c98992353a41fd19104da01bc02b8d2e8e1f2ab44f643b78f1a0eda364cf1f0e1d127ea7a8ca0875b040c7b8435398920c5c1868b9e85ef46448a141099b6e479468140f1a866413461840e38c0e342202bd24900ad03169ba9398814b50f47c740578426031402b80a501e23b7c7e2911b25b6030406180e7189600cc65a905d209e48ac7ff90c504e5029602b80c50426038c08482f70d923c6c79280a485ef031402b82f70be23ffa17bc109018a038c1098273045621140524109818a015c073c3332001015e02b90010189015e02b85a31ffe0312052d3571b8d020eab9904280af015c139822b108a031401a82130a3e4b5c09b890b01063f1488d8edb196a22cc7ff40838426031402b803504e608ac42292d701c6213202bc0c51ffe15fc8c8821300ae389c66940578a3e03147ff85830b0215fc13092292312464401a832d0652084c071810900ae020c5fd8d4528d20bdc1d64057818a038c243851f029a055c184850b0426029422480e706a630a466b84f700ae20fc63d4353a0862bcc4fe80e986e62b32073c449090e147c184850b2702294c9dd94e9086a127c22480a5090e142c250935b2286039c27b83e5002e03a41a983ad94424bda074c30906b63b8493983ad1e4103567e58a52818b084c06a8a2f01d2031c28e80c501da121c92a91f90a16413c63b83090656067c86d90690442088c70780110b065172517c21301aa4954199816124560ccc92a821302c203a406280c3018209cc51780390afe32d482e824c81ab320406a9255209d320625080d50bf64644111857f0612084c07480c724da4f32517c21324aa4bb206ac21301d203541509105018a4ad42c3861d094216041f49191042603a4063926d2285035610980e9018a030c060925523f2441428f80d502c248ac01c911704e632d4459c57f1f1e21ca1a8d2af242e2b5a17dc5510a9e281a06ac2130a3e03a406380c5018649548fc910501da1284184815706520cb4136919101aa16a46a684470452) (q (ReplayFast.packedGroup 6 0x9de19894da84eb31dc5da41798a86142ca6e88cf10f61f5c4648f53118622ec43387d50412069c24b851d138631dc2ac8bd702f2438413a829104ee106c17989d3167a2f2c05982ac87070abc82e41a78a860e0c285849729ba2314467882310f61f5c0d38c771469069e4d081db034d0e0e285805712a60e0c81b8c77136124ee2a1875f149a161657f850b00ae2c1419887ed29b624ec4d58495252a42342c24b0592764cd44d84aff86b60de41bfc37f28462dca526c5430a16015c57f835b2846293257fc6271276254c10284951f5527365a88c11107a273256ed56b287d123e324848f2a8929f67fc85a319a227e2362c68f0d891aee35886ba849b1b84898824c94e716ac7bb4a0792fa2b7458287a715fd14066808500940b07940f981648b5746444a540378b5600da501cf8705ba51fc4424a0184ca136a4ffc59f236127f60cc806093f71be436949f98bf6412c18a49f785ba01ca4fac5a5265e4b4439191ac8603525c18049f380ae4e721f4c5c3020645fc27b84bf0b061d4ca16846f07d127c602489db805601c24eac04900e126963758f0892d7015c09092449017111434243cb8b4609b42e191ee86df0f2c2bf948e813f01dc7ac880b11c2406c04f836f23a125a60468cb88bdf06ec2f78bfe92cf00ac9318fbf01ca21a20e9c2b9164a43340e94671a16a12ea07fc07901fe19c47eb496596ca43845bb496198be2a1a4afc0f1238917c63f285eb0be227521a9c35314e51fd65b2937f16ee31945ba43dd8fea0f724add083129709b466b49278d964ac2492d3932729241e41385ad19a90ab615687a0920b13f47f848ed994e23b2478c79711721d343a5943a91db022c0e54107820e07f2178c67105e1132e6b484cb1abd23a67288d7d207a3902460cee71dc522e66e787968edf434c15082b88e77461433891d08d9f25d40328a568d67080404b909a8d4b08247a5467b80d2440217cc5830afe0be2327c7e70b3e1ddc319867319b63f8a246c59f05724e3c367448b9f4e454485d43fb879223a2119c72d04650c760ba905085f708ac42294ac833f39346d38d7d1c8238a44788e5281bb0fbc740406180c227f2050c22b1715018645c851700ae252c10480a114060374503950711923d4c030819f21f60c720cfc057129627c405c90d713b501860cf89f501ba281c02b894b041201844fc8c770c9e2812030c3a7033e27d402b894b041203745039507119e21ec46288f90faa028450180611182317c4ed8313140a455c310955106661fac50380610572539439f86ad05f61dba0cfc0dd033e0c7651083fa833f0284a528a0281bb0284501819f01ba52944fc40dd833e03744ed86a518be230c18e88bb091a28120cfc9f501ba276c02b894b13e60c3462f89f918ee490450240dd8142280c87d89f918be0c245f880dd140902860cf8a0500ae198c05089f92786037618c89f28143037487980a081bb02843af819f140a015c4a58209252e23244778927124a276c67d85df26964f6c32286470b2e3e5435989f28143067c50280571296082494b88cf10f6281c33d89f513e61ae47d189f9014226744ed85df27b5028602b894b04124a5c33d88c91ea6230c7ea89f10916192c7f980b9242216ec05080dc8cf7281c0cf8a0500ae252c104864f9ede27ca0cfc0571296082494b88cf10f6230c45d86630c9e27d40cf89f927860c2c4f9419f80ae252c10492971186219c45d88cf10f6193c4fa88c710b2018410a942306b619ec1c389f313ee42ac5008e050dd227fc5c1830d033d19ee02b894b04124a5c46188bb119e21ec32789f5118a23e446388b5140e23b437489ff2546129433d805728460d6c44d894b13e61cec3a28a0121f2106c21190a713f523b6503942306b61fb41d080571296082494b88c511f2018415c873f13e61cee9b489fc8cf70e54a11464f8fbe123463b8057129627e45109384891b417403090170ea21d3c4fe89f714024c542a2905328a627fa245cf4b13e1067e89f89da80c30184502851b0916280c32a89f10ca627ec250894b033e018450286430f861f6c8a385b5118e230c03289031faa226c4ed85bb220643ec11583fd13f2441c589448b833e018450286430f864d1447988cb1142015c4a5890711da32a44ff83d91e8a142c9eb419f833e27ec329867a80c322e4030419f891a122c482406180c2150c39d8a0305f6194432a864f0ca61ef43da947927ba18e483086731e7647a49618c7706120cac285819e8e77015c4a582090f6a190c3e1895f12b627f428b934b0ba61cec39a851d280a27fc83889fa92bf015c4a582090c860c24198833313f254444ed495b80c20bee17d89fc80c3015c4a582090f6a190c3e1895b1406484ca0383b50ba6178446189db1faa0ccca3d87350a1614744fe89ff20e227ec32f940513e2281c05c8cab053227cc471836900c220324adc95b0fc631dc4fc495b80ae252c32989fb017619544f882090c861f0c9788d5d13fe0f64960490793f6194c5018643041212a245cc67b092e22e2482ca03117312844a5485d8fbe4a7242dc53508b23f0c15c47fb85860b1400c8f628c9b145c1b4453fa5ba4ffa27ac7e511ee18dc75e43bf8a7e42fc1ca43279eaa036a05fc4a1116e02fc4b483bf12de259c28b851d14fa47cc1848326877f12844b384a1077e) (ReplayFast.packedGroup 6 0x5344073955f0e321c9467a8559148604cc6219131037a0a0413f834b068618c4355829f19e250ec2d094be837b149c15240e782fe015c01b83a31972033c28e80e7231a44c40d39077137d069e7468d2b030710240bcd1911cd1039e0bf80d300ae083401b872d2ae253441c48cf5180a04c409983a31542310c65c80cf0a3a039c370919126d5039e0738315089a1a12073c3a302f2187c9918ccf137e039a0bcc3a302f2060c83e858915ba373ca084183a13e039a0bcc7bd28ee2a0c1ac40e79d1a39dc066c3fd1a5500de06980cf0a3a05fc1d1820d006e039c0668c4b06661cbc0bc818308f2108c1fb8909037a072c0e680af068e3aba0c1d0011ff2436c22c417982fe0e8c106907d0afe088a066c0e7019a00dc06580d101a6033c28e817f074608340af8179034e060c3d8824908fa41f41b7858708b2115414381c7226509260698037041a033c073817f08ee06f40e5843b1e5106f621b8f28834f05fc1d1912b1e6a4e9483e847d087e10f40e54183819a00dc06780e702be05e40c18735292211f42128f3b0b5e3ca20c1c0cd006e033c073815f02f20e8c592869b0ea24fc20bcc7c30f6a1ef432b865b08f20a84a3b93f728f244cc8eb928308b1039e069873119a2312a066c037019e194c13b94fa806f0e8c069817f041a03340e581cd006e039c0678f890d09039e02b85f30e62259c6254037841a034c0bf80cd039a0e241c2835b0396024c067850b00ae26fc0bc8eeb02fe034c10680cd03961c9401b80e682f326fc787933713622f645e58bdd0412229a073c0cf26ba14749008f28819b039c06780d30aba03340e3820d232205fc1d1817911621164a5f85810c2e493462541798a3a4e9483e8f2901fb1cac38c923681cf033c2ac80cd038e46441d180e70c6a18ec9f282750caa332c62d40e78fd622c422c8535196633cc31840cd819e039c10680d302fe072428e80cd07c6113c07e815f26d503f602b80cf01ce0834069817f039202bc625905503e614740c182bb098203341f1844f01fa05e450340fd819e0834069817f0392113c28e80e7019a0f8c0578057074621a49c6855d03e641540c184c1057602cc07e8179a8ae3ca207ec51d0a1605e46088c0717ee119c5d740e7841a034c0bf81c9014e113c0f980cf0746015c0de8c31009e312c3988cd281a7033c0bf83a30242048c77190551dce039c2ac81c301fa039c0e1855d0a3a033c091817f07463b8c09090551dce034c0ab820d22663bb43d88dc527c201441bf9101049202243ac8dcf2242159c22c40fd828e083491980fd184e44ac2c08d9481cf1474067812302fe0e8c771812120aa015c77380d3028e08348148b0f2a1201349f08dc50dae162c07e40d38382071466c80890c3e513c21684570b02447a067c17f0746039c0d382ad066605fc1068681189653ac1c280cf22e645bc22284410886373c1fc40cf81ce1274106817f29d60e14217838906b61a041568333189601b47738473090e14741d180cf039615640858eaf068e2c947e5857c819f08340bf94eb00ae039c34082ad0666312c0368ee700b211cc06780cb03e602cc217849d01a6121c28e8093038e112c85f85851f7a042e25e810b0b164ad22c2c057070a0e241ad851d0a160e8c2608347164a3f2c78789cd0d4a1f5c31385851ca11f5e4e4931717b116162c286271a2a3ab416e8db88d4b262459e915916991a0621782ad0666039c24e84870a3a05fc1d1820d0e5a32e4ab88131180a534467a835b07121564220857d097e3f2c392943f237209ca217c0e701a6147465a42ad81ce0ab45c580e7093a121c28e817f074608342178ee30e5a55c40988c0529a233d41ad83890ab2110425f857d21923f2a2bec50b00ae3c3c0bc89cc885f039c0bf84710196033c880842f18961cc48a18445088244d2217c05702fe0e8c106802f10d10ab607380d302fe0e8c10680511f4a0cac621813501963f6c4f040e782fe0e8c106805709461fac073815502ae04840918ee320aa0ab4217831500a241946908f3506fd10be221912120f64462156c4a30be609cc25185f30fd605fc1d180511a42473479a900d27e1039e02b84a30fd605fc1d1820d01ce111c220855d055a1cb465c8c43154204cc18a837f049631048dc437fa87e418a156c05709461fac1568c4b06661cc4837930104410ab602b84a302be0ab46188fbf0be6455c9279476855b195497782778e3215f2073c05709461fac0bf83a3041a072c0e680a72ae2112c56f80e712ce30f461840e781ce312a069c17f0746083402b842f086a10c489a81cb02aa04840918ee320aa3b9c04480d30946013418a42758fd615f434184472715069e0908123118105e62a1850b00ae24ec0bc89c90fd609dc9fe89b082f3150c49d81a70a16537446188cf10ce21ec3eb817917b20cc43f6954d04ee0d6c5c48bc10ab230247d6951b055e41745d541798a86142ca6e88cf10f61f5c0bc835b06fd05e63f585430a165374467887b0fae23247a988c511f21f5410481a7092e083428e817904ea0e8c0bf827717aa0ab459e8681151e01942da80df179602cc24e8cb918860d4c5508d3e8d03195428e8bd527be17cc5cf918d22ae1e9c2268bcb2286034465c42ad8fd61f5410484970a861a94978806517962a3c24e86530ab217cc5eb90cf0d01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c63880ff0ba60724650416381fe174c0b180ff0ba64d6a0f3c6bd0dbe1c2a0e4cf25183d066642283a5074e0d1a0b1c26b02be058a0c9c057094503fe0e4819318f221141d181e703de0e941d38c9718ea31841458c7f052a46041428283193630e42c5801905260b2c63680ff05d231c4487819881ff0a4c1d183a507422b6456d836106c603fa0e4c1f50326469442283a3074a325c63a8c6d117e0ce45ac8c70833307240308199187d07d60fa88bf192d0d1e17482cf163d07d60fa81e70b62325a13bc06900da006a0c9c35f187e325c1ad884504560e9449d8057032609dc63688bf18e2334416782e9184a0c5448c80d7131d09de63c83a3074246548c58c89068e328407c859b1f0e2214473894b04ee45e49b6494b85ba22fc6384193927630fc63c930f1936064c4a591950ffa32224a5cc6d187e24ec0c9884503ea0e9445f8c71059e0ba450a8cd1207122fe13688be85e3166414882f1237d24ee7f28c3886bf325c8d28c6d00ae0d6c63c8845074a0e842d1890f1fc23344638894b184a0ba4201835f16b624ec4c7435f992e168c7f091a518da243c6388cd112960b441af8ca092b313a408f48bf83ea079c1d283a1121e334445f83349277081c48cc3a5074e0e8458f8b5b0a7e2d7a3c2c7790f0a19e2453c4f7236922068d5809b00ea0a6241ac63d12bd202e02b80328fbb015c4ae47d78fae0f2c1368ff919a24d3a3ebce9f19a234d41368ff9080e39ca05fc0bf12d91c16289870487b70a4c1ed4021804a00823e5c45f08ba12749194021804200a467e47c58fba372a1edc7690b2e0f6a3e0c59901d51ee69ce8d1c8333066463a479b9d561a4471c476f80de117214dc64b05351dae3ec951685c70b94171830911011cd602b925c8e5f36cc2d784051b5500c601889d48ddf015c62746a78b1e3f1c580879c8d4b03d4773468981ee1a4491041f994e632ea043c1f9010d152e2cc8f92863b152c18e434f8f820d3a340ca2f216d19ee1c394428c9f08ac42287e729a5186610580572575036624b80d88c2f09947bb4129841204a2121c3a50485045608b81148b971ddca8c44c7898e35921a7c6a7069d16862e1939e8b0b167caab457d8b4a5252295c7450a8e14aa29ac05712b1149ea3c93dc8a4b29cc3444505984e0a1a1acc3330e71063663b818d0a3e0d621dbc3b726c90d660c690fb0a0a149499886531ff24c349a6418d8a0a1494998818d21f6149a0c6c7ef0a4a14140c69331026e43ec32988b720de337410a84a11e8a14240ab90010442088c00893010b0633b40c08ddc831b14142928137294a43ec45b93950fde41bc48c82150742063424f85350a123e9c1ac928f0acf160c1114535a1f6141429293310a4f194c8d48ce6831b06342928cdd061243ec7fc93cc831b141429293310ca6339c00a8017074208543288259031a24641ca850521f61fbc86492788a4b4fd466e4505a1f6436a27ac63f128a1f3427a450389fa463227dc4f72319139628285030b960f92248c20d2a5511e61ad81d1161911de06f8ffb2a65046e24b916d2a69001e01290a50332001c08d44738b462802233c05712e5115e228880a80e30c6456940498092098c038445588621e82227c94b0d0906167d3914521f2061213ed4ff2715084e24b932a836b3e3c3e2928c81db17cc39585eb1bbe03f2028ce5d042603b2019c03302ae113c0198cf7036a06a488b900104fa3bc402886ef2201113e0aa803399ee400401980a70cf500ce67b80a7036a06a4019922b232209f488080091e2d00ce019844f248a0492227c0a70a1648ac80091910cf634ba217ce2b1cc60b4471f442da32234ba1fcce5b1caa101472f43f78e4a1b420e1c1c30f3d0dfe1fe8e56859b0b349cd436f9ff234ba0e9c7b30f761f0c0e9434799421344644427d868e0dbc1bf8c79224609f465084d11912070c8e1427d86de024c8e0918107ee31b463a8c6104fa114c64d43f7a24632821b7c09306fe470463c836f224646041a380570f721f043cd83a3074e32846368c9118c231d4271876b067209f44d68bc722222cea1a3c09323820d1a1bfc05706de448c21d8ca107a61f043e581f90f7213ec222844f1856321441a8c910ece12421b7c7cb0f72464c1b780331fb90dbe3e587b90a4a252a1afc20f23650d2e0aa8c8c868f46040f783a103824fb215dd4271e0215640e842ad80be2d8c1898b7c854b0e8c0f081ed02fe4e9a14fc58f047e55d2075c02701d50a06272827780523e0a13ac5a50c9e35aa07ec59d274a03f42fa41bd8f961ed43e18673246d039e57780e716fa2b5c1af8b6e81cf1d7c8e7836d06f22d92054ce2d1b560b5c73a4037815200dca0540a9806e039c0548739249e059a054c3331fb602a2043c0870edd02a601b80e7285204c486f833106660834054817f0379092605189b0837b33bc11190012192160ca6894d729fe0e24a0882ab20d1039e07383332375039e01b940b28dd034e38d8d66819f11f4150847e806f0e8c07380370c621d647bb40378a3a033c01b820d0e5a04cc0bf80d32ae253441d18cf50ab2290c07381bd049230141c4955f188632e43de8f9704ea4c8c21b936a84eb1cac39e8a7e84931c6439587250746187c1a58343264618c43e686ab0c32389433041bd8a3a033c06983a302fe00dc106872d2ae2) (ReplayFast.packedGroup 6 0x3fc1a6484d81fe2a120dcc0ff037104ee07f813a908b03fc70f483f81fe53ba41dc0ff1d8d1fe607f89088f9b03fc6a3468781fe1a1a37bc0ff0ded1ede07f955e8b0b03fc2c2410581fe04120dfc0ff037d1ebe07f91da8f3703fc57a478581fe2ffa3b7c0ff29751db607f8ce48e5f03fc9b7472d81fe3432391c0ff20f91c7e07f8d968e3703fc771471381fe32e2376c0ff24151bae07f86ec8daf03fc68546c181fe3662353c0ff0e451a6e07f906a8d2703fc65e468b81fe338a12cc0ff04b1002607f80088caf03fc600464f81fe2fe2318c0ff164918be07f8b168c0703fc587460181fe2afa0bbc0ff02ed172607f86308b6f03fc55045b381fe29822d8c0ff1485162e07f8a1e8afb03fc4a2457b81fe1a6a2bbc0ff113d15ce07f88728acb03fc434456381fe21322b0c0ff1ec9149e07f87cc89bf03fc3db44b381fe1c6a023c0ff008d122607f8f9a88b703fc2d9437f81fe15921a7c0ff0ac50d1e07f8560857303fc15c41fd81fe07f217dc49b266d041e07f8106857f125c24442a38096276a14fca4f0a9215442a98c0c84d34004110800f0edd090e0f99312848303fc066805704823c2477b8c7d06120ccc198850b02ae090c1348f7d2a3a2a3486d91910eda0b549e7424380ae055c121826999de000a121cf7d0a160c245468243094609a48c8938084d303fc686844126ed090e1a38e8c8483090419990c884831b3412092e70445090612180ff019a1f9436686cb03f6520417d82b92ad61e143a882410476088a120ca3104820914114806d224648a4820819d1c1e0182120c00d0482089a121c0ff0d9607ec36687e5019a015c3de85c9280a19741a786a7094633142ae800d002a48bc7ad885a83f703fc0fd40cd8546015c9f0826906561bac15f94810a3a1b8478486cd20ba1a7c121823f053e0bec32b84a3137e39dc60d80cd1d19090e9f0826906561bac15f8f090d9a417434f94810a3a1b841218748854703fc134832b0dd60afc78487e50d1655a42be868284d309a4a1182a301ce52749f082bf08b60dfa151c2a308b71bbc9f042a3854609a4a11803714424f8419582bf0e7214741bfce5f1a461b841bf42bf8c2e4f82151d05d057a4fc2134cc770a0a03fc63b82a30aee04d49f0905d06561bac3f2879119ca15cc33982cd0e0e0afc15e93df027a09a41c6862f01222782151d3e120ba0a8c15e861708b6308484a93f088b70a8c01b86eb072e0cac9f08617134a04d46ce901700ae417415e834e854731dc151434f8b921e4c36694050c9e19747e184a308b50a8e07f813527c241741958057071e0e343f2855d041a0d3c0f6804d05461ef43a5877b1b9e1d3426f8a1f287631ec9d742a381fe1f9437588570cf20a8c3cb85270cae2c3c259434f81fe1f94aa7834f259115de09a93e120ba0d0c79f8f7b0aee488c1c7820d069e405a2bbd05d0fda08546668c428ae70cac4d28c210a0b0e5c01b838e89bf03fc8d094ee89bb3b2c787442f88461e8216ac2d31c7a0b7c6de8d05081236fa169c2d305aa36ea1edc0ff0242048c0d688c0874f12a42ee8495107d0e963f7852486df03fc1068cb685cf02cca004281826a004a12bc0f7059e0a0212acacd0aa215140308f4d15a109465048b20846b03fc7c882ab1a85065e3978db68007000c1278fda8323272c24d8c0e825f00bc9ce934c8213108c24240d78862121204fc2e71f4d026e39692f480eb0834a1b4007831a0cd2001c24f04ae000c8008d8a8007095c127800321b63aa2001c25525c60dbc12b8dff007e32541278ff92022094401185990526402c43f8889110a220c418881f101e239c470809f000e04247f090790b060e943b483db1ece15cc16a85770af618043018e390d821b5c3ec82e7046a000c06b86928007203c00080031102026c0c881971092211c03a81df0f5e1b7409742558126095c1b7824f1ff2404412890db1d52402c43f80f304aa38647dc83a684ab093c110800f044616048dd81092192095c657828904aa1e6c79c833723c50e9e8058889101e008c03291aa84af0dbc1278ff908124042128c36f04a2343c12b810909d2137c26983a526c60e9c217425786de0944687824f20f20e9426e815726c5094612b82511bfd10be6fc8e94874f1a74622436f849e0dbc8648d3686df093c6998ff91a4a0dbc08484e9074e004401a8d730a0a34d4805842f110615ec34686910d1e238468f8d2d05920cdc41d8d17186a4b8c1498f668a0b093c86d442f9a660dbc08483a7006a35cc1278d111ff234942748595078616e410c900b10fe221444180f30b6e20bc47388e11a2e1814694902704460cdc6588d1f195e4b8c16f83da874f093c110436f9a2234cc1298d0f02ae093c1b743a59a6e549470142559bde347c12a8e3885f3098417c8226874703fc2ce871f0e2617ac580947923b5033e898861f019d0e8624a897e873303fc282435f80d205821a5c399073e2cf21a3c5d31ff24d72166ccf128ed0b2e1cf8f72852b01a40368c7285070b3421741f59d1a391c7488c1f1b5d07be69a8ea91d5a3a5c69e8db883931c0c6dd419980f218144724163878e01e43fc40ffa32203fc63c8163081230920b1c163187e03fc2e9834a82c703fc63c840500b2058c6388845074a0e840e4918b18da0b3c174819916b6015c98b898e8393)) (q (ReplayFast.packedGroup 6 0x445c10f846308be11742bf809108da137c6f084b31de108e63f38a7325c24862064c55d0076021c1b78c9d04fe0a9c154823903e6032413189e084ff021c01d855d04fe0dbc3cf9027060e0c441068a7911d90c1e0e08d8c84ff08342ae817f1e6a0e2413f8307039a3cbc880436fa40615741a3c03b010e4624188c20d039633d40f6837910810c1e3a88c2285eb1f9447842af8b525212061c497074100ee061803b0fce021c13682af25c21a0a157c057093a487a061c03b2322021c31e844e80774644043803b04da09ac9ae403b807615748c8808704da09ac02b80c308ba128c144c4692285030e01d8ae5010e464402b80351ffe498c2bf957104da09ac061403ba322021c136826b26ba15748c8803b010e09848c48c8107122e3c0078f890cb21dfc3c58637001a16a41368309279a213442240c38bde450a037c4bf05ea12f201dc03b24062b940db81210246030c02b8ee70aba070c22e845f011201bc3f384a284d3048c1b74087a376021a125c9ef062203347938a5d06162962123c1b70185021e7bb824712760e247f780870f661ed43f2878b0f1a40041108223001e00442c0858305120b247dc91bd28be307c93b8bb1041a1d2499d81ca810f1574110801112760e2411185830592003c2c082890afe003486d91912002021c67a8aed060e12240318268810f436c48282471276436c12587810e9e1d34677808720023f6c8c88221001e117482d93ca810f1eec8ae80870555092e86d855d0f2d091e49d8389048e0d1c157824b14b603347bb8f3923223f6c52c82b11c5a13362048d1e8497088c2bf8221001a3ddc00180cd04950abe49d83891f5213347f78af312760d6c859887110ce0aba1a3c347099a46441108223270200442c1855a899b157426643479fde24ec1ad805714be3f6c86d8f770006123c3a4850b28c21372157c38915ce0d6c1578fa91f5a3d34583424780ae3fbc4ba8247092e017c18890d91591091e49d8fef1592015c4ba8389068e033412343478fca24ec1ad8fef1592015c4ba855d216621e4465820b0f2e1d3c4928ad115a6126ca0385451599091e3f2835b216621dc47787e314ae18843bf824715a6126c8af93410cd62ad456585d30006539c02a86c0848f1f9431986391f924f941238347000524ee86d8ae486232b2452b89ef062203345624931893633ea493cd63255a4e5a0e1c1c103850f8e27283e2923346243f586cd124d24260d785ee920f11c42db48e7a2c648d2468c2750eee0d3a308ccf10b3e4f9c308858e810301fc04087128ea716943c186370cae163a308c611069d152e8f38f5f0a951b8e04488d08d2b192c05c86230c4a32ac4718fe7003e230c7ea88671fe60a6c4069185007e456c404807b04f117ce0bf8385039914de0d083e10aee05fc7fb448fa15250a20d8c02b036215920dcc00d002a04cc0dc881a8917048c0a1836e86f301b4034836e84bf11c4025836e834300241f1411591ce015c4c4811506120cc459e8b23040e06841d583711579068602b898911ce04541998a6b06622cf41848879102a4b145a381a11b122d320d0c875106e01942f0825e822b015c4c4811514d60684285849706f22cf434a8c5e86f331dc47341a1822a29ac47380cd292645846688002822b0de455e8907165604540d08b3d2816123a0d0c11500ae26242f98b4d0932239c1bc87e5157a241c5959423042a0e2c1c3835b141e2c8c599809721421524158854316961d3c245842b0342364c6c8851109462d24486906728a61ba42378536834302c40159230822b17cc5a687df06f22af44838b2b11ce142c28e8b490dc6068459e9423042a0e2c50781151645068602b898927ae233c43d88e71f6a444c0d045f386f22af44838b2b11ce015c4c485f321f62cf4247850b12123142247c0571312125c4738d5516921444591830b25310de65a88abd11ce015c4c48379169a43fc50780371666123c63b8b3c891f015c4c4820916a20db424b90ff141e189c5ca8b4b21ea239c2478fb5210a142c3a9943b20290de602b8989092e2af447385f321f62cf41bc93370a1614448f986e9169124261858b22920f03344734695862e2c8a0d0ca0f006e2cca08ac05713124f5c4648f53118a208c4618867118e22d424d8209126243fc04b837d16a254d489e903103b6077405b80b5070e06842798b330d2a0452473cb4f11ce063459e80571312146c48348e7969e146c02b898904122d3448488e714d60e9c18d8b2291cf2d3c1969153157a0d6c2ee805713121f6c8a388c911de230c4338209092e55549a593db074e2d443d58387268e2c8c5998a0f05a2239a484c05713122cf4483cc5106322c8a247cb51168e0de4313848e920b157464e44cf9ea21a2a266cee5099e36c42668dba91cf05cc19f48e580c2080c1008978899f3b9426784e71d3123866dd87031b6d13d64cb8b8916e64e8c5bf40ff81fe13d20acc0ff02b1074e07f81d281a703fc06940fd81fe03f213ac0ff04e903b607f80ec906703fc41943e981fe0fa22f7c0ff0bdd234607f8968918303fc61348bf81fe241a459c0ff1209227e07f89f4846703fc119450181fe1402246c0ff0919221607f8966910703fc468449f81fe127a062c0ff0189030e07f80c2910303fc9d3487381fe2912434c0ff1165216e07f9372869b) (ReplayFast.packedGroup 6 0x4742d6802f044e306c0eb411d82aa36bc0fa8e91023a459a0face6902aa36bc66881f51d190ad62d18cd126d60a842d185c30e3e3e9c0bc91171b5d0a86992936b191609d62e19268846339a42048d2a83eb391c35685d309d2307c08e873918ee015c0a58c4f29be0d4a0ebc0411bed05e67348e8719a234ac748859b02f24dac0cac5a30b8617d20bcc6f90e62075c7234119a3224d7205ec4ef0dc1010671882cf061203dc127822b05d201041398d2b1de216ac2bc885f063e1be48c89370808309bc7468e3100823a444ac81788083174c184822b04e6010471882e9059e45cc73483ef1cee0c045ae40418b5a07d41318df704d6391c137824f22e639a42698e870d3a51cc4fd8e591cd200a474685951c62320c17480f7059e16e418f885f10c6218441880f3103a23740568231056a04642f28041017a192c0b98339032a200c423829883eb09ac723826f1d1a098c6fb8e31249e04447488eeb023d0476137826b0222047418381f4823b493c37c826304de3a341358e471d22164c16e86031d0e03e426a86c511f620748c88e690052047209cd18d256a45c2067c2a1019e10cc3d0879100761e3c31f86370bde09d436586990d3a401c9ac91ed0a0204e213ac63f0c6e32fc2c781fb11a253f436940cf8f061ddc31f8637019e163caa5852708723ca2067c2a1019e1e4401d878f0d961a6434e900704ea21bca0f8139a6b207c409c83651cb509d6365843904ea3ca2150c791221908965d68482827b15ec0fd40ff8b3a17d2037c63f0c6e1df43c4806f2076111c21e85570f1e03fc38394f7027a147ca4982252ae904f60528481251903fe31f86370efa1e543c4806f088e113422985570c7a015c166878f0ebe04f40528f8f0cae0f4407f925d24063bfa09ec75f0f1e1e5416680570c7a155c21e8453089a111c037863f0c6e1df43c4903b0542467c09e82db0cb64c8c0f9874901fe497488b8efe85b726fc43980fe854354049c887f7119a26fc15085b101ff39646c38e911cd23a1c16d94ae80df1e54223844d08a6155c31e863f059a1e243be878f0ebe03fc1f9857d0a3a01bc3ca863d00ae1e3c92e922b1dfd0fd624a8efa80df39646c38e911cd20b6ca57806f1d0d0fce3ca86370c7e1e3ca7b8447059a0fcc72c8e91235e3a321f9c7950c6e18fc3c794f7281a015c64782cc81ff111c226863d0f121df407f902e859b1e243be82cd07e616743df43f3888e0fcc2268e4b1d9e1bc42058ec287e7111c3c4877d0f1e11341fa8d410cae466c8ce84ef02aa44bc6e142cd8fa2111c1f9870704de0fcc339860f0f1e1e5416691fd0f121df42938557087a114c2d080570a3a312c72380c3137e11fc8b894168b4347f43e180cd0a3a482446a86aa87e711343c4877d0a4e167430085c90d161ba472586130b420fca3e8c78f11ee3c2236dc6d1255e36ea112c02f04491abe36d87410d5e1f44469890091db22ec2ac8f12885f10bc25148ab8b0e16042fa4251908a4cdc988825124224c12422c99316f24844590483b956a25d49088ad2906733d481c47c98b921efe29385f487c711c41f1478d8f361e0c2bd87528bf33fe418a45f58bf216ac2fa47598eb217222bcc83101e615e4877478ba24a396a23bc20908ed0dee1bd95128eff50d48df47578b861c7a3a4c3d1247d1c7e4ff85ab1afd17ce10885f28def3fe44fc46c1892a4a5a0dad28d047e06d233bc4e91ce1196675687031d51193e93489088c7316bc18a46338b561a12315c209074d07860f094c28c0713049468fa6899f18fc31b84ce8bdf44ac0078b8e8bdb085409a8c5c8bd300e49f8803b0249179e46188c910ce3d4c1a081db01bd156e02b8f7c8a13115425140e180ae04dc7e6900f02ca012c7df80e089bf0fc46d644dda5f654ca246d33715f1113e19392a8827f48a46638445027e46243f5868329fe44640af9142879f1a7c9f841e384c249d209fd1890fd61274227813f0e624fec341413f886a111409f8445093a3cb40f189190fd60f3c9f8448999ce3dac341444f893a3cb42228315247a480428e91f329220c520f1c727247a0c5209fc49d1e5a1fac9e485e70bda19dc91e942d03c604fc18a883b08b61d5c9e843cf8af61a74329928883d7011424241e383d6078c0f983cf04b11096455862a81b3439406c43f79f961b0a121c50908e2090a1f0c2170c050f3e24e941887431c941d088271afd0e861fb83a10bd21c942cf87e70c9e123434e948b26b10e862cf81d2871325d455a82090a3654f4954420f92b6083a1b7c7bf06de27941b38a8686df0dcc4f140e981d22bca1a3c307019a1a7c3e443078d3e313213fc4fd0ded0956212954a84733d549eb40c988de0f8201dc0c9219200ea064c03b01921e3c3c891232312074210fd041207e37441bc41c3828a24da0dbc7870ef60ae209cce9b1cb62ba412a40c9807648a42ae820d0076448c8c891270622072c95f8787066605f486683cf117d024610688c11991021e419845c80771574048803b010e3fbc3af818f019204e43cf82f523220e2492193810d8639047298da7073638a209cc091068d03260488347012200ec043879f15da0e241888fff0b0643ac1648139260640e2048c0570472480c3cf80912322445c2d184a30e3e3ca2048d2030f3e06dc0d583890386032401d80872322))) (q (q (ReplayFast.packedGroup 6 0x547a1edc73507b505a69dc816887b71ef428580570cc24cdc1ed8b731ab61fd2272d18d02d1122e3af80d9006e039a215c75f01b200dc915805706b24054356945107de039c215446996f20d8c5b5445783f2455a215d47b0faa115c3a38b65132210ac876877516d618848ab4457a8f61f543b88911119610ac5b9899326fe3ecc2b78b79090e07e4a09442b922621ec1058f4087df0484091820d0a8634540c0842b01a509a61058209136d096600f85ea81b30364915826904b209ca156c46908b90966370813704b109a606c922b05ed0966090812300aa3cb4773826881b3055402b922b007601a42458143126e04840918ee701b23f640ddd19126990366059814300b204440dd84e5094a0964725949f0a2e036428d89cb17ea453212cc9a70d86135428b80d9262e451c46388af0de64abc2a784ea8377016436881f12402392c64789a70d86135498b80d90412547c5d386bf0a9e3c6479183ef289105a692f893682370a4c4fe40ef81ee0ba42bc40d98fc63582028ccc7006a128430084570ca201447ba80b11cfe112c2fe939526620e5c1ab8f011cbe4bdc040878a80a31804663918926624e54914803b0942194421a84570066198c224938101b249f40b4811b1ba2014415580ef2266039c7308e5514ce1c24314411b81b249f425084570ca2331c01a849d045215fc93181bb04b2450a06cc6510892180466391890d061f3c99888b7006a0884914803b094210d409f84570066198c06c8eff071e046c7208e451ca2369c7268e5300521814ab7411b814e00d42508033012655c40d48f2b19be142c98180b30236269a06cccc723124e5401a84a10ca210d422490d1014e180434187cf266222dc110803b027e121c22b80330126198c32d95711e56087c02c837926060d6c05982ad01b2269a32dce411c8a39446d38e4d00521814ab790211ca519466638cc08c1f397c2008e548c0739c46d58e751bea047c7164457998e115a300ccc708ae331c66092290f7a180432a92cf0c0644cc01d8811198e1284019813f01ce36a472f8e63183e38fc93e92f68c07331c01a84a11cfe12843298655245e500c32883e508fe1c4c9a64601a312180466385fd272a029c0dd8655259e194c01a84a100660634ab887851862039480082291f2e4ea487446018bfa06341cb45fd998e1a148e29229089232722e3c37306e201822d0c5a327ea1bda1b3c05710750c1e1b38306800b0b44002413d8f0604f21afc13306bd12fe3dd85a08193171c06440e5894203920d1c0970402068a076c59d01d90aee1ad82ba8217042c25f45eb85221cea2f4c18b0eb516c62748a028b431ecc45945858fca22e22bec8691fd914c62bf8d528a4f015c442450780ae084a280c6ed0e0e03f438c876c89cf466c370831489c726041878976824f049c53242f3934242bc0ed952f1189049e2938507155e139c4f685010a861c3c85f90c108362a742718097214e049c17945018a0e2abc27389ed00ae25bc28090a08a4f139c4f68205154a15445458507155e015c4b78fe7118a208c83a4507a942139c4f68aa5031a2a5c02f837320ad14061be805e89cf140455784e70a022abc29392388a03141c532805712de2a942a792fd00bd139e54b803b15662a942a784e70a01149e0c6803b15662a941848a9700be5284928450780762aca280caa50a9e528481b44e789ce533c55944e789ce00ec8c789ec89cf12844b784970145138e02b896e89a70e3c01d838c8353029c40d820d035225ac06944c99aa213246ab44b38966134a26ac4d5250a2cbc02f44d596522c841878b4289a72e8c5bc830f17d512ce5d98ca289071fd45b94481894626fc020447f99fe4d72213c1ed09662812205c115132e48445c443f38fca23dc15c43cba96e40541d0c5eb0b090236458808d03f90e269c085311f95039632a8653254d011e00a800d01ca015c931804686cb391403e8e0c86a71abc4174351878e013a19cc8cb22950c1e0b9908e86030d4492342dba4ea382424142cd80ae030a15ac44300810a860288b8c84a71d9c2738b8c815b0e84819400581e620c417482531866001405642318a3628f20f5c04b03d507d6017803902cd069e1c4805e8333128c2138484830704dc070850682f3059ca62802b1035047683c916702cd01068c88041023a3344817411d9a5601049b38e88809f007c2c881988093167c39388270be90106020811d02f2464402481a709ee4824299917d009e1c6a024d1911cd201249a94041a32201020bcd19102f201066d781f5009208c474685ab04ca09b46fb8e47056a01020bcc1790305083e08182cc82f301240fa85ab20f639a474585a3121e11cc1078e471bee3a44271817905420ad471882e916b90b3634e85e883eb464408e804904623a349b585a32a160f2c18a938882f301241188e8d121e391c01c85a305a20b6a08ec11d1d223a1c02481791b5e00e48c88e6909a208c4746890f0b4607d44058d87201621fc07982cd05b738c411385fd0b560ad2166c90f1c8e0adc2fe8df683eb3a3c0bc92031b5d05e608e8183232205e20ebc7250b56209c4ff41a780924d7a0c1c049034d04760248d2b023a060c746411d809246443ab936a8093057c8c88e4702aa36bc7348cd11d1a00bc08e8e3103ae3a444ac80491bed075e72381551b5e) (ReplayFast.packedGroup 6 0x27ac02b803b1562153c7be80a281b32a8c02b896d04020b8c09380d91512154441588c5104650bc53b40d985c6049c5518a770d7a045c0708aa90a1e015c4b6820110ba1544415929101b2231c4628a95061e22bc47c8a8109d6425425284a715622aac1eb93d485c729dc1718aa301c22aa4286805712da0ef455887d507021a8c35f842b155650c425283d7a1f21eac20d842308ca2a6a1dec2e315460384554850d0aa21dcc23442e395460384554850d0aa22a2453b811707ae31dc54a40e180ae25b41008aa30aa20b8c5588a7708ae0384093885d10561af494888c7118a2a5448188230fd208549698a89070e42541de8a810612495a070c45714ee14743748483042a0382241caa30aa211a654a8373206d0b8e1718a7688af145c55142e3954604dc171812728a6129428b842b9fa622b495c42e395461afc08b83810aa2015c4b682011e2a20ac18788c71502215437a82e284cf021c13342f38aa60bca212c03b13d50fbe01d8ab087b7080c2a491de87af3c0c7e883d681cb0b0c072885a876f021ca14425780ae3dd206ec0dd1ce9030666880c11d563a8420291911ce9030693e915324fa1bbc2858cd11d5a016402b81550296056c63b90c31b761f3c3d987e9123e327c7558e531c0603042408b8b06b2095ca2f80710cca17745608b1d13022b8c05c93d705da238c465876311ad095e93e8e53010250540c781c7070a3a9c8c892431cea095c71e43598732160492642f9a406059a0ecc5c301fd07562e080fe839f192c306416b92a615244e341018202021c092412d85f200348f0407180ae030c0968061076e01c45888b090a1a05ac57c9225091905ae0388b11161204b4030850d02d60e141c58ad315d60da458d416b80e22c44584812d00c2143402b897f28462c6436e92a9118e230c45a88bb02d6156458a81cf0aba2c6a0e7c4a70a1a153c0ec416ba8462c640438b0900e22c442f9824b15d606040ea8b14825b04b458d805712fe0804584807116221544286856b118e2314481882302d6085456992d315d642541c390310ee617441848425163105ae0388b110a1a063c1ac848c825b015c4bf820100e22c4485788c71192233c45a8f5310f62d8457c81cf163205ac0ee812d01be2b8402c851f1f5d073e85788cf10f62d8457c88c91ea6231441188c7115e22d40388b11161214342aa805712fe0804066942315c20d6c56990f1022e1afc7fa84ed03b60fc406f416b80e22c4458486a3162a143436e86b709e630542528aeb21f2108c92c8b0280e32c240e780610aa205ac57c83db07de01c458c416b82d631dc58c416b82d62b4c2a8805712fe082478588c510464b4c5758387212a4ecc570924114c5109635e870a839f00ec0b5cb1b02d6153c584416b96122c6c215806100ae25fc27780c30a2e2b4c3ea82090ae2231447c8823118e22bc1c093d5022e1afc95c816b10a6073c3a08743289212d42cc842481c3419c19880e08857015c4bf820908560c241ed8af906620c9458c8ae124de2c22215c20d010e015c4bf8209026e059481c8b090a16016444e80c311923d4c06f80b315be2bac1b48ad287df0334570830b15a50f6e02b8ad301863edc2e38375076f00ec58d435995f2171c569424d8b521eba125c0872a5107fe2dd81ff0531091e12584ba842735bc6c784e91b0107e675586771b6d070e18493f52799070601b803b071d06b602f8bbb00be2f245f741aba63211a20a2c4c70991048e00181218b7e049a06cc51322723c7c38240d39e8e000a04dd0830005021e04391ba812306342404087a322021c0908123028a02440d6815302ae48ac1068f3317fa1a1a048c091010e0cb4199820d00ae00ec04d920300661b44814888301ce383c1808e628137021c0a281210246083482a81c3230e026a048c087048e06ac0a98157245608340488089220200241db4091838a07049018d8c810f0484091820d0122021c82a9455078207140e083850f6a0aa48139191171e1172043c0d924560484091820d171e445c8c8857f03f207140d580d3010e3f343918f32810f015c019808683f3454c04840d98122515406c812101220e1488b85832969036610681ab02aa48ac88b857f01b105a695e848081b315cc139409181b200ec0488037019a0e3c83f91230505024606c8037012205a40fc851d007604840918057171a2df44cf8b6f164e2e443f1820b092e4bc46328b85172e3b9c0c0871a83f305a404880d9006e48ac106805706b24054a3d925300760fbc82e8b8d16fa267ca288b27041602e422b8b9b21da126c7f3864b11c6231c90d8059116a3f341fe8b69225105a604880d9006e48ac02b816906b2405401d83ef16fa267ca2880e721da2e6c0fc8c4082d3051c28e84e481230484091842b028e05a41099187185e4ef40484213891610ac28587d5049e063c02b82130e6a4cdc5b9899326fe24d45908b790a9e20f434a9552842705a424580d9085614740aa875f006e48ac0908123041a015c3f5858b20ba084c2bf8587287e3cea109c3db090e084c126827287b70f6c2c08f5b09ce0e3c67443db8fd6142c1ed8f3b0c7215cc99b818109050f6e3f58631224215ec18a875d030215ca0b4c48b01b210ac28e81470a161d7c01b922b0242015ca3b945124a650fc8da905d02d20f6c3298213266e)) (q (ReplayFast.packedGroup 6 0x1784093448b9e6640542bb41e981f607a2241d41b192511f637d86ff0e063db223bc10d04ed11a675582dd1b6d1196933845785ba0b446d2445188a2517a1f6c3a707d911463818fb8823f36d46fe8ea7023e38da188c0870621113625988e3134d0c9e3f2832685a737241698e3d05be36f2153d515054d077e0ef8849053511163a7942086ff50141bf441d8c9602e424d847683af11240204085810a5052056c1d701590ee62308480815b464405687250b3e513462289f8876317142d185f486db4e4c1a740a5814a147a198ccd10b4106dea0281b6864f47f439b94b707e62bb2186c175017223aa0e6c30d015f02bc1988c10815f015c4e48bd9064e03640578a4904022e241b98317075621e440a92c517e60db41d88c090e9e543c0e68497181e300c43e87e50dd2045432f82b88763015c4e480af149208045ec832717120dcc06c8317075621e4465849707b50cc602b89c9015e29241008bd9064e2e241b980d9062e0eac198887886db015c4e4832700ca0362193c071061a2f643f180af14920ddc02b89c9270a21e446583b118220db416d832718050c361d88c11015e0c34524436d86da0ec60578a4900e2015c4e483b905e50db660880571392125c6078071015e29245c4837d21e652645ec4331919602bc52483b9215d0c9e2889146839b144462840af807630443ea8057139208241dc81cd181e2e2405780370a8603342ac8bc10ade2eac60488c310ce546a0e6c03b18221f5402b89c90a36451c46288f900763044057854300e215646048745204a2e22057c327015e07345ec803b18221f5404385f317821d1c038836d0772015c4e48209041a4afc0e58c0902da151c5ca852f0c42106c7fc845c864f4004057c1cd17b200ec60887d5010e0cb40578310839b1f8c043820d00ae272401d83b9064e0cc46048bf303024afc05d81cd01260d6c8724331807630443f18087041a015c4e48327181243040c092bf1782073404995710f0a0d8c87380d102290c9e6088057139208248a588cf10f60ec4584430d87722e243f4821500ae27240388327012e11142268bc102e610746078331019a2eac15894f100e20364032830d0d663f6c0888c4b10b634e220ec0571392146c20e844e889b19ec1c3807d206111161be8b88864f01c45c4837d00ae272404b85571812319c41188c5104a3d4c0ba8543042a318c06d83270a1601646078331227e524a20ec065213203621dcc057092e2722193c7db28ce0ee2057c0a7015e024c02b89c9092e06a4795850b00b20c9c8a343b980762922146c087207107ae3d187ab0cdd01ae03585e4829305241bc407da16201f2092c6150c3e4ad4a0c407d824a01f209cd0bf21a20e3203ed19121b609ac86d826d26ba436c13590db04da07ac146805709460ee423084330886112c22381391a5233e4222887f111601f46f28d1682730a3402b84a308c210cc225844d111604e46c2807d1bca35e209cc44d1116015c14693a5094611842198443088e11448a18d2f23061024741807900fa107c20e8e190bfe148c09c84f71d29114602b828d274a128c23084330886111c7338e6f00f201f420f841d228634bc70885ff0a4604e427b8e6a889b015c14693a509460ee4221844b088e21fc2268451228611c4697926908ae3954510920303a1115e1cb8adf09a511462048eab22d23a8a226cd8b08123602146c443051a450a222cd371a6245a4692428d80ae18dc251863f0886112c223846f088a00ec94f884d24061db40ce806125ee27a4990828d26c11116222805709462e2c2f7444584c2436a1dcc3b9113d10fe2c4823f0a6110f64a4855312e110ee903914288571d7c36d436f86de47d2213c74d0e9650ec6e74425810e08341af952700da50da1f1c7e50be2213a16dc7e5066614748339453007630b46aa869d0d9a0e8465f904519ce11ac0b341fda95601320d0c20d0ac207f40d04125824a436a0fed41903fa10f421f8cf4824b04941069203031a18f416d844b088e091216dc18d24060494106863d05b616ac9ae42db88a21134122d50d0395049631e81250cfa16ac08c41258b56049433a8118824b14942d5818d072e288422192f6820711ac2b1812502060f8a026c245009a0b6a1ded20729250ee6067846f0f19024604881eb865a436a0c1c003024d02469f480910306127432983a4830708541dc818305f20ef404885a925a2190430981eb29121c04036842507ae1cbc8cd927f0ac1109688b8a0483070ef4048949300ae063410a8c7b1f7e0f043d987b503060fbc213822487df466c801872287af32fc5d68eb8877b06349d243bb80ae1202048c05701210c963d883ba85c7497402041e78176192423b40e58876111423e40e181ca18ba06cc0d913d60fbc0708aa305c62aac02b896d03ce2a541928ab10e8a0ef4093932d06ea29da1dec325156203644f580371512015c5518f7d0a2e0da453b432581b210920f3caa305c62aac2a2805712da0824a118127105614644638903077a2ac4a068309064a29dc0f38a80877b2a8c1718aab0a8a015c4b682092846049c41588c511f201c43a2902514ed0b8e06c89eb03020b8c2ac824a85c703644f5803b156203861ad82e301c22a52171c35b154603644f5854f00ae25b41048385151229dc3a386bf0a2e2e72070caa301b2) (ReplayFast.packedGroup 6 0x11249c09189006a40041318fe500a2029c40d81cd0a16147c0fb810d04be0c3c1c986271215011e65284b3134e20f426a401b820e011c80082632322015c01a80332452061c0e393810322029c00d82ff0d8506468c89189020e061c0e3922900ae00cc9c08fe500a206420c3c4872002098c7ff85832312014401a922900ae0e5c05892f3072a03044ca940f0f861ed43de8ec9030d041e7ff858323223f948c48057006a498c0198051245207bc1a883970162021403f8353089201040c884e11f96085408343939b72307c756419199d6073463b84690322199c32c4353872e4e041df8c77053e131c1a94351814e015c01a80331e550c3e5d78b8d061e304a0f7cfff0b0640048c88fe52312015c01a803300a248a401d80b1010a4bcc0f78041007611149228d4908920bd464e8de302ce142c9c084c304be0d4c60f83511ce90d4e47084af1b690d4601483d510fe222c60f8e1d1d0a538c8cc425f88d2102a0f7c03b088a49142618fcb03de0734675866708d108c610c83508383188c1a94183a17e1a045188b6c8283186499b8a3b024719ac1ce86c081cb13dc90485330e35029602b87b8810712741de406d874a12747cc924c800b3f6c2d5808309fe3f6c87d80e500da0014652406d81063f6c03685ab026a3f6412f83bc810703947ed8069094201b410b800521f608340438019010625ec02094eb0382329409a814102ca0f8424885590149020e7ed849d010503967ed85ab077a01447ed806900da085c106808729d60d6c24e9191090e001487d85ab0922157407284ff24021b4409b81650a1613dc6e0904281cb3f6c8c885ab1c85020ea5885ab0ca63ca40728437062101ae104843f18924aa418988c92a762aea022c0450a161bbc0028019077a22dc001818d090e247c0358d6d2acd01ae92685af0afe1bbc00c88b7123e06340228005194a01ac8ce93cc80d71bbc00c88b7123e0114002818d249a32942d783bd272a493c028806b2692109451083931d6901ae0aa8005031a32946e083bd090e142c1ad8082808b493c1fc400580323344002802f20424462002c231008a0554002806b00a2334400c8fb91b6e00bc810823523223aac71c91c71ce1011625c804521f601b4127800500d60d6c02886ef19a2006481083bd1d3a3aa47dc8dff1d5616fc24382351c720b4434882e9063e2e9443280a30a2e23f43b24045800a1bbc668800329423a72002c6ef19a2493c2278045024612e40368183008a493c03580510dde33441de8235000a021c0a1814f2322040e081934c846b32bc1144005803246446a484e11d6e180c1ea840510fe3a8471a80051bf5060e227924f00d601443778cd10972006411a8703030643ec45b891f021e021c46a838d052a4fb211ad24f00a20064a2f4045889e493c02884b900320554022810fa8be307c8de40dd9c7635ec1488e0a808b493c00c8cd1232205540ad814b089e01ac37784b911823e440c691c5046a07b4022802f244e006c087851f09ee4a9460f80dc889f493c66883f9803244621c9c49d1f3108c63778cd100320e4a035ccd1077a00bc8c8848719a201ac0438155224608c41fc406b80a201ac212822080d7121c035924f0463511466884b90032128488c895f0462113c4ab406ba49e464402886ef19a212e400c86631a92000c72a8e5f1be63adc9e78e630b720f54381806a889f016451e844f05261962072c0e51e5112e666884b92322390a25cccd1097113fea4580192826524424e948d23e512e60179097077910fe57d8981262e2b0221cd0cd117d0f7e017939c825b0984096424380be0e9c938423f8ab2068211ec20306c23d020fbcb8b090105062d587ff20dd0436946823f047a050437a93911f1e021c106828d02ca01b41bc8041042e090c0fb810d04ee020467643bd80321a121d2c0190c650bae05c88d92032212c17585ba86ab18646f5401994e60062181c0871065068604392be8033068424380190593464479442b5890e474a0d0cfa1056a0682160c7770cf1068600c94ed008104962d582728033436c2d5801900fa3cb4a6440198c7a049403e86530342481c2d582c90b9e12749c590dd1ed21b8427e950b009601b486586d100321aac2c682c116f6468a164c1a10a1e481a0d0c07d034216ac13985a9222e12748c881a100fa0b24a2281250b9e49a42d5863d1dd240e451042c9834216a409286e109fa542c2e785ab0ca618f403e8635093a3da486e910b1f1a48d4913938b0da21aaa0d0c07d034249d418a85a7223e10e424e8c4b28310686092807d0a0646345c584ff07be3d1c181849d16f60af47b4412580fa0ef403e83551fb2068424e812483431b84287412580fa0d547ec8a732a0204940d0843f1f0a3e3c8fb86a90b52163c309941903da23d416443558342143c2e786e11e5a468c91a80d10c2a1274a0c8b7b011e127453991d321ba403c03e863b1ed20f4425c835504ee400a17fd2a105fd068628982f929160e94025807d0b52445c28686eb140a07840d0839685f301f417c45138a26528c28745138a2601f4a49451380fa07d44f9450f80fa29cca64450d8f7a1ec429242e380ae0b8a279c79726aa1e7a276c495039913ae10686930f6d139e3e28da889cb1cb40df855e899328840bf80e6898f3a8c60f8ea6894f4b74335448d8bba)))) (q (q (q (ReplayFast.packedGroup 6 0xbc28f80810abe01d41bc808d046a13e424f408d9fb601b40a58025018200bc034804500ae1204020843100d6147c040855f06f202cc0218103031e057c36886ef1fbe111c8c885430016023473688e8811b015c02c844c8103052c0c4871308e23b9c25b94390a8101ae02b8fdb00da00940219191001633440af924f00d6141421282c680d7015c7ed804500da030402084310dde07dc28e8025008646442a1800b02be040c04084250abe509478093cf00d50206036815f19a2373c060804500ae3f6c02084472322352421884810dde07dc28e810300863adc0128543001601a40a5815b005e0d6c9f1806b0e2639b461482131f9611c477380f5010212f4085868d0b6604146fa8e651cce388c1e24081890242141cb4025808a01b406091910a86002c66881030dde015c040848709462e2c2238557004a147412087bb0f86516c6ea835b00d61f943fc8fca80d7015c02c8115015e228c124402580da1bbc02b8045018202042518b8b011a057c7ef8447090e002c021803b19a2142c081802f004a01aa046c14b02b60d62035c05700e223941f6805700b201ac64c408180da03040af806f0dde01b47ed9191008a010c020814b02b6057c081802f00ae12045c580c308b2023430f8277252649dc8de80f5204227dca2f4025a0420092021c06d005e020401d8042810301b402b8081018211248c88cd1005e02c40e381a91e5101160368cd102be0112060ccd100da057c022924f00da030408191912702057c00d91890f3e006c77f82a0820b4a944fb89c08183040c8c88fdb27021bbc0368cd1001600bc02b8069092203040e6850b03ee045432581cd0c4218642768dea81834e040ad815f00ae117c22e86e304ee12047ef846d084604140cf86c3023e161414f404380ae02040584025a4ee043c7dc400b80da3f6c84c87e902b644fc368802f1fb651545c7806d02be006c37790990f66247c0ad913f21f60ea41278cd10206015c09080c1004a050c16e8043090211946b788e11b6e0e4c6d18d9f1dce3e9c2c9821b0c0e01dc2dc80f51b620fec1e4868f10be09ec4168321045e002c8c88eb6828701b40af8cd11c9e01b40af81031b4e3f6c87d802f28aa2e3c06091910dde39047c3887f004a42643d9891f008611946f88e511c1a3e9c2dc83fb1c91010e11a8464804b00bc5c7802500da057c3778fdb21321ecc48f8fa721f6015c92e815b227e017c0179455171e006c668810300b246449218235066e0a9c7e5908108a2069a012c12123223f6c87d805724ba01b40ad913f00be057ca2a801b19a2040c01786ef02861c0c0128ddb1b7e35c46d08de71ba6128c238846d043a009c2308ee71bae376407a8042804b1c0c01291c71d66128c3528072804b3bf46cd8e071d623c34251847108da009410c80f708c23bd477c80438086058a0a1c06d02be040c8c88da71c521d84720412180da3f6ca2a90990fd2052c3898379052a0e52036c12119a201b49278738826300648ab412fa3223472036d19100da16b409782c5219a1042097ccd1269a209c8cd406d80da04840818cd11d250486668812080db01b46688121005e334481087388243015c135812080db015c036826b19a204869e2812e823f047c751406d8dde33440018131024246440364121823a0482098c131020607840a7820d19a2015c9279191072e16fc270902f0902121c48684af17b62c2ca918a4a826333440818a0503c215840989287037504c60178057020605940f08a050ac204c40a18f4e829f040c50281e1005e015c0c6821502ca15841e081311e9e1ed40a1c2290afe0fbc0cc816880db01b49a64103a32233440aa814f010e050c0178103205d06a602b83df04de46440d48155205d06a6377805707be09bc1de81f709020104135804b005e540c8a9919105fe183cab08075041a55c410b87cd0352114c23d84bf01860d4401b95090fe2323c1a6901e86a3030c24b8ed885ff015c1ef826f04d6087c020915323220b1eab0860e858b1a74626407fa01621fc01385950786086c1488ded01c6175403f410180720402131c7030ece16c212fd38907d507c693e91910b5a4a7c23f41ef83de112453983bc83df00649148f9f14e64e520eed47d26b1070605981dd236d065e2858087285607c20c8d32921c5061e73987691ce9043600c88b6809b3e94219804c820f006411240a780ae00d47ff858300364004931924525e60cb4a5c93ec810b3aa475587671d4501fe33281c08067450c9ae864f1a5d006e02b80330036369c8008fff0b0616048c8918900a200d49148e511cda3904014807f2502029c04288ff10fe222c1dc8364814f38347208e6d1ca639446d3818f0076071c1c293bf073638a407182c50fee2f0a03fc01b23223f94269833726f2015c019801b1b4e464472083c32452394c8c48e511fca393c8008d4904c637c410c85b90802010422484351c9a391420284210c0a392c72488511c52020423b401b9ffe160c80091911fca015c01a9263020e098c00d803b01624914979807f014e4fb416387132a064d32053d3e90037041c80082631ffe160c2c08fe500ae00d4914801b1b9e1414a59947525025564058401b820e3ffc7f2918900ae00cc02880352452006c1cb80b1018202042df866d032d006e914805700664644083801b0082) (ReplayFast.packedGroup 6 0xac1bc91910149032e04381d11cbe348c204840f112d02ae0438166812330ec0cc408d873e0bb417781de80f3126c11c953480df05d42a48c6280d71524850406398ee2bca02bc22f09322de202acd0309be36aa026c49b298e4f5a023c01900fa011c9d2804d01fa16740de93ef01fe0eec02a8057090e01bc21a93a080af011c8c880190e024e94026861101fa010422384d90896338430a83bb00c601f4048859d0bee174c18880190c42073408a8b0d0c32192c2539549243501560238019009a33841dd919101fa024438093a50c2216742fb80ff04aa0f5c22384d904e2021c586850501550136005804700aa006402685a525a21e6c31882f8809b480c035804700ae010422584330032111c9d2804d00fa015439c850b1b9e464403c950b09ee10941f3800d270501e69c0853918ee11e499b8bd717ba151c8c1406b808e006403e80550e7201349d2948e80af002c243811880ab013402b8019008e4e9493680d100fa079402a84250b52002c88b91b880af0134023801900fa015c2128f2d00d602443f8807900fa109400c92610b5251940da40798b5201be00c864125a2496a035c00b0032013403e8057084a1b8427e80470b5237941269117246a4e1c3f84057808e006438093a5055e0156026807d24ea000c09380552926540c02b4055808e006402692750006156c020844b0866111c06c9191077601f4310850b240e0c0c246918313d2279c1fb81832182386428a809713b901360268041088610da026c4870591011e0268cd1003201ac02686ed260e07641dd822503da03fc2e281f70c6e4ad4815807d281a00ec023848723220fd41f54047807600641dd806b009a4c1c0ec822501960d3407f85c500fa07540f9830503ee18dc95a86ed281a01bc020844300aa505c916804680ab0d34030922b0339013600582f700320eec03e804d084a01e403786370c7e01ac01d86e10b9e0f34513858f00aa0ae43b6808d155a0a0ca8589d6811b18dc31f807d009a10943708a27007601bc03c8019077601543b685cf07a210f422584430996445c0ce8eff1435015603e84250b9e163c02a86e100321ed460b842f1f1e0af480e838c80f318fc00c807d0f2207ec09e869f0776197c06784f111cd01ae026807d0fca01ac212863f0c6e133c16094f680d7013403e80190746109c2e9803b0c4201bc19383f30a16190c63b806b077e4ce4038406b98ee013403e80190746109c1f9806f064e190c285803b0c4201ac24a835480d731dc026807d00320e8c21383f30776197c037832701da0d6c28586370ba600ec00c83bb0c4201e4860806b0282125c046406b82464cdc81b84970a9201aa091cb4106fe2f9407a8549061901e600c828500f2048c0e6855120ae2ee470b412396822cdc7da808080f328ec0468fb51459013601d801900fa0eec31f806f009a1f9447b80791e120c9c2808707240e1f2428594bd0ea2006461b84db0246121c8c883f504bd048e2e9801900fa1884020844326a2107c06c937b0245107e1b594f280f31b2c3bb8753019d013600c86370c7e0eec01d807d0bf601e4001804d233e107c0208443087611bc2e783cd05721db4903923b0b1e1fa415e836b25ed107e2439191240e4d7203cc0190bf60eec2ad80d9024e0104221844b0866118403e806f0032123421d8e4f192a39c47518e831b1611bc03c878d1d5645a443f888b083e1824305847c809b3d1c02641b580fa10940da91a2887b4644005935c886f002c8a14435a5be514a02bc01900ae000c06c855b012201f402084470896110c133937b1a5e10ec02c83d91731015e00c8f470776013602b804c885f197c97c41b580fa10940da86e0884b002c13940578cbe034402b440d881a36da210c54303420e6a208c01914e647120e4c1c91b4d0dfe24b80f4805f1b2c3668793005e0dfc2be8f071e6510367828040820f06bc483405780ae041a023c057008d102e02b889283ef015c0fb422580ae0892202c05721210f5e02b83d68803015c92543f780ae10f2134c05704d105ae02b816a87df015c88e43e180ae138a0ccc05703310f7e02b884484a3015c12843c580ae14221e0c057085d0efe02b88e48773015c27a41b180ae06c215fc057057d02fe02b80be8493015c124439d80ae1b3a1cdc05726150e5602b937e8727015cab6436580ae330a1acc05718a90d4e02b8a5086a3015c675434d80ae5052190c05725e50bfe02b8e7e858f015c2b242c580ae4c02153c05713790a8602b8984853f015c491429580ae2482137c057132d090602b8990846b015c4cf422f80ae264a10bc057131d084e02b89628377015c4be41a980ae260a0d3c05712e9067e02b89788313015c4c0416980ae26a20adc0571299053e02b898c8287015c4c3412180ae26ba08fc0571375043e02b89528217015c4d1410580ae26c2081c057138903d602b89b48187015c4cd40c180ae253a058c05713b102be02b8950811b015c4aa408180ae262a03ac057136d01b602b89b880d7015c4e7406980ae2662022c05713a1010e02b89b2805f501407840258fd64ac2005c06b004a01140369191001633440af81030dde015c240802f090e3f7c28f86d1081a3ca4897919d07ed00be02b8fdb008a03040208431004a01ac00587f10dde07dc240804300d201b40a5815b0206)) (q (ReplayFast.packedGroup 6 0x1143f281290a861e741ad8c770cba41240e681150c861f0c0a0803b0d5a1d7c30c83590fbe052408f8f41039e14fc087887910e2164405c9159102a3f5406f82590531047e1ad93370a16150c85c90a310f2174c45086d502b205ac08f912d083604e20acc309217221d442a80b922b2066c17241498d961b3482481cd0252150c63b865d022a32fc01d810522822f2c40b90a71952106c1ec90671e2104a663b86cb0d9a197482481cd022a32fc321812906b2028c12488171146484c5e583fd195104a636586cd2092073432e8115197e050463b803b06b605640878929125628d4520820702921f841b88493025215ba0acc35b18ee1b2c366865d2092073408a8cbf028200ec1b9837d127a341c49f81051796124c0ac414198ee00ec50d8b7302820ddc5664159825242f20a0cc7716e600ec50d820304de011436586cd0fca1d7c0238025039a0d4487690b90a86152443c887110ee1e745c388a11faa23bc0a082b9036e190c32e8b7f07721834a998115214e025c2c895311fe50506374842927c9009636586cd20920db4012404598ee01145b9803b14361d445b383610e9e2e1c137854921da03fc0e640458ea231dc01d80450292341a024cbd7034a28d2022cc7700761864022886710e221b4465874f01fe07340b8810522823f9a022cc770e9e1d4439f803b023a0124022411d9a0e2ed45eb811d1f5a0e0c5cf4049875200ec3bc86190e9e1ddc3a8877b0e7e0c24024832b01fe07343ef934310f221c446588670282286c1a89467170d05061d48619028205261ae8373145505063ef8e5f027e15bc3338eee827f1f7c0b5849b027e0474294413f9456519c5df411d860e42ac5234045808a4e4c86e9015090e142c09f4045808a04740e6850b092a04fa022c7bd06660e84022850b027e121c24a946d039904fe01d83a906d64cda09eca1b047a2d9a012c019004904be0438178824f021c10f4123810e549a083c087208103fe00c892481fb0064a5340ed803241ba070c0191efd034e00c8682819f01f43eb40cb80323102058c0192729013e10c804e814b0a443bf408584fe0ae2025c2d70d1101163de83ca806300643e5402b805601d48c8800b010e4024070402ba32200ac03a8009269a0eec8178d2f08e20522015c085007601d4043804b091e000c4f88031205e121c022802a810b0c2419583332322021203ac03b2322002487b8075041a021c122800902be4d740c98309279a11c408385b709924bda042c04b01a64f3203ac075001243dc0af811880eb053400484870326110403a81bf08e2070a022c00906120834043804480eb075c0af808729a2010422084c927ea4bda022d05f06b641b40e881ad0a86436428d80cb0ad206ac46385dd074e137448183950f5a4992015c33500960024184905f010a09a4015804517f630745f780b1263a4854032914d16ae190c17383b2808b09a410680451d822fac03a93d300ca302c5a18bd1171603441158c4304ba060441c833917cd0116134805f041a021c7d88c5f122a21e4438850b0a86151c40a8867091e072c0d0805902da05fc60c8045128e21f456a8bc5091a48545378671067e0d043238625056609ea015c04b00120c241068087014a317c285848f00560a8c16381af025d029676080751cbe01942938d32810b012c0048309008e178c86c8e5f019602940e386d10109032e5f6862b00d9029628d90d920be02948a38209118e1c3412140a5845e108495b404b80120c2402581270ab603641d390d90412084a025c03b0012156c184804b0a16021c54f800b2855012e01b8a992a3a25841b48a8c8013011c004849d0c66033c0058009093a16841de4009814a0c24043818d0a86033c2ae855900960d6c065804108821b4400581c70366011c106818f27ea27a45c080c71a5e450c0048f2d1e92000c7e584d729f20ca416b82fd1c5a38ec3fe8e32819f029402581b3008e083419980cf19a2056416392ef1b120b12067c0a52322012c0d98087019e1cc4070d0df09d639e2067c0472666029402581b3041a0cac1998087031a011c977869b0fd60c24a2380cf21be142c28e800314d1033e3f580a5288e012c8c881b3037e16dc3498d591e65012e0438309041a012c3f5803b2322038409f94d10302033c00590090a3a511c29b93cc81c3029402591910fd60ccc023820d010e03840d88cd11a1253440c08cb281c30104025832b006e08343f580e1014a464401d8543010e06341848d890a0e0afc205855906ea0a9c691874522121ab420182d280970294184804b01fa4fd422093cc8197141c1f782bf054e512c205404b814a03fc0658007014a15743688087041a53440bd87c7232202942ae8087031a13242ac8543061204f4273804b0a16057c1a981231f15012e09a80872012012ca4b80ec827b159c261412380ca348a065c329014a063418480cb01ff112407e40cb8b5615743688543041a021ca68817b20da50740be84c904ee0b0c1db8e5f1a46065c28f840f09ee010422080cb09ce186a07ed3f5077903b61068d130b9a0f9c2c4823281970b5468d82d2814b021c06581d103de4fd405240cb8196063426940cf99a21cc480440cb810e032a052c18d014a0d6c264824a814b0294043818d071e032e106817f00a2072a052c08703a2374481f80cb02be) (ReplayFast.packedGroup 6 0xf6428d85dd07be126c5c5804128b201e204dca1901362df2050ca19045e126c5be90af119223bc4618fd50aa61f7c1ca80b911464f4c8aa8c590536016453885d300be08ac199827281372de411790ff159101e63ef822f09360e5449989350ebe00bc02f851b095217742b886450c8e4f6c46388c9111a23bc209866b0b3601e404b8f950d622dca03cc7df045e1ab4023807903b6026c224879f06b6210c5b9409b87a61f7c117849b008e11742a18b7309d2246a037c0690b6a08ba034c22f0fb61f5402f802f16f900f62d5803d0da207c4098403d8b5607c4768402f805e0ccc195806900fa00ec0618497007a2794511806500de028451d85e1100a079c5068a3301a2197c1558f4703fa0f148a0809a814300ec01287e514e6511c1d78a330f4e28da04dca23143200943f2879709e61d4471b82b1145101be03e809a807b1f94017807d004a49e40618497005e0ccc034802d004a01bc5498549007a2a441d794530ba629cc25280d9243a1eac856403d86b6144401e8a5c80df030c24b803b0c3200bc1958069005a0094032806f16ee2e8405085430f02031463e83af29fe1b645ef87a70a222f342b588c7119222d442c8f5321e208b406f83d9167e11540e040c58ba629cc22d8be50c86484a050cb7700fa0c2401287e515da1e5c64e87330e7e1d443b785d3176e2f94183841d03ce21ac59f8bcd106e0282037c02d06b600bc01d86190186125c0ba80650a92427404b8069005a0d6c3f28ac915e601bc08b882914e6511c57840a181420972061c02f005a0d6c034807d004a030c539827d18fa121c9e38aec818700ec30c8309005a0d6c1d5887110ce21e4465832b00fa00943f2806f039a125448a85430f2e1cfc3a8874f027e286c1ed8b8680df0094061806f2322054c99240c3804a064c037919102a600b401284d91cf234bc3c0846f08b501be8c884e080d300bc016835b0a161cc4062815f02ae4644034804900de030c08b80c6818b00bc398871d061214748c8802d0fca4f3406287810e5a194c2bb40c5804a03fc96c402f804a03141fc802f00d200b41ad850b00de415c06140c5805e01bc034850b005a0d6c53980c30a16415a061c2fb039900be0178059004a1f9439b873914e6011ca5b879723fa54dc01d919102ce424c23583ff1e0e035c0c9402f804a011c3f294b70f2e46442a187370dca1ce4a9b9279097a00ec539802d06b6030c0e690ed005e2bca061c02500160512037c06f092e030c034803b0c32142c023802d06b600943f2917b0a8615ac4648f53151e3c3c0328ed680df01bc539802506660fe2061c06900761864024850b008e00b41ad80250fca154408b856b118a23244118f53034a068c061406f892e01a401d86190092142c023802d06b600943f2806f039a15442b588c51046445493c8be480df011c012806f0a164f5c462882300d200ec30c8049008e00b41ad80250fca150c8508063222a030e93c8af6813700946e64069807601843f28047004a012401d917b0a861864285862d015e125c2b588c7116a49e451a8a390a1614740668a3729aa288a024c50b005a0d6c3f2803b009201a404d80c3266e2862061c7e50136011c012803b22f6150c30c802d06b615aca9188c9045e3d4c04b8fc118c501a6a78818d0e6a00b41c38049008e00ec285802d06b600943f280c50186030412087dd0fbe178410281730ae24d2c46188c90f5649e443388ef068201a495582912279031601d850b005a0d6c10480c5142e277c50e8065252e17844648ebf1ea623bc3d580db25560a442f340c58412142c016835b004a1f9401e8097018a23247a980db00ca49e453a40c5804a1f94360856b1726150c7ce40498076142c016835b0fca01240d38061073a295c04d8205266e2b240c6838700e24a5c2f0913703ce231c1b383d9159620dc9d8822b04b5026e24387350a0e29cc7f440498a160122037c33305e9012601d8047005a0d6c0d3849700924cdc564404980c2081401680250fca0e1c563927915a22b3463282db159d011694991bd09d2517a01ec09700dd00be51a810522824282016c02d066600b4012804707c500b6016850b007600943f280472a4237543cf80f10ea203fc2a191910a3a508c017846b107e055c82e8dcf05064fcc04d836e805f508c30c873f071207343ef856d1186233c433887b005e04f45b9402fa8463bfc08e8309268500b601280471baa52dc9fa94d6804b1b34114800b0072009438a871702cd009601681b70f2200d401e8025005e064c22f402d808e00bc01e8039005a004436587e50f3a1d3c2618926805f1b2c366802f209232fc1dd402f8ef218c4353811f00764644235800b0ef21f9415c86e90dce0d3c31886a70f1e00bc245402d807631dc0a0802d0b8e28d41be80e8805b00b43c980450fca043c15c8631069e1a9c01d811f0dd211ac8c880c51a3900b636680450fca043c15c8c770c62011c37486e7069e1a9c42b81410d9600ec3ce835b0252047c088903508d600b40249141061614a2024c6190216041402481391046231424b856a82170c2c0858ba9144a43b435082b5039904e62888bd4805b14f4241802d200504a601d812908d601143f2810f0d4e0ae43748631069e03148908eba8253011408786a70c62047e0058166821f1b343658cbf008e))) (q (q (ReplayFast.packedGroup 6 0x44c0b140838b7220c41fd910f013e39aa03fc9e905ba4de403e83c31f0e21fc444880f00fe34cc7dc8dff1c3200fc8c281130fe501fe7c3887f0786001c20493611a223eec10d80e30c0e16e435a407b80a6031c16b8f39099a02a2019c00b014e3ffc2bf803280a74644029800b1701014e8c885a319a2014c00193891e39014e0018cd11a6e464473a8dbb04da099472982cf1c7a101c2018ea100823c740ca819304ea11bc3958719060a1d6431740518006064a00cc003077500562e18e78801b08ec2c74009800e121c3338f312a0a1032003c007001634d2003c0090006016400383d30046101c2018409269e3a7c0208ea9015a0fa47568e970b3613441ea887f01e6033c2398e511c020adc0808e3a800f001c00680cf1d5100368c8800b154d001e0038e9f001634d42038009a32239ca003d191000636e4728800b154e3aa40568ead05ba4d3c13a8e730b4611cc03991c7191603e471d8fa71d2d000e003818d00f6005453e800b002a000c00492751ff2450a001c00300f6005453e80ec8007000c005800d0fce0e5a006c07b00fe07142de4009802a001c00585f8800f29cc00a8ff900160064110800d000e1fbca2384892285001e00a822100220034111858321923fe4005807b000e000c00c8009072e0e343f392790ea2511c36b84c32276147c799400380f60054198800b002a3fe48a18083007200340288053077a127400a8ff9001601ec7968fd907ca0c248398003010600341de849d00321222001c487002a1fbc063800317024bdc99f82df2a39020e00a822080a320d43f383bd093a00547fc800b00f601442d69165001a003c00885cb01fa1b5c2ab8f3303a60772029c07b002a001c029848714fa0ef2029c07b002a001c53e807b002a001ca228053008212740058ff9062a3cb469d407b831a1fac39e807b01a501fe005808280f71cf432a80151ff2002c03f85ad28ee01ec00181e3228501ee39e807f0b5a51dc18494ff0a16002c00a8ff9077a121c03d80190cc602fca8e802f14da2e0454c87670d7e3e2a03fc00b002a3fe439e8227001a11fa03dc7eb01c1013e2bd8439005a4fc201ec35b0141005e05b80de802b01440059191002a16ac05883a5093a450c697891d231a13dc7968f7903da023c1d29191001616ac24e91431e5a109400a946301963de49369073170246342778d2f09ee006401e8aa713d2055c0638eb71f96005c20488ff096234b2018ce67081234a200ad1910016005402785ab074a450c03d8019007a2a9c69789e90862460c94580890cc6055c2db80c71d6e066c052936100620a2a027c3a50b560a2200ac00b0b5634bc00c801508b9005e6928e6b1cce0f2434780f9009e09846fa401581120e9405d8015001616ac87d832900120ccc0ab855f0a3e061427b82bb0bd20e4497b40158032002c1d280bb0b5627a4285808906120434058803b0fce104432b8653200a339c064845d0aae49b40068015002e11ac2a1832902ba0ccc2db813b03e216ac063818d003200f455383a5090e20d45c08fcb068a0d24a7c93bb06964d8403f80a88177002c2d591428113002c09283a529460222018c18b086200c2047d233086214f2041c009010655c4181408380120a3201ec5ab010600f42d584251e5a022600585ab05ed00f68c880510b5639c400c808f011202ec01386630b563aa4741803d23f5022604480bb004e198c00c808f08b2127422e85ab1d523a0c98486050016397c697914302ae47746db8eab03f2471c3148e390ebe0bf41919226817716ac6c540898b56362c00c80890cc616ac0138ea91c3237b401ec00b1a5e00f40ab81f8811f16ac041826b0b560ef42188ea31ce202ec3318d2f2286030c70c9233011e187c27d93d88187362c1788157127102ee2d580191d5102860168a20811316ac00c8fb880f702242024079843a1a5c410406986861fec2318caf04462674269405780f654e405c817302de07fa002c00514322dcc03c8b7d0aaa01a45bc87d3045e080402b8649092602ec28b8d5d009a0ff4634407996e6001450c805700d22de4117802f00be1774a04405780d2015c5b880c300d22de4117802f16fa001450c8079014242bc59088c322621e8445d83c1083643545bb40c396e2030c0348005018a01e489840c5845e001450c82010186017c0348b7909521eac0028a1901a2197c0348b790fb201e41e0848516ee106c84540c380be01a45bc822f1642192c0028a19040212a204dc5df1d7e4a5c3d686c880d301a45be822f000a28641c982f3159101a6117803b143208043f3839300d200bc53984110082017c07686430ca6146c5908b710b6a02e45b980590aa235741ec9143088239ea037c0b300990016037800500b2026a037c02b010e08342858c8718dd00160028b79005601a41c98087072a08bc2b8804d118e232405980b9116a3d4c59080db012601bc13381e103720a042ac869316b62ddc5b994d516e901be0028393045e01a41ca857100de2dc45bc804d01722c8432f88c3117602cc04d8713029605fc0c0837914e244dc1ec84850836259401d86c6813700ac0348393010e08341ca816702c2142c09b95710ae216f418188c3006e150c476400580560e4c0438041000a12740b38b710a1601ba03cca1901362de41ca822f005e017c254864916e2) (ReplayFast.packedGroup 6 0x1f0c1ad804f0f31019e00680bf0006069c04d8a5680af081400680bf0aa2501c46389030a32015c03386df0df200343ef80bf0006027433f830927d20c02033c5dd0019015e28c800506261312025c00d000617740654045805a00dc19980e7278e049a01cc309281900760129278802316ec01f8077003e015a007c64b01720e7c04682ea801b01c4001c003101603f40078011001a055c0a381511c3649dc88b91bb0b02109404580ff0e35003600580390006202c0078111003a033c184800d000e040406b948727d2189c18740398006007488b830923763bc42c080fd0072134c0a38151010e0e5c3a880451ee203640bb80ff10250116001880b0022003c88b830923763bc48c8845f08ba51648a140299016117a00ec00300224644405800f000e019c14992f6802348ac001400fa406000e8c88003001e011c91480fd015a4324927800700220cb4014801d01fa01d407140298006003c02390c92452493c0088329065a03f40ae80ad001a47742698cad072e1e1c3bd81f1279a15ec0424011802203f2001c00b232203f401493f5018e00a49fa8b8100524fd4023800f279a0054069814d000e000c1299183089200344f480190a3e0a4c238846f09fa4bdc2db926b09c9000e24380490006147c73884f700e603e474a40038076142c024851f000613dc19680d48053034c0078e531b4e39047c3887f111600642308047000e121c0148449086235f48f38e448053142c0078047000e394c2cb8e6d1c82369c01493bf009638a40228215041a0054529404581ae393400c8841189605842b092d70982003463b853b2ae210049f59140802302b49bc400f808e0c24007801b00210086a7580408023004400580211fca003a008c00f006a55dc0078007001600d48c880111a0634cc69280d3089234c413190211a6d00460078007051e002c01a80451c32095c008844901a501160078007051e464400580d30892004419084091c2100461848106801f003c008804500cf46440784045800e002c1498021a3224bda00ecda9052635ba008c00f001a001c6688195232235d407483f11b060a4c72b400fa322003c07e80ad0016004475b8015003a526c010401d9f7601a400e4021801a0ec40038045252601a4010404581fa065405683f1008a360c03482911c2501161f881951c5e471c78e40219b0238b46fa80ef007e201c40c8067012e4752007c00b0122004407e8309001e464401081f91f96011461a801d044609cc20483fd2a16399200ec01d1a49024600580110b4616b42d7800d004207e460f8b808023001c06791bd00d2024400885a30b5e16b46d58dbb11c202c2048c0cf00b233440664011a37a01a40678007061202446db800f039200446dd80b188ae042a048c309189646f400683b101a602c445581950556024414340cf801a03f418480cf015a0ec42d191171ade46f46dd8d9f00d2411c22b8da505d210ac10b8b63012e00ec50a40cf8016033c891800e819f002c00680fd0612033c88b91bb0202051c0a880870b023bc444080ff08a2517caad80dc819f464400580c6819b002c0038d031f7634cc8918069002234dc68f870305a2042a010c01100423eec034801c804346440108011000e0034066900b1112207c33484091f7201a471c40cd9b16307c6c7401d9a3e471c69b4011a322003473892931cea01a4381955b1c59003e00680fd0b5a40847fe9191068e004400e80cd001e349473892931b0236ac7378e2d059e03dc334881901e6222c45283fd1cca229c7358c4703d2399c19b9026819b1c44493400fa322031c0039021003a23fc444881f068e19a468f84091c71003663b80cd01fa033c70785ad0e4202b4394924f219208a4139800f25fe18c42bd861d001a28ba067c721004a02b4394924f20420e3c00790c9072e05fc13985ad079e50fc9f8875525fe15ea066c0fd019e00ec0168c77019a01248c8800b002a03661c6815711aa48ac8dd82a50e364fb43d48272819f31dc00580072322033c07882930a0a4bda067c0d3090e46442e993f50c2e48ac00a80fd0a16141409180d9019d042e2cb810b11f6221c80583d5004633e2085c5750c4e035a07fc29d073103f6a0580f5801610b2078c00b13d103b669280d31bea10c41188e6681d333e41498d2281c727a408d92f681c3174c115842481a7046406991912649034e8c8922b015a00540694099841a021c0b240038006026206cc00303ed035e00181cc81a7000c1714071800601c2068c00306fd02460018090819f000c12840cb80060d9a064c0030781031600182cc8187000c76040bf80061cd205dc0032a8d02de001905e8163000c96540a980062f82053c003168102960018bce8143000c07a409f800628ea047c00317c902260018b528103000c040408380062cda03fc003142101ee0018b2c80ab000c5f6403380062d5200ac0530066334402a801508c901560198cd100a6005477f807b00fe015416e935080ff000c034801b08e6168c0ca891d04ea322c9aa85c908ea01fc023845880ff000c237819280f700cc6688167002b000c2d1826d21ee00542fb40338006014c00580c726ba0b7416f937925ee01f40038d4900663adc4f4807b00d204b403f8d251c2239c46fa9293007e086c041880911be245c8c183bb08c210c40038e150062)) (q (ReplayFast.packedGroup 6 0x1c4058047002100660038047232200a2003c00b01a60404405800b008e001c9158003088227a48a1801908e210c423080e5003634cc7388e391d2a3a0c011821d01f647ac02e8162803748ac00584412286006423880e508c210c440589e90202011c0038003251600c400d83c70c0a479c2a584091002175c69680791a3d006e00c8461008e4a2c080880b0016001c0018e671a4a3604716801b23ce3d8400f8899112a1d7c40788a9232e063c2af8521004239ac1d6820f030e3952010c00b0d2e03ec07680bd0969006e69283fd1cc9005e06b801b002e144408140178a16005a00dc50b000200ac055801b1a12150c097835b21d9006e055809904ce04cc4ed4017826e00ac04c400180020094001851700c50006001819f004a00bc0228035016e000430c80211d9a15b4461889b004a006c00b8055147e00e45f48bdd004e2f8ca299067262a0f6482e8ca91e8e2e2c5e94027919223bc46188bb063a17840f540178002008405b86191d9a15b4464801b006a23bc46288f9002e023c51c8bd70bc207ac01f4017808a00d405b800100423b3400d8003002e18642b6809f11923d4c025804e802f1d1405b80010c320084766856d118a23e401f80010c3202dc00d803500423b342b68045118622ec2a68025094a514c05490d5119223bc7a98bd5095a019449e80171fd6236c04a81632555000601a818f0042006c001800101760e6c7ab93d70bc2019446388c9009a22347a988ef016a106402787c12555000601a818f004202dc00d80030ad2231c464888d116a3d4c4778001011e2fa4021894112861784024820900ca302c00b804f2696013489b84190f5a191c05a802701d63f5c907880902560f72000c035004a0004104803c800302dc01a856911923d4c0c7802500360004027803d807a01b2027c06501b5000605b856911923d4c46188bb118e223400d80030002028402a80650e8a3fac06f80a50166076c05c80b50a5e14b4053841b0cbe12141ec8417082a176c2a580eb09a23882000c0b70ad2232447788c31176006c00185e125564d2c324804b053e0a5403680010092202444594a923ce14ac2558104809717849a586450c9215a446488ef03d6231c4468065009a10640ed80b50a5e3f5c4488c5280931764312866a8043006c0108065008b00d405b80250036028403685e1007a18640578571269623143d588f9000a4f54082403d806e05a40028369020900e605b805500da2d149eb849b14f5008602280b7004216d4104803d003600d42b888c91ea6037c0598049013e28cc89b865f0071012601a8021016e08242b888c91ea6036c049823e808b0084104803d016e006c0248035003215c484288c90f7a3d4c06f80b30172042402280a68093027c50680b9009900f605b801b031e081401e80a100da0d947e988c911de00d42f0888f177a48741ec81430c9203248638120807b00d405b85b5040a006c2b888c91ea6037c05c803d00aa2f4c5a284230f4201161ec85e1111d00f601e801b0bc2003201ec553016e08142b888c91ea6037c05c80b30b6a00f4447803987b200e201fd3d5000900f63219213014a197c05340398212006201ac49501a10096010802509360342012c0250042001400d80c304120c6c28d83a72552231c97480d6804b000c57d40218006067a00dc00314b9004e9ed86b900090046156805080133014800832d003600440bf8013000a021c03e821104da48a4001807100120082009d02300230cb4190803505fe0c941ab400f8c96212447985bb01c219ba002c00500062b32002c00d000600440d38fe7119e21ec0078013048e0012009c003001e295c0d38209001a004c012805f0a32177c9ed806700720c02012d4230027000c0d3802500c20d6c01d838515ae2b1c3a3932d2a7d003e00181a7004a0184008800d001e0d6c8768005071652cc1c28ad70602404c563400f801e5154002400f8022003400181a71fce233c43d800f156a009403080bf075212ec009804500bd004e18486f9194a021c106835f026a4e4428f80128023153c012800300c200ec56b400f804a000c007803b00c1003e007854f00062b5a007c00d004a02fc008800504162454051800f01820014105800d0c9600f4254805e807b0d6c002802d046a0d8c01b8240801f501c4618fd51196192c1da921b0fbe32ac45190fd1fe616ec00f880d06760cf4165800f0dfa0c7c7ae910e80230a5c008805f0a32012a008c0250006069c006864b0fbe02fc1048fe71956228c87e88c324260ed42c8800d0c963f542dd803f1fe6181c10d8867003e000c01e87ed0fbe01844978ad714ae0cbc406801118d6456c1ad8278807b00b41c58060804b081400680bf0aa2501c467887b004a01247d88004804b0c24102800d017e1544a0388cf10f600940248005007a2d8411a403d800a013c02f800d0aa2063c01e90ec8093013ca9f4025809e017c102800d017e1544a0388c31176000c023802d0fca0124012801d2a6e015c1c38ad1159e414c5634057809e017c016835b040a003405f8551280e233c43d90b30009005e02d8016809f015c28c8205001a02fc2a89407119223bc0c78003034e24bc4968ac5009e295c2ef89310ed64f6c32386450d6e1aea027c003034e0034023804b133a08dc0028e7d23b2441c17d87510f66) (q (ReplayFast.packedGroup 5 0x40b388d51c690026008800b0011004e0098ea0802f003400890990fd21ed43e7832d28aa31dc002850b000e003c00f8001003a005c368801880431b44029401ba246394a009c1f52041004600880051ff243248dd801480230044a0580f50023000c00883330612142c038801300ea0efa008c0050042001c2858003008e0314020800b2322009400a91430b7a008c91480110f26006a012c0052322002c01084250a3a4eda00dc005072e2bf472f801b1dd10086003802080474bdc06382d926f100868c880ad002900064ce8000803b0aa4000401b80e2121c2ee933715f5005e1a187fa802703141f6400f89364f5c465800e8013085400b93a88003002400080268013006c009800500120c6400e87e1004a543c0ad4009803600ec004401b804200ec00d4021803a0ea4001846700c200bc82c8ac2803b001408a801d006602041d4802100fe008c01780888043007401d8032803b1d7c004875f0102006c010807e803700dc000801b003a2d14014835d000900a6000801d168a053c01982fb0a2e045200ec01b003a02040028115092a193200ec01d00360004053811506c608243a384970a9e438c46288f926d2001200ec01b022a153c00e836321d9007608a854f1fce231447c801b0e8e0004002931f26d1000663b80008037020c00d8b39054208240008b31000a0c641d3401b803a2cec00d8004803b011c3f2801d005200ec5054029805a0d6c15080291571006e04182a1093631dc59883750146153c08a4001800200260048003158500063f480012132006a014c08300d62cd2012d2eb10f2232c28d8c568047146498d40098012000c23340098012004e0018ac08013002400982090002006c0438023093600ac28d801f27ae233c43d8025005213548e440298002006c012851b16523dbc002402780062aea012c087041a04d41bc93ae8047029c0158087041a0824000801b0a36558c03d8135275e01641bc80b32292125c84440098026003428d849b00124f5c46488ef2995007e0598a051896142c02c804c8013000400d801f010e00243138ab9156e0b84002401f810e04d49c385ed00b20de4285806e8027007c509807f0a3617740094021892e0dea00fc005003e43fc56082090aa6126c1c081910f5612a200fc49705e601c2000c24f0001005e0038fae8003006c000800300ca119a000c00300e20004560801b0bbe0cc400b400198ee000200bc00b1a650006000801b003e020424b94cd011200bc019837b00fe005c99b8363006e020a00bc517002d007e0008115267a000400d83170009006e0018a5480331194029400782aa48ac00c91912286) (ReplayFast.packedGroup 3 0x2000c008800d18ee062400385350bbe001418d8015035200ec03092cd0375001e0088003000231dc0c49099065a1fa40d480050d72001c004801307c2006c00540078022000c00090990fd206a463b8189000a1ae40038020800300048dd8001001e001200ad1bb0d724324029400f9ff2432400a40018006004463b800521321fa400b8001001e146c58e400f801a004400194552132001400b80010016021c030811109361f3c1ad832d18ee154c45e81db11c601647e787a480170044001832d042a31dc50281e10ac21e92000c00d002242643e7832d1c96004c007800b05a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30286 : (runProg 6 (evenMask 217) (s30286,get4 s30286 0) p30286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h76 h82 h86 h88 h90 h100 h102 h106 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30286 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z5083 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1830 36),(R Z5838 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2701 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3633,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,Z5244,Z1064,Z1064⟩,⟨Z2027,(R (R Z6372 u24 24) u88 88),Z2027,Z2027⟩,⟨Z2906,(R (R Z7538 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R Z5392 u86 86),Z1389,Z1389⟩,⟨Z2236,Z6728,Z2236,Z2236⟩,⟨Z3085,Z7755,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),(R Z4797 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z5563 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2526 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3213⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3430,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5114 u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1896 u38 38),Z5956,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,Z7444,Z2753,Z2753⟩⟩,⟨⟨(R Z273 u38 38),Z3686,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1171,(R Z5293 u106 106),Z1171,Z1171⟩,⟨(R u102 Z2072 102),(R (R Z6398 u24 24) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2952 113),(R (R Z7560 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4005,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1419 u12 12),(R Z5420 u90 90),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2295,(R (R Z6794 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3109,Z7841,Z3109,Z3109⟩⟩,⟨⟨Z692,Z4827,Z692,Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5603,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z7065,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3229⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z953,(R Z5165 u106 106),Z953,Z953⟩,⟨(R u102 Z1961 102),(R (R Z6116 u24 24) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2801 u86 86),(R (R Z7502 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3756,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R Z5325 u86 86),Z1280,Z1280⟩,⟨(R Z2133 u106 106),Z6536,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2986,Z7647,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z557 79),Z4533,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z5461,Z1471,Z1471⟩,⟨Z2347,Z6826,Z2347,Z2347⟩,(R u63 Z3125 63)⟩,⟨⟨Z714,Z4881,Z714,Z714⟩,⟨(R Z1657 u88 88),(R Z5690 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2622 113),Z7108,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3585,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u82 Z998 82),(R Z5203 u86 86),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1977,(R (R Z6294 u24 24) u88 88),Z1977,Z1977⟩,⟨Z2855,(R (R Z7520 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z379 u24 24),Z3813,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1310 u18 18),(R Z5349 u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2152,Z6612,Z2152,Z2152⟩,⟨(R u63 Z3031 63),Z7696,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4772,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1503,(R Z5519 u90 90),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6864,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3183⟩,⟨⟨(R u79 Z742 79),Z5060,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),Z5740,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2666 36),Z7162,(R u36 Z2666 36),(R u36 Z2666 36)⟩,(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5088 u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u36 Z1834 36),(R Z5844 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2712 49),Z7395,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5255,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R (R Z6378 u24 24) u88 88),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R Z2910 u88 88),(R (R Z7547 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5400 u86 86) u106 106),Z1394,Z1394⟩,⟨Z2241,Z6738,Z2241,Z2241⟩,⟨Z3092,Z7763,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z659 79),(R Z4806 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,(R (R Z5569 u90 90) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3217⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5127,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1905 102),Z5988,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),(R (R Z7489 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z284,Z3703,Z284,Z284⟩,⟨(R Z1179 u88 88),Z5300,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2087,Z6448,Z2087,Z2087⟩,⟨(R u113 Z2958 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4161 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u76 Z1428 76),Z5432,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2304,(R (R Z6798 u24 24) u88 88),Z2304,Z2304⟩,Z3113⟩,⟨⟨Z702,Z4838,Z702,Z702⟩,⟨Z1606,(R Z5633 u106 106),Z1606,Z1606⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7084 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z966 u81 81),(R Z5175 u106 106),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1965 102),Z6144,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2814 63),(R (R Z7506 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3761,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5329 u86 86) u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2139,Z6552,Z2139,Z2139⟩,⟨Z2991,Z7655,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z599 76),Z4751,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1481,(R Z5488 u106 106),Z1481,Z1481⟩,⟨(R u48 Z2352 48),Z6836,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u63 Z3140 63)⟩,⟨⟨Z718,(R Z4886 u106 106),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5707,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z7118,(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3591,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1006,Z5211,Z1006,Z1006⟩,⟨Z2004,Z6320,Z2004,Z2004⟩,⟨Z2880,(R (R Z7524 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R Z400 u88 88),Z3826,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1343,(R Z5358 u86 86),Z1343,Z1343⟩,⟨Z2156,Z6652,Z2156,Z2156⟩,⟨(R u127 Z3050 127),Z7715,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z616 76),Z4778,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1507,(R Z5526 u90 90),Z1507,Z1507⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6875,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3195⟩,⟨⟨(R u79 Z746 79),Z5068,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,Z5746,Z1817,Z1817⟩,⟨Z2680,Z7171,Z2680,Z2680⟩,(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z5099,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1838 36),(R Z5851 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2731 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3661,Z244,Z244⟩,⟨Z1086,Z5262,Z1086,Z1086⟩,⟨(R u48 Z2039 48),(R (R Z6386 u24 24) u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2921 49),(R (R Z7551 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨Z1399,(R Z5405 u86 86),Z1399,Z1399⟩,⟨(R u48 (R u36 Z2247 36) 48),(R (R Z6765 u24 24) u88 88),(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨Z3097,Z7768,Z3097,Z3097⟩⟩,⟨⟨Z679,(R Z4814 u90 90),Z679,Z679⟩,⟨(R Z1549 u90 90),(R Z5576 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2542 49),Z6964,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3221⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z939,Z5137,Z939,Z939⟩,⟨(R u102 Z1952 102),Z6000,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2779 u38 38),(R (R Z7494 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3716,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1236,Z5311,Z1236,Z1236⟩,⟨Z2107,Z6496,Z2107,Z2107⟩,⟨Z2968,Z7594,Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4341 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),Z5443,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2327,(R (R Z6802 u24 24) u88 88),Z2327,Z2327⟩,Z3117⟩,⟨⟨Z706,(R Z4852 u106 106),Z706,Z706⟩,⟨(R Z1630 u24 24),Z5640,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R (R Z7089 u24 24) u88 88),Z2594,Z2594⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z978,Z5190,Z978,Z978⟩,⟨(R u102 Z1969 102),Z6168,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),(R (R Z7510 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3765,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1292,(R (R Z5335 u86 86) u90 90),Z1292,Z1292⟩,⟨Z2144,Z6572,Z2144,Z2144⟩,⟨(R (R Z3014 u90 90) u106 106),Z7672,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z604 76),Z4757,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1494,(R Z5493 u106 106),Z1494,Z1494⟩,⟨(R u48 Z2361 48),Z6843,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3154 127)⟩,⟨⟨Z722,Z4896,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z7133,Z2645,Z2645⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3614,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1016,(R Z5224 u90 90),Z1016,Z1016⟩,⟨Z2010,(R (R Z6354 u24 24) u88 88),Z2010,Z2010⟩,⟨(R Z2885 u24 24),(R (R Z7528 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z404 u88 88),Z3830,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1356,(R Z5365 u86 86),Z1356,Z1356⟩,⟨Z2191,Z6684,Z2191,Z2191⟩,⟨(R u127 Z3061 127),Z7734,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4783,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1511,(R Z5534 u90 90),Z1511,Z1511⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6898,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3200⟩,⟨⟨(R u79 Z750 79),(R Z5073 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1822 36),(R Z5818 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2688,(R (R Z7308 u24 24) u88 88),Z2688,Z2688⟩,(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3412,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5104 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1844 36),Z5866,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u113 Z2739 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3670,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1153 u24 24),Z5267,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2049 36),(R (R Z6392 u24 24) u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2940 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3883,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1407,(R Z5415 u86 86),Z1407,Z1407⟩,⟨(R u48 Z2254 48),Z6783,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,Z7790,Z3105,Z3105⟩⟩,⟨⟨Z688,(R Z4821 u90 90),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5584 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z6998,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3225⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3514,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z949,Z5143,Z949,Z949⟩,⟨(R u102 Z1956 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2790,(R (R Z7498 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3722,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1260,(R Z5315 u86 86),Z1260,Z1260⟩,⟨Z2125,Z6512,Z2125,Z2125⟩,⟨Z2978,Z7640,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z550 79),(R Z4415 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1452,Z5452,Z1452,Z1452⟩,⟨Z2342,Z6806,Z2342,Z2342⟩,Z3121⟩,⟨⟨Z710,Z4858,Z710,Z710⟩,⟨(R Z1653 u88 88),Z5660,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2598 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5195 u86 86),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u102 Z1973 102),Z6268,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2847 127),(R (R Z7515 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z375,Z3774,Z375,Z375⟩,⟨Z1300,(R Z5340 u86 86),Z1300,Z1300⟩,⟨Z2148,Z6588,Z2148,Z2148⟩,⟨Z3018,Z7690,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z608 76),(R Z4768 u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1499,(R Z5509 u90 90),Z1499,Z1499⟩,⟨(R u102 Z2383 102),Z6849,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z731 15),Z4903,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5735 u106 106),Z1765,Z1765⟩,⟨Z2660,Z7149,Z2660,Z2660⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3618,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1038,(R Z5233 u90 90),Z1038,Z1038⟩,⟨Z2019,(R (R Z6362 u24 24) u88 88),Z2019,Z2019⟩,⟨Z2896,(R (R Z7534 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u1 Z415 1),Z3847,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5370 u86 86),Z1369,Z1369⟩,⟨Z2218,(R (R Z6717 u24 24) u88 88),Z2218,Z2218⟩,⟨Z3071,Z7745,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),(R Z4788 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1515,(R Z5539 u90 90),Z1515,Z1515⟩,⟨(R u49 Z2515 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3209⟩,⟨⟨(R u79 Z754 79),(R Z5077 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1826 36),Z5830,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2697 u100 100),(R (R Z7314 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z5085 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1831 36),(R Z5840 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2705 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5245,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2028,(R (R Z6373 u24 24) u88 88),Z2028,Z2028⟩,⟨(R Z2907 u88 88),(R (R Z7543 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R Z5394 u86 86),Z1390,Z1390⟩,⟨Z2237,(R (R Z6734 u24 24) u88 88),Z2237,Z2237⟩,⟨Z3086,Z7756,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R Z4798 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,(R Z5564 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3214⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z5116,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1899 102),Z5960,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,Z7445,Z2755,Z2755⟩⟩,⟨⟨Z275,Z3688,Z275,Z275⟩,⟨Z1174,(R Z5295 u106 106),Z1174,Z1174⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z6400 u24 24) u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2953 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4007,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1425,(R (R Z5424 u90 90) u106 106),Z1425,Z1425⟩,⟨Z2300,(R (R Z6795 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3110,Z7847,Z3110,Z3110⟩⟩,⟨⟨Z693,(R Z4831 u106 106),Z693,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5605,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7068 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u63 Z3232 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z961,Z5167,Z961,Z961⟩,⟨(R u102 Z1962 102),Z6132,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2806,(R (R Z7503 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3758,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5326 u86 86),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2134 u106 106),Z6540,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2988,Z7649,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z593 76),Z4535,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1478,Z5462,Z1478,Z1478⟩,⟨Z2348,Z6829,Z2348,Z2348⟩,(R u63 Z3126 63)⟩,⟨⟨Z715,Z4882,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z7111,(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3586,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u82 Z999 82),(R Z5205 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1978,(R (R Z6296 u24 24) u88 88),Z1978,Z1978⟩,⟨Z2859,(R (R Z7521 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z383,Z3816,Z383,Z383⟩,⟨(R Z1313 u18 18),(R Z5350 u86 86),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2153,Z6628,Z2153,Z2153⟩,⟨(R u63 Z3037 63),Z7698,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4773,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1504,(R Z5520 u90 90),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6866,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3185⟩,⟨⟨(R u79 Z743 79),Z5061,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),Z5742,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2667 36),Z7167,(R u36 Z2667 36),(R u36 Z2667 36)⟩,(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5090,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u36 Z1835 36),(R Z5845 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2717 49),(R (R Z7398 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1075 u81 81),Z5256,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u36 Z2036 36),(R (R Z6380 u24 24) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2911 u88 88),(R (R Z7548 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,(R (R Z5401 u86 86) u106 106),Z1395,Z1395⟩,⟨Z2242,Z6739,Z2242,Z2242⟩,⟨Z3094,Z7765,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z660 79),Z4810,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,(R (R Z5570 u90 90) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2534 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3218⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5131 u106 106),Z917,Z917⟩,⟨(R u102 Z1906 102),Z5990,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2776 u38 38),(R (R Z7490 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3704,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1180 u88 88),Z5304,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2089,Z6456,Z2089,Z2089⟩,⟨Z2961,(R (R Z7565 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z525 15),(R Z4163 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u76 Z1430 76),(R Z5436 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2316 u47 47),(R (R Z6799 u24 24) u88 88),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3114⟩,⟨⟨Z703,(R Z4842 u106 106),Z703,Z703⟩,⟨(R Z1627 u24 24),(R Z5635 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z967 u81 81),(R Z5176 u106 106),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1966 102),Z6148,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2815 63),(R (R Z7507 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3762,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1287 u81 81),(R (R Z5332 u86 86) u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2141,Z6556,Z2141,Z2141⟩,⟨Z2992,Z7657,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z600 76),(R Z4752 u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1482,(R Z5489 u106 106),Z1482,Z1482⟩,⟨Z2355,Z6839,Z2355,Z2355⟩,(R u127 Z3151 127)⟩,⟨⟨Z719,(R Z4887 u106 106),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5725 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z7127,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3593,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u82 Z1010 82),(R Z5215 u106 106),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2006,Z6332,Z2006,Z2006⟩,⟨(R Z2882 u24 24),(R (R Z7525 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z401,Z3827,Z401,Z401⟩,⟨Z1349,(R Z5360 u86 86),Z1349,Z1349⟩,⟨Z2159,Z6656,Z2159,Z2159⟩,⟨(R u127 Z3051 127),Z7722,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z617 76),Z4779,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1508,(R Z5529 u90 90),Z1508,Z1508⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6877,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3196⟩,⟨⟨(R u79 Z747 79),Z5070,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1819 36),Z5750,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2682,(R (R Z7293 u24 24) u88 88),Z2682,Z2682⟩,(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5100,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1839 36),(R Z5852 u106 106),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2732 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3665,Z247,Z247⟩,⟨Z1096,Z5263,Z1096,Z1096⟩,⟨Z2040,(R (R Z6388 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u49 Z2927 49),(R (R Z7553 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z465,Z3879,Z465,Z465⟩,⟨Z1401,(R Z5406 u86 86),Z1401,Z1401⟩,⟨(R u48 Z2248 48),Z6768,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3099,Z7777,Z3099,Z3099⟩⟩,⟨⟨Z682,(R Z4815 u90 90),Z682,Z682⟩,⟨(R Z1550 u86 86),(R Z5578 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2543 49),Z6966,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3222⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,Z5140,Z941,Z941⟩,⟨(R u102 Z1953 102),Z6004,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2781,(R (R Z7495 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z300,Z3718,Z300,Z300⟩,⟨Z1242,Z5312,Z1242,Z1242⟩,⟨Z2108,Z6500,Z2108,Z2108⟩,⟨Z2969,Z7615,Z2969,Z2969⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4377 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1440 76),(R Z5447 u106 106),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2328,(R (R Z6803 u24 24) u88 88),Z2328,Z2328⟩,Z3118⟩,⟨⟨Z707,Z4854,Z707,Z707⟩,⟨(R Z1631 u24 24),Z5650,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2595 49),(R (R Z7090 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,Z5192,Z979,Z979⟩,⟨(R u102 Z1970 102),(R (R Z6238 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2840 127),(R (R Z7511 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z3769,Z349,Z349⟩,⟨Z1294,(R (R Z5337 u86 86) u90 90),Z1294,Z1294⟩,⟨Z2145,Z6576,Z2145,Z2145⟩,⟨(R (R Z3015 u90 90) u106 106),Z7677,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4761 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1495,Z5506,Z1495,Z1495⟩,⟨(R u48 Z2364 48),Z6845,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3162 127)⟩,⟨⟨Z723,Z4897,Z723,Z723⟩,⟨Z1712,Z5731,Z1712,Z1712⟩,⟨Z2647,Z7134,Z2647,Z2647⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨Z194,Z3615,Z194,Z194⟩,⟨(R Z1021 u88 88),(R (R Z5228 u90 90) u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2013,(R (R Z6356 u24 24) u88 88),Z2013,Z2013⟩,⟨Z2886,(R (R Z7529 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R Z405 u88 88),Z3831,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1362,(R (R Z5366 u86 86) u106 106),Z1362,Z1362⟩,⟨(R Z2212 u47 47),Z6688,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3062 127),Z7736,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4784 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,(R (R Z5535 u90 90) u106 106),Z1512,Z1512⟩,⟨(R u49 Z2510 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3201⟩,⟨⟨(R u79 Z751 79),(R (R Z5074 u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1823 36),(R Z5820 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2691,(R (R Z7309 u24 24) u88 88),Z2691,Z2691⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3417,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5108 u90 90) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3680,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1154 u24 24),Z5289,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2050 48),(R (R Z6394 u24 24) u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2943 113),(R (R Z7557 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3884,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1409,(R Z5416 u86 86),Z1409,Z1409⟩,⟨(R u48 (R u36 Z2259 36) 48),Z6784,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨Z3106,Z7794,Z3106,Z3106⟩⟩,⟨⟨Z689,(R Z4823 u90 90),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5585 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z7000,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3226⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z950,Z5145,Z950,Z950⟩,⟨(R u102 Z1957 102),(R (R Z6048 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2791 102),(R (R Z7499 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3733,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R Z5316 u86 86),Z1273,Z1273⟩,⟨Z2128,Z6528,Z2128,Z2128⟩,⟨Z2979,Z7643,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z551 79),(R Z4416 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1455,Z5453,Z1455,Z1455⟩,⟨Z2343,Z6819,Z2343,Z2343⟩,Z3122⟩,⟨⟨Z711,(R Z4876 u106 106),Z711,Z711⟩,⟨(R Z1654 u88 88),Z5661,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2609 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨Z147,Z3577,Z147,Z147⟩,⟨(R (R Z993 u18 18) u24 24),(R Z5196 u86 86),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u102 Z1974 102),Z6276,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u127 Z2849 127),(R (R Z7517 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3794,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1301,(R Z5341 u86 86),Z1301,Z1301⟩,⟨Z2149,Z6590,Z2149,Z2149⟩,⟨(R u63 Z3019 63),Z7691,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4769,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1500,(R Z5510 u90 90),Z1500,Z1500⟩,⟨Z2384,Z6851,Z2384,Z2384⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z732 15),(R Z5057 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1770 36),(R Z5736 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2663 36),Z7155,(R u36 Z2663 36),(R u36 Z2663 36)⟩,(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3619,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1046,(R Z5234 u90 90),Z1046,Z1046⟩,⟨Z2022,(R (R Z6364 u24 24) u88 88),Z2022,Z2022⟩,⟨Z2897,(R (R Z7535 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z426 1),Z3848,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,(R Z5371 u86 86),Z1371,Z1371⟩,⟨Z2219,Z6719,Z2219,Z2219⟩,⟨Z3075,Z7749,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z645 79),(R Z4791 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R Z5540 u90 90),Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3210⟩,⟨⟨(R u79 Z755 79),(R Z5080 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1827 36),Z5831,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2698 u100 100),(R (R Z7315 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z5086 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u36 Z1832 36),(R Z5841 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2706 49),Z7350,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5246,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2029,(R (R Z6374 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2908 u88 88),(R (R Z7545 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5397 u86 86) u106 106),Z1392,Z1392⟩,⟨Z2238,Z6735,Z2238,Z2238⟩,⟨Z3087,Z7758,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),Z4801,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,(R Z5565 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3215⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5120 u106 106),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1900 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,Z7450,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z277 102),Z3697,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1176 u88 88),(R Z5296 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4125 u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1426 76),(R Z5429 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2302,(R (R Z6796 u24 24) u88 88),Z2302,Z2302⟩,⟨Z3111,Z7850,Z3111,Z3111⟩⟩,⟨⟨Z694,Z4832,Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5606,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z964 u81 81),(R Z5172 u106 106),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1963 102),Z6136,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2808 63),(R (R Z7504 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3759,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5327 u86 86) u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2137,Z6544,Z2137,Z2137⟩,⟨Z2989,Z7651,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z594 76),Z4701,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1479,Z5463,Z1479,Z1479⟩,⟨(R u48 Z2349 48),Z6830,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u63 Z3127 63)⟩,⟨⟨Z716,(R Z4883 u106 106),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5700,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z7112,(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3587,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u82 Z1000 82),(R Z5206 u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2001 u47 47),Z6312,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2860,(R (R Z7522 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z390,Z3817,Z390,Z390⟩,⟨(R Z1314 u18 18),(R Z5352 u86 86),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2154,Z6632,Z2154,Z2154⟩,⟨(R u127 Z3045 127),Z7700,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z614 76),Z4776,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1505,(R Z5521 u90 90),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6869,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3189⟩,⟨⟨(R u79 Z744 79),Z5062,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),Z5744,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2669,Z7169,Z2669,Z2669⟩,(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z5091,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1836 36),(R Z5846 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2719 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3654,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1084,Z5260,Z1084,Z1084⟩,⟨(R u36 Z2037 36),(R (R Z6382 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2912,(R (R Z7549 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z3874,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,(R (R Z5402 u86 86) u106 106),Z1396,Z1396⟩,⟨(R u48 Z2243 48),Z6745,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3095,Z7766,Z3095,Z3095⟩⟩,⟨⟨Z669,Z4812,Z669,Z669⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5571 u90 90) u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z5135,Z922,Z922⟩,⟨Z1923,Z5994,Z1923,Z1923⟩,⟨(R Z2777 u38 38),(R (R Z7491 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3708,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1181,Z5305,Z1181,Z1181⟩,⟨Z2096,Z6474,Z2096,Z2096⟩,⟨Z2965,(R (R Z7566 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4257 u86 86) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1437 76),Z5440,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2318 u47 47),(R (R Z6800 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3115⟩,⟨⟨Z704,Z4848,Z704,Z704⟩,⟨(R Z1628 u24 24),(R Z5636 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7086 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z969 u81 81),(R Z5177 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1967 102),Z6156,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2826 63),(R (R Z7508 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3763,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1289,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1289,Z1289⟩,⟨Z2142,Z6564,Z2142,Z2142⟩,⟨Z3002,Z7667,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z601 76),Z4753,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1491,(R Z5491 u106 106),Z1491,Z1491⟩,⟨Z2358,Z6841,Z2358,Z2358⟩,(R u127 Z3152 127)⟩,⟨⟨Z720,(R Z4888 u106 106),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5727,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z7128,(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3595,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u82 Z1011 82),(R Z5222 u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2007,(R (R Z6350 u24 24) u88 88),Z2007,Z2007⟩,⟨(R Z2883 u24 24),(R (R Z7526 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z402 u88 88),Z3828,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1350,(R Z5361 u86 86),Z1350,Z1350⟩,⟨Z2162,Z6660,Z2162,Z2162⟩,⟨(R u127 Z3056 127),Z7724,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4781,Z618,Z618⟩,⟨Z1509,(R Z5530 u90 90),Z1509,Z1509⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6881,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3197⟩,⟨⟨(R u79 Z748 79),Z5071,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1820 36),Z5751,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2684,Z7304,Z2684,Z2684⟩,(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z5102 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1840 36),Z5856,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2733 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z258,Z3666,Z258,Z258⟩,⟨(R (R Z1102 u18 18) u24 24),Z5265,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u48 (R u36 Z2047 36) 48),(R (R Z6389 u24 24) u88 88),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨(R u49 Z2929 49),(R (R Z7554 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,⟨Z1403,(R Z5409 u86 86),Z1403,Z1403⟩,⟨(R u36 Z2250 36),Z6777,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3100,Z7779,Z3100,Z3100⟩⟩,⟨⟨Z683,(R Z4818 u90 90),Z683,Z683⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5579 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z6979,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3223⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3506,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z943,(R Z5141 u106 106),Z943,Z943⟩,⟨(R u102 Z1954 102),Z6008,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2782 102),(R (R Z7496 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3719,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1256,(R (R Z5313 u86 86) u90 90),Z1256,Z1256⟩,⟨Z2109,Z6504,Z2109,Z2109⟩,⟨Z2972,Z7633,Z2972,Z2972⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4379 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1442 u90 90),Z5449,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2329,(R (R Z6804 u24 24) u88 88),Z2329,Z2329⟩,Z3119⟩,⟨⟨Z708,Z4856,Z708,Z708⟩,⟨Z1644,(R Z5656 u106 106),Z1644,Z1644⟩,⟨(R u49 Z2596 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R Z5193 u86 86),Z980,Z980⟩,⟨(R u102 Z1971 102),(R (R Z6240 u24 24) u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2841 127),(R (R Z7512 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z3771,Z353,Z353⟩,⟨Z1295,(R (R Z5338 u86 86) u90 90),Z1295,Z1295⟩,⟨Z2146,Z6580,Z2146,Z2146⟩,⟨(R (R Z3016 u90 90) u106 106),Z7679,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z606 76),Z4765,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1496,Z5507,Z1496,Z1496⟩,⟨Z2367,Z6846,Z2367,Z2367⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z727 15),Z4901,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),(R Z5732 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2652,Z7136,Z2652,Z2652⟩,(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3616,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1023,(R Z5230 u90 90),Z1023,Z1023⟩,⟨Z2015,(R (R Z6358 u24 24) u88 88),Z2015,Z2015⟩,⟨Z2888,(R (R Z7530 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z406,Z3832,Z406,Z406⟩,⟨Z1364,(R Z5367 u86 86),Z1364,Z1364⟩,⟨(R Z2214 u47 47),Z6700,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3063 127),Z7738,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4785 u86 86) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,(R Z5536 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2511 49),Z6920,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3203⟩,⟨⟨(R u79 Z752 79),(R Z5075 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1824 36),(R Z5821 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2694 u100 100),(R (R Z7310 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨Z35,Z3418,Z35,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5112 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),Z5872,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3683,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1167,Z5290,Z1167,Z1167⟩,⟨(R u102 Z2059 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2946 113),(R (R Z7558 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3885,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1412,(R Z5417 u86 86),Z1412,Z1412⟩,⟨(R u76 Z2278 76),Z6790,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3107,Z7824,Z3107,Z3107⟩⟩,⟨⟨Z690,(R Z4824 u90 90),Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5586 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),Z7006,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3227⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3521,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z951,Z5146,Z951,Z951⟩,⟨(R u102 Z1958 102),Z6072,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2793 102),(R (R Z7500 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3735,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1274,(R (R Z5320 u86 86) u106 106),Z1274,Z1274⟩,⟨(R Z2130 u106 106),Z6532,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2981,Z7645,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z555 79),(R Z4525 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1456,(R Z5457 u106 106),Z1456,Z1456⟩,⟨Z2344,Z6820,Z2344,Z2344⟩,Z3123⟩,⟨⟨Z712,Z4878,Z712,Z712⟩,⟨Z1655,Z5662,Z1655,Z1655⟩,⟨(R u49 Z2610 49),Z7097,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3578,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z995 u24 24),(R Z5197 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1975 102),Z6280,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2850 127),(R (R Z7518 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3797,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1304,(R (R Z5345 u86 86) u106 106),Z1304,Z1304⟩,⟨Z2150,Z6600,Z2150,Z2150⟩,⟨(R u63 Z3024 63),Z7692,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4770 u90 90),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1501,(R (R Z5514 u90 90) u106 106),Z1501,Z1501⟩,⟨(R u102 Z2394 102),Z6853,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3175⟩,⟨⟨(R u15 Z735 15),Z5058,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,(R Z5737 u106 106),Z1791,Z1791⟩,⟨(R u36 Z2664 36),Z7159,(R u36 Z2664 36),(R u36 Z2664 36)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3620,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1048,Z5236,Z1048,Z1048⟩,⟨Z2024,(R (R Z6368 u24 24) u88 88),Z2024,Z2024⟩,⟨Z2899,(R (R Z7536 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z434 65),Z3849,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5372 u86 86),Z1382,Z1382⟩,⟨Z2223,Z6721,Z2223,Z2223⟩,⟨Z3080,Z7751,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4792 u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1517,(R Z5541 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3211⟩,⟨⟨(R u79 Z757 79),(R (R Z5081 u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1828 36),Z5835,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2699 u100 100),(R (R Z7316 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3351,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z5087 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1833 36),(R Z5842 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2707 49),Z7359,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5247,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2030,(R (R Z6376 u24 24) u88 88),Z2030,Z2030⟩,⟨(R Z2909 u88 88),(R (R Z7546 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5398 u86 86) u106 106),Z1393,Z1393⟩,⟨Z2240,Z6737,Z2240,Z2240⟩,⟨Z3091,Z7760,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z658 79),Z4802,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,(R (R Z5567 u90 90) u106 106),Z1530,Z1530⟩,⟨(R u113 Z2530 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3216⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5125,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1901 102),(R (R Z5976 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2768,Z7458,Z2768,Z2768⟩⟩,⟨⟨(R u102 Z282 102),Z3701,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1177 u88 88),(R Z5297 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2084,Z6412,Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R (R Z7563 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R Z4127 u86 86),Z512,Z512⟩,⟨Z1427,(R Z5430 u90 90),Z1427,Z1427⟩,⟨Z2303,(R (R Z6797 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3112,Z7852,Z3112,Z3112⟩⟩,⟨⟨Z695,Z4836,Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5607,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z965 u81 81),(R Z5173 u106 106),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1964 102),Z6140,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u63 Z2811 63),(R (R Z7505 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3760,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5328 u86 86) u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2138,Z6548,Z2138,Z2138⟩,⟨Z2990,Z7653,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z595 76),Z4703,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1480,(R Z5481 u106 106),Z1480,Z1480⟩,⟨(R u48 Z2351 48),Z6832,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u63 Z3128 63)⟩,⟨⟨Z717,(R Z4884 u106 106),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5706,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z7117,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3589,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1004,(R Z5207 u86 86),Z1004,Z1004⟩,⟨(R Z2002 u47 47),Z6316,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2871,(R (R Z7523 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z394,Z3823,Z394,Z394⟩,⟨Z1341,(R (R Z5356 u86 86) u106 106),Z1341,Z1341⟩,⟨Z2155,Z6636,Z2155,Z2155⟩,⟨(R u127 Z3049 127),Z7702,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4777 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1506,(R (R Z5525 u90 90) u106 106),Z1506,Z1506⟩,⟨(R u48 Z2465 48),Z6873,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3194⟩,⟨⟨(R u79 Z745 79),(R Z5066 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),Z5745,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,Z7170,Z2678,Z2678⟩,(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z5095 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1837 36),(R Z5850 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2727 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1085,(R Z5261 u106 106),Z1085,Z1085⟩,⟨(R u48 Z2038 48),(R (R Z6384 u24 24) u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2920 49),(R (R Z7550 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨Z1398,(R Z5403 u86 86),Z1398,Z1398⟩,⟨Z2245,Z6764,Z2245,Z2245⟩,⟨Z3096,Z7767,Z3096,Z3096⟩⟩,⟨⟨Z671,(R Z4813 u90 90),Z671,Z671⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5575 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6958 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3220⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3465,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z934,Z5136,Z934,Z934⟩,⟨(R u102 Z1951 102),Z5996,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2778 u38 38),(R (R Z7492 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3710,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1235,Z5310,Z1235,Z1235⟩,⟨Z2104,Z6476,Z2104,Z2104⟩,⟨Z2966,Z7578,Z2966,Z2966⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4259 u86 86) u90 90),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1438,Z5441,Z1438,Z1438⟩,⟨(R Z2319 u47 47),(R (R Z6801 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3116⟩,⟨⟨Z705,Z4851,Z705,Z705⟩,⟨Z1629,(R Z5637 u106 106),Z1629,Z1629⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7088 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z970,Z5186,Z970,Z970⟩,⟨(R u102 Z1968 102),Z6164,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2834 127),(R (R Z7509 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3764,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1291,(R (R Z5334 u86 86) u90 90),Z1291,Z1291⟩,⟨Z2143,Z6568,Z2143,Z2143⟩,⟨(R Z3013 u90 90),Z7670,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4754 u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1492,(R Z5492 u106 106),Z1492,Z1492⟩,⟨(R u48 Z2360 48),Z6842,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3153 127)⟩,⟨⟨Z721,Z4895,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5729,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z7131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3264⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3613,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u82 Z1012 82),(R Z5223 u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2009,(R (R Z6352 u24 24) u88 88),Z2009,Z2009⟩,⟨(R Z2884 u24 24),(R (R Z7527 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z403 u88 88),Z3829,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1351,(R Z5362 u86 86),Z1351,Z1351⟩,⟨Z2189,Z6672,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z7728,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4782,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1510,(R Z5531 u90 90),Z1510,Z1510⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6887 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3198⟩,⟨⟨(R u79 Z749 79),Z5072,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1821 36),Z5752,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2686,(R (R Z7307 u24 24) u88 88),Z2686,Z2686⟩,(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z5103 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1843 36),Z5860,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2738 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z261,Z3668,Z261,Z261⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨(R u48 (R u36 Z2048 36) 48),(R (R Z6390 u24 24) u88 88),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R u49 Z2932 49),(R (R Z7555 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨Z1405,(R Z5411 u86 86),Z1405,Z1405⟩,⟨(R u48 (R u36 Z2253 36) 48),(R (R Z6779 u24 24) u88 88),(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨Z3101,Z7788,Z3101,Z3101⟩⟩,⟨⟨Z685,(R (R Z4819 u90 90) u106 106),Z685,Z685⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5580 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),Z6992,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3224⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z948,Z5142,Z948,Z948⟩,⟨(R u102 Z1955 102),Z6028,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2787 102),(R (R Z7497 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3721,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1259,(R Z5314 u86 86),Z1259,Z1259⟩,⟨Z2122,Z6508,Z2122,Z2122⟩,⟨Z2977,Z7634,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4413 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,Z5451,Z1447,Z1447⟩,⟨Z2340,(R (R Z6805 u24 24) u88 88),Z2340,Z2340⟩,Z3120⟩,⟨⟨Z709,Z4857,Z709,Z709⟩,⟨Z1645,Z5658,Z1645,Z1645⟩,⟨(R u49 Z2597 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨Z990,(R (R Z5194 u86 86) u90 90),Z990,Z990⟩,⟨(R u102 Z1972 102),Z6256,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2846 127),(R (R Z7513 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,Z3773,Z366,Z366⟩,⟨Z1298,(R (R Z5339 u86 86) u90 90),Z1298,Z1298⟩,⟨Z2147,Z6584,Z2147,Z2147⟩,⟨(R (R Z3017 u90 90) u106 106),Z7688,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u76 Z607 76),Z4767,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1497,Z5508,Z1497,Z1497⟩,⟨(R u102 Z2382 102),Z6847,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z728 15),Z4902,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5733 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u36 Z2653 36),Z7142,(R u36 Z2653 36),(R u36 Z2653 36)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3617,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,(R Z5232 u90 90),Z1025,Z1025⟩,⟨Z2016,(R (R Z6360 u24 24) u88 88),Z2016,Z2016⟩,⟨Z2891,(R (R Z7532 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5368 u86 86),Z1366,Z1366⟩,⟨Z2217,Z6715,Z2217,Z2217⟩,⟨Z3068,Z7739,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z630 15),(R Z4786 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1514,(R Z5537 u90 90),Z1514,Z1514⟩,⟨(R u49 Z2514 49),Z6929,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3208⟩,⟨⟨(R u79 Z753 79),(R Z5076 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1825 36),(R Z5822 u106 106),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2696 u100 100),(R (R Z7313 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3420,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z906 82),(R Z5113 u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1894 u38 38),Z5934,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2745 113),Z7436,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3684,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1168,(R Z5292 u106 106),Z1168,Z1168⟩,⟨(R u102 Z2060 102),(R (R Z6397 u24 24) u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2947 113),(R (R Z7559 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z484,Z3886,Z484,Z484⟩,⟨(R Z1418 u12 12),(R Z5418 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z6793 u24 24) u88 88),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3108,Z7839,Z3108,Z3108⟩⟩,⟨⟨Z691,(R Z4825 u90 90),Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5601 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3228⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z952,Z5147,Z952,Z952⟩,⟨(R u102 Z1960 102),(R (R Z6114 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2796 102),(R (R Z7501 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,(R Z5322 u86 86),Z1277,Z1277⟩,⟨(R Z2131 u106 106),Z6534,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2984,Z7646,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z556 79),(R Z4527 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,Z5459,Z1470,Z1470⟩,⟨Z2345,Z6822,Z2345,Z2345⟩,Z3124⟩,⟨⟨Z713,Z4880,Z713,Z713⟩,⟨(R Z1656 u88 88),(R Z5688 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2621 113),Z7104,(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3581,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5201 u86 86) u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u102 Z1976 102),Z6292,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u127 Z2852 127),(R (R Z7519 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3810,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1307,(R Z5347 u86 86),Z1307,Z1307⟩,⟨Z2151,Z6604,Z2151,Z2151⟩,⟨(R u63 Z3025 63),Z7694,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4771,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1502,(R Z5518 u90 90),Z1502,Z1502⟩,⟨(R (R Z2397 u106 106) u112 112),Z6854,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3177⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5059 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1808,Z5738,Z1808,Z1808⟩,⟨Z2665,Z7160,Z2665,Z2665⟩,(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R Z5240 u106 106),Z1063,Z1063⟩,⟨Z2025,(R (R Z6370 u24 24) u88 88),Z2025,Z2025⟩,⟨Z2902,(R (R Z7537 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R (R Z5390 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2224,Z6722,Z2224,Z2224⟩,⟨Z3084,Z7753,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z647 79),(R Z4796 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1518,(R (R Z5559 u90 90) u106 106),Z1518,Z1518⟩,⟨(R u113 Z2525 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3212⟩,⟨⟨Z758,(R Z5082 u86 86),Z758,Z758⟩,⟨(R u36 Z1829 36),Z5836,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2700,(R (R Z7317 u24 24) u88 88),Z2700,Z2700⟩,Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30286 ok30286)
