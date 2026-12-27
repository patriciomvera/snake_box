import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s15636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6789068428839538032652) (lf 57349) (lf 57349)) (lf 1089973376620322962) (lf 131407344681134) (lf 113262583201856)) (node (node (lf 9887580933094851559428) (lf 7969930278730879074340) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 869299194305118368) (lf 1153060609204256956) (lf 1062924286098661384)) (node (node (lf 14429642887) (lf 1062963868517138500) (lf 14429642887) (lf 14429642887)) (lf 1513262256791076880) (lf 3359023) (lf 1004417077119418404)) (node (lf 4362346513) (lf 1567305453124927516) (lf 3375481) (lf 105015977476156))) (node (node (node (lf 2483101701) (lf 9002776801278559600660) (lf 2483101701) (lf 2483101701)) (lf 4362543159) (lf 16846315731) (lf 113262583201856)) (node (node (lf 11745239183) (lf 7969930282029413957674) (lf 11745239183) (lf 11745239183)) (lf 13893165191) (lf 2023615) (lf 891789698409218060)) (node (lf 14698127515) (lf 14698602707) (lf 3260741) (lf 1004418176765280294)) (node (lf 1324114369164197927) (lf 12986944728738600452128) (lf 117657408552976) (lf 6376095812))) (node (node (node (lf 4764803079) (lf 9002983966861419020308) (lf 4764803079) (lf 4764803079)) (lf 9224227824150619963546) (lf 206716105818168) (lf 8265105220901695832128)) (node (node (lf 114909770817677) (lf 6174572592) (lf 114909770817677) (lf 114909770817677)) (lf 14698537163) (lf 3293449) (lf 105013293121556)) (node (lf 88521223348365) (lf 1761367) (lf 3244369) (lf 6375899184)) (node (lf 1342130966160039946) (lf 7852630117) (lf 113260167282716) (lf 972888576562495562))) (node (node (node (lf 1122437) (lf 7674647265562168016932) (lf 1122437) (lf 1122437)) (lf 138551351550108) (lf 68727329366109) (lf 105012487651336)) (node (node (lf 12013723795) (lf 7969903268128231079992) (lf 12013723795) (lf 12013723795)) (lf 15839395980) (lf 3440927) (lf 122606552743972)) (node (lf 1826977) (lf 1777879) (lf 3539297) (lf 936846585403932722)) (node (lf 1071961176664260750) (lf 16040943787) (lf 105564793733166) (lf 6789068426640514777096)))) (node (node (node (node (lf 155659) (lf 76970377740300) (lf 155659) (lf 155659)) (lf 101717107957927) (lf 1657385143260282928) (lf 119860592590926)) (node (node (lf 9731940491) (lf 846767993437683750) (lf 9731940491) (lf 9731940491)) (lf 1153027620231119008) (lf 14093861976347205419070) (lf 666609717040283660)) (node (node (lf 3825475605) (lf 1099008059235991620) (lf 3825475605) (lf 3825475605)) (lf 15101206735) (lf 3277107) (lf 90166329573412)) (node (lf 12953329821) (lf 778331) (lf 3539321) (lf 108858027065412))) (node (node (node (lf 4630618117) (lf 1098959680723877908) (lf 4630618117) (lf 4630618117)) (lf 12886417590) (lf 2007157) (lf 117661569302606)) (node (node (lf 11745222791) (lf 936849882931986480) (lf 11745222791) (lf 11745222791)) (lf 1712327) (lf 17249050849) (lf 1004418175020449804)) (node (lf 14698111115) (lf 14698569875) (lf 3211591) (lf 105014769352746)) (node (lf 11745419399) (lf 1153045214564909216) (lf 117657408552976) (lf 129757338239044))) (node (node (node (lf 13355835527) (lf 7674611236765148987428) (lf 13355835527) (lf 13355835527)) (lf 68723839311931) (lf 8389615707) (lf 8265123242996786741326)) (node (node (lf 936836693155233932) (lf 1098989367538040880) (lf 936836693155233932) (lf 936836693155233932)) (lf 14698504331) (lf 3293453) (lf 1004411578487455764)) (node (lf 720662262378037388) (lf 135804116164807) (lf 3490135) (lf 6376095792)) (node (lf 128655344124075) (lf 7852564517) (lf 105563585773596) (lf 945870277333106768))) (node (node (node (lf 2885787659) (lf 7674674287159932289060) (lf 2885787659) (lf 2885787659)) (lf 516143) (lf 14020088513050138345532) (lf 860288693024784392)) (node (node (lf 14161436819) (lf 972878680756518968) (lf 14161436819) (lf 14161436819)) (lf 100949364644900102929432590) (lf 3195173) (lf 1004403882979688484)) (node (lf 1826971) (lf 51133398278171) (lf 3244397) (lf 105015709040696)) (node (lf 4362477585) (lf 9224444023324234301610) (lf 1572928) (lf 738665110243147784)))) (node (node (node (node (lf 1204357) (lf 936825693676273676) (lf 1204357) (lf 1204357)) (lf 135801968418983) (lf 7852679219) (lf 100067235512366)) (node (node (lf 10537246853) (lf 7674737338654227218470) (lf 10537246853) (lf 10537246853)) (lf 178127595151364) (lf 2105567) (lf 747674510333100044)) (node (lf 5973155849) (lf 15101206673) (lf 3408193) (lf 1098983323445657636)) (node (lf 15101075617) (lf 1827035) (lf 3416479) (lf 122609103093828))) (node (node (node (lf 9463472261) (lf 7674674278363839266836) (lf 9463472261) (lf 9463472261)) (lf 103916399648923) (lf 2023543) (lf 119861129461846)) (node (node (lf 1187857) (lf 1098979471933243440) (lf 1187857) (lf 1187857)) (lf 1712265) (lf 3162371) (lf 1062926485121916940)) (node (lf 33537050976269) (lf 14564352149) (lf 3342663) (lf 122606955561002)) (node (lf 12416508069) (lf 876645) (lf 7896071233846752313360) (lf 945864779774967878))) (node (node (node (lf 7305658333200028598407) (lf 90164517273636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 139101174472891) (lf 16980599003) (lf 14965833791)) (node (node (lf 1812111379) (lf 7969930286427460468786) (lf 1812111379) (lf 1812111379)) (lf 15906513099) (lf 3178773) (lf 122605479362580)) (node (lf 846764701413179532) (lf 9076798002144061472918) (lf 3277149) (lf 134155384815664)) (node (lf 1433647) (lf 7315742795) (lf 123155772080156) (lf 1098992666073096272))) (node (node (node (lf 10403029131) (lf 7674692301558441803812) (lf 10403029131) (lf 10403029131)) (lf 1564847) (lf 141304224719085) (lf 122604673859592)) (node (node (lf 10537312403) (lf 103360267583548) (lf 10537312403) (lf 10537312403)) (lf 8781650092566125297862) (lf 3326245) (lf 122606552907812)) (node (lf 1826959) (lf 1126021967331868826) (lf 3457393) (lf 936853738202202168)) (node (lf 102816619585683) (lf 16913375466) (lf 1835104) (lf 846751500763267080)))) (node (node (node (node (lf 80273610948740) (lf 9002749779680795328532) (lf 80273610948740) (lf 80273610948740)) (lf 9076653869361651826838) (lf 16443662547) (lf 7896071250339426730030)) (node (node (lf 5301739535) (lf 846770192460939306) (lf 5301739535) (lf 5301739535)) (lf 1468229558850871302) (lf 2056415) (lf 1004403881369075724)) (node (lf 6107144219) (lf 1522266157846519826) (lf 3547567) (lf 860288695038050342)) (node (lf 160535408844804) (lf 53332555800657) (lf 1179664) (lf 115455096930372))) (node (node (node (lf 11074117765) (lf 1098959680724041748) (lf 11074117765) (lf 11074117765)) (lf 138001260109979) (lf 16577880247) (lf 7896134310629814681664)) (node (node (lf 44533509398537) (lf 936852081955274800) (lf 44533509398537) (lf 44533509398537)) (lf 1486246157188972619) (lf 3350935) (lf 860285395295158292)) (node (lf 85837127663781805736280084) (lf 14497235092) (lf 3260747) (lf 105015708942384)) (node (lf 1515685) (lf 942187) (lf 8043744265628499492880) (lf 1062958370959122502))) (node (node (node (lf 9731907719) (lf 972867685371478052) (lf 9731907719) (lf 9731907719)) (lf 138551351550138) (lf 16846250203) (lf 860277697908342792)) (node (node (lf 10134659219) (lf 972878680487919672) (lf 10134659219) (lf 10134659219)) (lf 15839396042) (lf 3424537) (lf 1004393987374891044)) (node (lf 1319067) (lf 6510288983) (lf 3440993) (lf 105015306387506)) (node (lf 131403384971431) (lf 16846266603) (lf 8043744272225569259548) (lf 129749620613212))) (node (node (node (lf 11476885643) (lf 1062939679261229092) (lf 11476885643) (lf 11476885643)) (lf 11806208975238779568160) (lf 1153060609606975724) (lf 1004413776705437704)) (node (node (lf 712727) (lf 936859778536783940) (lf 712727) (lf 712727)) (lf 1712209) (lf 3309863) (lf 909832139095752740)) (node (lf 6509830173) (lf 53332555816989) (lf 3178869) (lf 1004421476508172344)) (node (lf 102266796662930) (lf 7449731119) (lf 113261912113206) (lf 7674674271766769500168))))) (node (node (node (node (node (lf 90117) (lf 738667307924226060) (lf 90117) (lf 90117)) (lf 31339772796967) (lf 7315529777) (lf 117660629778496)) (node (node (lf 1206973497100812292) (lf 972867685640241188) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1153027620231151800) (lf 1007711) (lf 1062972116733624328)) (node (node (lf 14429905047) (lf 1098992666072973380) (lf 14429905047) (lf 14429905047)) (lf 1712335) (lf 3162419) (lf 1004418176631062564)) (node (lf 6509830161) (lf 12839492374438441861148) (lf 3424633) (lf 122608163520572))) (node (node (node (lf 4630585349) (lf 828743699055116308) (lf 4630585349) (lf 4630585349)) (lf 466999) (lf 16846315699) (lf 117660629778496)) (node (node (lf 13892722831) (lf 828760191729549360) (lf 13892722831) (lf 13892722831)) (lf 14430036103) (lf 1958111) (lf 909804096918732812)) (node (lf 12550627475) (lf 16309215443) (lf 3293509) (lf 1062972118746890278)) (node (lf 1324114368627269638) (lf 12986944728738332016672) (lf 123154966773776) (lf 14966030404))) (node (node (node (lf 4765048839) (lf 9003074038853966594068) (lf 4765048839) (lf 4765048839)) (lf 9224227823600260169882) (lf 1693418338862694456) (lf 8043744299713359953998)) (node (node (lf 720655664502898824) (lf 129749620391984) (lf 720655664502898824) (lf 720655664502898824)) (lf 15772278987) (lf 3326217) (lf 81370236354580)) (node (lf 103914654638229) (lf 48934106587207) (lf 3162451) (lf 14965833776)) (node (lf 1342130966965346314) (lf 7315693637) (lf 119857237147676) (lf 111057050501194))) (node (node (node (lf 1187977) (lf 6936804524210208047140) (lf 1187977) (lf 1187977)) (lf 532543) (lf 68727329235005) (lf 122604673695752)) (node (node (lf 14161207443) (lf 7969930289725995352120) (lf 14161207443) (lf 14161207443)) (lf 44535523139655) (lf 3490079) (lf 860285396368900132)) (node (lf 1269911) (lf 15101272279) (lf 3162467) (lf 1004418177570586674)) (node (lf 1071961176664227982) (lf 16846250187) (lf 123156980039726) (lf 9002677715489687502856)))) (node (node (node (node (lf 1161938600137375748) (lf 828739301813977100) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 101717107957911) (lf 202317522141232) (lf 123159127523406)) (node (node (lf 10537246859) (lf 1098969576328527910) (lf 10537246859) (lf 10537246859)) (lf 21744091205) (lf 2105595) (lf 860277698176778252)) (node (node (lf 3825377289) (lf 7969939310119389642832) (lf 3825377289) (lf 3825377289)) (lf 14027448465) (lf 3359031) (lf 122606553104420)) (node (lf 15100813469) (lf 778327) (lf 3187075) (lf 122608834625604))) (node (node (node (lf 2483200005) (lf 828743699860488212) (lf 2483200005) (lf 2483200005)) (lf 1531963) (lf 1675407238955417700) (lf 119860592590926)) (node (node (lf 13892706439) (lf 972878680487821360) (lf 13892706439) (lf 13892706439)) (lf 1777863) (lf 17249050817) (lf 972854491702034444)) (node (lf 14698373275) (lf 16309182611) (lf 3227975) (lf 860288695306485802)) (node (lf 12282290311) (lf 1153045214564843680) (lf 123154966773776) (lf 134148203995204))) (node (node (node (lf 11208417415) (lf 801730896981262372) (lf 11208417415) (lf 11208417415)) (lf 68723570860061) (lf 8389615675) (lf 9298140911126400680014)) (node (node (lf 936836693155233928) (lf 972891874627551280) (lf 936836693155233928) (lf 936836693155233928)) (lf 15772246155) (lf 3326221) (lf 936830092729516052)) (node (lf 846764701413228692) (lf 9076798002144061571270) (lf 3391835) (lf 129755190755376)) (node (lf 128654538793098) (lf 6778560549) (lf 113260167282716) (lf 972891875097378896))) (node (node (node (lf 5033271307) (lf 7969822192339821985828) (lf 5033271307) (lf 5033271307)) (lf 1581247) (lf 139105067245805) (lf 1004403881100640264)) (node (node (lf 7748434236364146507923) (lf 8707836081472738623544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 114912858300615) (lf 3227941) (lf 860290893927120932)) (node (lf 1237135) (lf 104576584825608357357895706) (lf 3309933) (lf 122607895085112)) (node (lf 1466419) (lf 1941613) (lf 1687630) (lf 7674584199774221926408)))) (node (node (node (node (lf 1138823) (lf 738671705970737172) (lf 1138823) (lf 1138823)) (lf 7010591510958326464662) (lf 7718199347) (lf 102266258800686)) (node (node (lf 702640716170477700) (lf 7969930279830390702118) (lf 702640716170477700) (lf 702640716170477700)) (lf 1630279) (lf 2105535) (lf 105012756086796)) (node (lf 10330573028833030750228) (lf 15101206673) (lf 3473729) (lf 1098968476817285156)) (node (lf 1008911880453062800) (lf 1827031) (lf 3359103) (lf 114362027737156))) (node (node (node (lf 10000343173) (lf 8707691946493453205524) (lf 10000343173) (lf 10000343173)) (lf 138001394393267) (lf 974935) (lf 123159664394326)) (node (node (lf 26939175837705) (lf 103358656905264) (lf 26939175837705) (lf 26939175837705)) (lf 1777801) (lf 3187075) (lf 860277698713649172)) (node (lf 51129237020685) (lf 16443400341) (lf 3162443) (lf 936842187357421610)) (node (lf 1368229) (lf 942181) (lf 8265006115321614434320) (lf 972886377539240006))) (node (node (node (lf 1122313) (lf 891802890870849572) (lf 1122313) (lf 1122313)) (lf 139100906021021) (lf 16980598971) (lf 630578720997998600)) (node (node (lf 3422724115) (lf 846777889579302968) (lf 3422724115) (lf 3422724115)) (lf 14027415693) (lf 3277077) (lf 1062930883168428052)) (node (lf 778273) (lf 9076798001593970114710) (lf 3318163) (lf 860288695843356722)) (node (lf 26941189349415) (lf 7315742763) (lf 138548935098396) (lf 1099000918584492112))) (node (node (node (lf 11476770955) (lf 846766896073637924) (lf 11476770955) (lf 11476770955)) (lf 1581121) (lf 141304224719037) (lf 891787499385962504)) (node (node (lf 10537312389) (lf 1062952873400762428) (lf 10537312389) (lf 10537312389)) (lf 8191291231262545068174) (lf 3162407) (lf 891817740586237988)) (node (lf 8191210140627507527822) (lf 1126021967331803290) (lf 3482023) (lf 1004417078461595704)) (node (lf 133603213631667) (lf 1957999) (lf 2064508) (lf 74771354484744)))) (node (node (node (node (lf 1089541) (lf 6789149498030877360148) (lf 1089541) (lf 1089541)) (lf 9076653868811560468630) (lf 16443662515) (lf 105565330604086)) (node (node (lf 5301985295) (lf 1098971775351783466) (lf 5301985295) (lf 5301985295)) (lf 1468229559387742214) (lf 2056383) (lf 105012756250636)) (node (lf 10537361555) (lf 1522279351986053138) (lf 3178821) (lf 1004403883113906214)) (node (lf 160535408844804) (lf 53332555735073) (lf 100065222246416) (lf 122609640030276))) (node (node (node (lf 11074183301) (lf 9002902902068126203924) (lf 11074183301) (lf 11074183301)) (lf 7010609527555859234970) (lf 16577650871) (lf 8043708263219759530048)) (node (node (lf 82209907429036952849072140) (lf 1062952873400696880) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1486237360290619402) (lf 3178761) (lf 1004400583371014164)) (node (lf 85837127663781805736280076) (lf 134154915823764) (lf 3359055) (lf 122607894986800)) (node (lf 1351817) (lf 1594336947366314084) (lf 8265105194513416765456) (lf 1062972120894373958))) (node (node (node (lf 9731907719) (lf 90166127886372) (lf 9731907719) (lf 9731907719)) (lf 1135012671898730652) (lf 16846250171) (lf 1004392885984198664)) (node (node (lf 10403094675) (lf 1062950674377506872) (lf 10403094675) (lf 10403094675)) (lf 13960298636) (lf 3490073) (lf 860280998322323492)) (node (lf 1319063) (lf 729175) (lf 3473761) (lf 97862910771250)) (node (lf 131403384971407) (lf 15906726091) (lf 1425454) (lf 1099008066416705644))) (node (node (node (lf 13624500363) (lf 1098968476817063972) (lf 13624500363) (lf 13624500363)) (lf 11806208975238779502624) (lf 1153060609606975676) (lf 936823495659749384)) (node (node (lf 12282159251) (lf 945870276460675140) (lf 12282159251) (lf 12282159251)) (lf 6510223439) (lf 3326247) (lf 1004413778584485924)) (node (lf 270353) (lf 68725718605853) (lf 3277173) (lf 122607895281720)) (node (lf 133053390700723) (lf 16040943823) (lf 117659958689846) (lf 7969822176946659196936))))) (node (node (node (node (node (lf 155653) (lf 6789140486433576091660) (lf 155653) (lf 155653)) (lf 93696104730989123407855638) (lf 202317522370640) (lf 123158187999296)) (node (node (lf 1206980094371930122) (lf 8707836070477622345764) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 9445602264933595545760) (lf 974943) (lf 1098953083654496264)) (node (node (lf 963870385950048390) (lf 118753430536260) (lf 963870385950048390) (lf 963870385950048390)) (lf 15101206735) (lf 3195187) (lf 1004421475165995044)) (node (lf 6510092321) (lf 1826911) (lf 3449251) (lf 936852082962071612))) (node (node (node (lf 1409392645) (lf 81368424251412) (lf 1409392645) (lf 1409392645)) (lf 532537) (lf 16309182643) (lf 123158187999296)) (node (node (lf 11745222795) (lf 97861098684464) (lf 11745222795) (lf 11745222795)) (lf 117661570228358) (lf 1958079) (lf 936825694683004940)) (node (lf 14698111123) (lf 14430134419) (lf 3342661) (lf 1098969576328912934)) (node (lf 1324114369164140550) (lf 1153045214564909264) (lf 7895990169053459496976) (lf 129755190755396))) (node (node (node (lf 11208302727) (lf 747687701318516772) (lf 11208302727) (lf 11208302727)) (lf 1548349) (lf 206716105588792) (lf 8265105228598277226574)) (node (node (lf 7674566190327676371080) (lf 134148203774000) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 13893197963) (lf 3178765) (lf 122605479165972)) (node (lf 103914386137229) (lf 103367511432038939215151126) (lf 3277139) (lf 111063492804656)) (node (lf 129205167022219) (lf 7315693605) (lf 138548935098396) (lf 1062960569982378058))) (node (node (node (lf 1138699) (lf 828752495953510436) (lf 1138699) (lf 1138699)) (lf 516155) (lf 68726792364093) (lf 860285394489851912)) (node (node (lf 12013756563) (lf 8707800052675719594040) (lf 12013756563) (lf 12013756563)) (lf 44535523106831) (lf 3522847) (lf 1004400584444756004)) (node (lf 1269903) (lf 1843417) (lf 3309923) (lf 1004421476105519154)) (node (lf 4362477615) (lf 16846250155) (lf 1490998) (lf 738665108900970504)))) (node (node (node (node (lf 1106053) (lf 7674674273965792755724) (lf 1106053) (lf 1106053)) (lf 135802102669491) (lf 1990771) (lf 123159664394326)) (node (node (lf 9731940485) (lf 7969822193439333613606) (lf 9731940485) (lf 9731940485)) (lf 21743837188) (lf 2105591) (lf 738667311078342668)) (node (node (lf 5972860937) (lf 8707836094666878156880) (lf 5972860937) (lf 5972860937)) (lf 1843409) (lf 3506487) (lf 1062954526426628132)) (node (lf 12953329809) (lf 778319) (lf 3219847) (lf 111063492804676))) (node (node (node (lf 4630683653) (lf 7305739396888977145876) (lf 4630683653) (lf 4630683653)) (lf 33539064487979) (lf 16980549875) (lf 123159127523406)) (node (node (lf 13892968591) (lf 101161244229680) (lf 13892968591) (lf 13892968591)) (lf 1630345) (lf 17248821441) (lf 1004421473555382284)) (node (lf 1286173) (lf 1089990970954113170) (lf 3260743) (lf 1004403883382341674)) (node (lf 100617059360903) (lf 9445746397715736690848) (lf 7084387473004291375120) (lf 134155384815684))) (node (node (node (lf 13355901063) (lf 828752495148138532) (lf 13355901063) (lf 13355901063)) (lf 68723839311901) (lf 16980599027) (lf 8265123247394833252438)) (node (node (lf 936836693155217544) (lf 1098992666072973360) (lf 936836693155217544) (lf 936836693155217544)) (lf 129207314800843) (lf 3457297) (lf 972858889748545556)) (node (lf 846764701413228684) (lf 8191327264458147414166) (lf 3178845) (lf 134153237332016)) (node (lf 128655344099466) (lf 6912794663) (lf 117658213859356) (lf 114355585384528))) (node (node (node (lf 5033517067) (lf 8707691955289546227748) (lf 5033517067) (lf 5033517067)) (lf 1564859) (lf 139105067245757) (lf 105012487815176)) (node (node (lf 1220629) (lf 9002983986652628320312) (lf 1220629) (lf 1220629)) (lf 131405532717255) (lf 3260709) (lf 1004406082002976804)) (node (lf 1826967) (lf 1126021967331868874) (lf 3342701) (lf 1004411580903374904)) (node (lf 1378164161762451474) (lf 1639378441399517284) (lf 1753174) (lf 7969732104954111623176)))) (node (node (node (node (lf 1204359) (lf 6789140490831622602772) (lf 1204359) (lf 1204359)) (lf 9076653869361651925158) (lf 16577896691) (lf 105564793733166)) (node (node (lf 1171471) (lf 8707836071577133973542) (lf 1171471) (lf 1171471)) (lf 1468229559387799623) (lf 2056439) (lf 801717705861644300)) (node (lf 10330573028833030750216) (lf 1728595) (lf 3506497) (lf 1099000915631702052)) (node (lf 1351717) (lf 1827023) (lf 3383707) (lf 114355585286212))) (node (node (node (lf 11074084997) (lf 9002839851673342902292) (lf 11074084997) (lf 11074084997)) (lf 103916399583387) (lf 974903) (lf 138552827412566)) (node (node (lf 44531361882121) (lf 891816085010481200) (lf 44531361882121) (lf 44531361882121)) (lf 118761216065672) (lf 3219847) (lf 1004392886789505044)) (node (lf 51131384569877) (lf 16443449493) (lf 3195211) (lf 1099000916034355242)) (node (lf 1515687) (lf 876647) (lf 7896134284241535614992) (lf 1004421477447696454))) (node (node (node (lf 1140924423) (lf 909817289648767012) (lf 1140924423) (lf 1140924423)) (lf 139101174472861) (lf 16846315739) (lf 1004379691844468744)) (node (node (lf 5570207763) (lf 891813885987291192) (lf 5570207763) (lf 5570207763)) (lf 15906463885) (lf 3293461) (lf 1062972117538930708)) (node (lf 778267) (lf 1777753) (lf 3375457) (lf 1004403883919212594)) (node (lf 26941189316623) (lf 7181262891) (lf 7896134290838605381660) (lf 1062972121699680338))) (node (node (node (lf 13624254603) (lf 8707709969688055742500) (lf 13624254603) (lf 13624254603)) (lf 35738222010417) (lf 141304224653501) (lf 1004411577682149384)) (node (node (lf 85771907383428) (lf 7969930291925018607676) (lf 85771907383428) (lf 85771907383428)) (lf 8781650092566125297806) (lf 3211559) (lf 891802892548751396)) (node (lf 270365) (lf 9224371956382669815962) (lf 3506545) (lf 1004418177973239864)) (node (lf 133602945163411) (lf 909391) (lf 102266795671606) (lf 936823494652854280)))) (node (node (node (node (lf 872488965) (lf 9002758786880050085908) (lf 872488965) (lf 872488965)) (lf 1515577) (lf 16577880275) (lf 105565599039546)) (node (node (lf 9731956875) (lf 7969822195638356869162) (lf 9731956875) (lf 9731956875)) (lf 12027736550504854511622) (lf 2023663) (lf 76972189843468)) (node (lf 10537361547) (lf 1522279352254488594) (lf 3195205) (lf 122606687125542)) (node (lf 1351812) (lf 106389051217826615441096736) (lf 105562780467216) (lf 122610042732612))) (node (node (node (lf 1105927) (lf 9002920916466635718676) (lf 1105927) (lf 1105927)) (lf 9224227824150620029098) (lf 135805928128694) (lf 8265069192104676802624)) (node (node (lf 82209907429036952849072136) (lf 114354578554928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1486246156383641610) (lf 3211529) (lf 860288693830090772)) (node (lf 86322065875085) (lf 16376283284) (lf 3457359) (lf 105015977410608)) (node (lf 1515657) (lf 1990891) (lf 95667980976156) (lf 1099000917913403462))) (node (node (node (lf 1122439) (lf 1062939679261065252) (lf 1122439) (lf 1122439)) (lf 1135012671898730652) (lf 16846119099) (lf 1004393985495842824)) (node (node (lf 12013707411) (lf 1098979471933341752) (lf 12013707411) (lf 12013707411)) (lf 129756332376204) (lf 3391773) (lf 1004396186398179364)) (node (lf 1319055) (lf 794713) (lf 3490145) (lf 122607492431922)) (node (lf 855780147877691534) (lf 15906726059) (lf 100067235512366) (lf 6789032397843495747592))) (node (node (node (lf 7453250302387237781643) (lf 7674755351953225105444) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11806208975238511067168) (lf 1153060609606910140) (lf 1004418174752014344)) (node (node (lf 14429642899) (lf 972891874627551300) (lf 14429642899) (lf 14429642899)) (lf 5436465169) (lf 3162411) (lf 936853736860024868)) (node (lf 532513) (lf 68725987057693) (lf 3309941) (lf 1062972119954849848)) (node (lf 133053122240658) (lf 16040943791) (lf 123157516910646) (lf 936823494653018120))))) (node (node (node (node (node (lf 90119) (lf 828739301008605196) (lf 90119) (lf 90119)) (lf 93696104730989123407757334) (lf 202317522370608) (lf 117661569302606)) (node (node (lf 1206980094170578948) (lf 9003074047650059616292) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1153027620231151776) (lf 909407) (lf 1099000913752653832)) (node (node (lf 2214764553) (lf 1062968266563715140) (lf 2214764553) (lf 2214764553)) (lf 14027448465) (lf 3227955) (lf 105014367060004)) (node (lf 10805813393) (lf 794719) (lf 3506553) (lf 1062952873400983612))) (node (node (node (lf 2483134469) (lf 936830091722620948) (lf 2483134469) (lf 2483134469)) (lf 12953526455) (lf 9224480056519836713138) (lf 138551351017536)) (node (node (lf 13892706443) (lf 101159633616944) (lf 13892706443) (lf 13892706443)) (lf 14564335815) (lf 9445859000902036996286) (lf 945832893937762316)) (node (lf 12550627467) (lf 16309248211) (lf 3162439) (lf 1099000915765919782)) (node (lf 12282355879) (lf 1013431976446263456) (lf 100065222246416) (lf 129749620613188))) (node (node (node (lf 11208351879) (lf 765702099828031524) (lf 11208351879) (lf 11208351879)) (lf 35738222026781) (lf 206715971371064) (lf 9298122896727891165262)) (node (node (lf 936828446616682632) (lf 1098987168514752560) (lf 936828446616682632) (lf 936828446616682632)) (lf 15772377291) (lf 3195149) (lf 891794096455729172)) (node (lf 6936696433977169445004) (lf 103367511432038939215052822) (lf 3359063) (lf 115461539381296)) (node (lf 102266259726474) (lf 7852564549) (lf 102265050841116) (lf 1099000918181838922))) (node (node (node (lf 1812045835) (lf 7305739405685070168100) (lf 1812045835) (lf 1812045835)) (lf 516151) (lf 14020088513050675347516) (lf 1004400582565707784)) (node (node (lf 14161240211) (lf 9002947957855609290808) (lf 14161240211) (lf 14161240211)) (lf 100949364644900102929465358) (lf 3178789) (lf 860288694903832612)) (node (lf 1564827) (lf 51133398278219) (lf 3178861) (lf 860290895269298232)) (node (lf 3288719377) (lf 15772246187) (lf 1523770) (lf 6789140484234552836104)))) (node (node (node (node (lf 1138821) (lf 7969822179145682452492) (lf 1138821) (lf 1138821)) (lf 100617327796375) (lf 7852679251) (lf 138553095848026)) (node (node (lf 10537279629) (lf 936839987327434790) (lf 10537279629) (lf 10537279629)) (lf 178127595151364) (lf 2105583) (lf 1004392886252634124)) (node (node (lf 5973155861) (lf 9003074071839315427408) (lf 5973155861) (lf 5973155861)) (lf 1712273) (lf 3350935) (lf 1062972118612672548)) (node (lf 15100813457) (lf 1843423) (lf 3391869) (lf 111057050353732))) (node (node (node (lf 4630814725) (lf 7453313349478921994260) (lf 4630814725) (lf 4630814725)) (lf 103916399648939) (lf 16913441010) (lf 138552290541646)) (node (node (lf 7600842263877932630150) (lf 1062950674377408560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1777873) (lf 141304157438144) (lf 76972190040076)) (node (lf 15944730714125) (lf 16443449555) (lf 3293511) (lf 105014769516586)) (node (lf 100067236438150) (lf 843877) (lf 7600923328666862616592) (lf 936857580520210502))) (node (node (node (lf 13356032135) (lf 846766893926055972) (lf 13356032135) (lf 13356032135)) (lf 106115557187741) (lf 16980599019) (lf 9298140915524447191126)) (node (node (lf 1204243) (lf 936846584397201458) (lf 1204243) (lf 1204243)) (lf 1053962173398212746) (lf 3490065) (lf 81370236551188)) (node (lf 846763051944411276) (lf 9076798002144061571222) (lf 3244381) (lf 134148203995184)) (node (lf 1053944579064422538) (lf 1925227) (lf 119857237147676) (lf 1062963868517261392))) (node (node (node (lf 9597722763) (lf 9002839860469435924516) (lf 9597722763) (lf 9597722763)) (lf 1564855) (lf 139105067180221) (lf 74773166587912)) (node (node (lf 1243008891726479364) (lf 936852081955340348) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 113813078204559) (lf 3309861) (lf 105014366863396)) (node (lf 1564815) (lf 999919527894007962) (lf 3285391) (lf 1004413779926663224)) (node (lf 1378164162030886930) (lf 16980484331) (lf 1785946) (lf 828737101985349640)))) (node (node (node (node (lf 1204363) (lf 7969732111551181389844) (lf 1204363) (lf 1204363)) (lf 9076653869361651925142) (lf 16846332147) (lf 123156980039726)) (node (node (lf 3154255887) (lf 828755793683021866) (lf 3154255887) (lf 3154255887)) (lf 1468220762757849094) (lf 2056431) (lf 828739303625916428)) (node (lf 3959660571) (lf 1522279352254513235) (lf 3522881) (lf 1004400584578973734)) (node (lf 19596091396) (lf 1843297) (lf 95667175669776) (lf 122609505796164))) (node (node (node (lf 10000375941) (lf 936830091722784788) (lf 10000375941) (lf 10000375941)) (lf 102816351084699) (lf 16577880279) (lf 123159932829786)) (node (node (lf 44533509398541) (lf 909830483788398640) (lf 44533509398541) (lf 44533509398541)) (lf 1663051) (lf 3285391) (lf 105013292957716)) (node (lf 51131384569869) (lf 16376332498) (lf 3244363) (lf 105015306240048)) (node (lf 1368201) (lf 942183) (lf 8043708236831480463376) (lf 108858027245638))) (node (node (node (lf 1188959098322862084) (lf 936838887815643172) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 105565801365660) (lf 16846315707) (lf 860268901815189512)) (node (node (lf 5570453523) (lf 936849882932084792) (lf 5570453523) (lf 5570453523)) (lf 15906513037) (lf 3326229) (lf 1098983322371915796)) (node (lf 86441664369572614215221262) (lf 6510288983) (lf 3408225) (lf 860290894866645042)) (node (lf 91277957943850287122137102) (lf 16040960235) (lf 8043708243428550230044) (lf 1062968266563772504))) (node (node (node (lf 11476787339) (lf 936838887815807012) (lf 11476787339) (lf 11476787339)) (lf 11806208975238779568176) (lf 139104664527037) (lf 909801897895477256)) (node (node (lf 450583) (lf 936857579513495620) (lf 450583) (lf 450583)) (lf 8781650092566125265038) (lf 3260711) (lf 1004411579561197604)) (node (lf 4362346525) (lf 68725987057755) (lf 3539313) (lf 972882535221231672)) (node (lf 133603213598867) (lf 909359) (lf 105565330604086) (lf 828737102790721544)))) (node (node (node (node (lf 1409359877) (lf 6789167512429386874900) (lf 1409359877) (lf 1409359877)) (lf 4362543159) (lf 16577880243) (lf 138550948364346)) (node (node (lf 9731956871) (lf 936842186350690346) (lf 9731956871) (lf 9731956871)) (lf 14430101703) (lf 2023647) (lf 122604942295052)) (node (lf 12550643867) (lf 12470512453668972421138) (lf 3227973) (lf 936839988334166054)) (node (lf 1368103) (lf 12986944728738600517664) (lf 113259361976336) (lf 12818546756))) (node (node (node (lf 2617319431) (lf 9002947938064399990804) (lf 2617319431) (lf 2617319431)) (lf 9224227824150620029082) (lf 7852466233) (lf 8043744292016778559552)) (node (node (lf 114908697059469) (lf 118753161936944) (lf 114908697059469) (lf 114908697059469)) (lf 12175328519692063694858) (lf 3227913) (lf 1004403881905946644)) (node (lf 103914386186389) (lf 16376332436) (lf 3490127) (lf 12818350128)) (node (lf 101166211170440) (lf 1982698) (lf 1277980) (lf 936859779543466058))) (node (node (node (lf 9731907717) (lf 1098968476816900132) (lf 9731907717) (lf 9731907717)) (lf 138551150198940) (lf 2072701) (lf 1004396184519131144)) (node (node (lf 14161191059) (lf 7969885253729721565240) (lf 14161191059) (lf 14161191059)) (lf 15839346828) (lf 3490077) (lf 105014366699556)) (node (lf 1564833) (lf 15101272279) (lf 3514795) (lf 1004411580500721714)) (node (lf 1071961176664260774) (lf 16040943819) (lf 102266258800686) (lf 6051198663690790535176))) (node (node (node (lf 1155085) (lf 7748569349845961801764) (lf 1155085) (lf 1155085)) (lf 141300197728441) (lf 1139548161054703804) (lf 122604674056200)) (node (node (lf 12282159239) (lf 114355383959620) (lf 12282159239) (lf 12282159239)) (lf 6510223377) (lf 3244331) (lf 936838888822538276)) (node (lf 794657) (lf 1567320846489067610) (lf 3252619) (lf 1099000916973879352)) (node (lf 133053390676114) (lf 16040714415) (lf 105565599039546) (lf 8707836055084459556872))))))
set_option maxRecDepth 524288 in
private def p15636 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x276601d819c93af15741d149d58052021a4e9c24d04f50e861be83a093a30f740e449cf811e26aa2b1c5630a2126b604789ac875312a41d449cd831625da4e5c30f135515d62ba840889b30e8c26c8114939312a449949c783ba078c1fe81cc929f12a44a749c590ae270e1e589c1805e26fe145819b09e214924dec4a912c70c344b149bb88ba0dd22b8c06312c106460c8857093730c344d749b7813e032a4dac151048526ce4d78260936304ac1b949af86ca0eb24d6c2f91357018c06349a982420dca4bdc3eb05c125de1b283a686d704641bd844906d525364a683ec8753062c1d44965825611741b9496386ca0e924a7c1910751133e2678514926f02840f044dd89ba04ea2bbc5170aed24ce0c783a88aeb15d41d1493189b614522bac55d0ae924461ff81e08aaf158c2ab40bd921e133405e428984d60a223f7c18912b5165614f83508b2721441e3885e8b2303a421281fe8b1f09bc4b2458b84e21fba274c02109d115fe1ad89368af7088c49845738446258a1d4c38f0751075e13481d68ae30e3c4bb456f805a25ea2afc15f1265154e015893c84fb00b44a7426384c609f21d0c3870741081e13382068a7f098c488427984c609e213bc26304ed1466016828c86d70e241b542e7871a0b9a270c51909c1145e28c851682af157c0ab44df8abe137a287c55f0a7d133e2af84ce89b7157c26d44f18a1e13c2265c50f0995130e28784c28993154c26445658ae615c229ec5730a79158e2c8858e8a9716442a544898b2a12222a3c5950a8d14ee2ca853a8a17165428545518ade15ea2a7c56f0aa1150e2bf854e8a8315fc2a045378afe14da1ddc58b0775002e2c5800a89cb162c2a144898b2612221ddc5630775138e2b283ba82af138c0ab44e189ca055a258c4e102ad002e258800a868b0e2c1a2434787160d1a174c38d05d10e761c3839c934f06141cf499984da26624c7c26b131d0a260c88288932309b44c8490f8306243a4c0c3d5130125a62128968934b0f144a44959872225620efc27103bd0db61c8836c85e70e5417942f1872a0bc217bc39505ed08561378214843309bc10c421b84de086a121c26d048508f6136823c847709b411d435387260d4a1a8c39306a10d3e1c9834e842709bc109421784de085a491c26d12450d2e1c9834a869b0e4c1a6428384d60a0a142c26b05090a06135828086eb0e441ba437187220dc21b7c39106dd0dce1c88372874f0e3c1d343a5871e0e921d5c38f075525b60c4896c92770e4c49d494784de251a2c2c11309b315642c284d893470c3c06344d781de135c14845498abe15224d0c189050d267e26a857c933b013c152499b8152029400c439f870e0e7a1d4c36507512666229823c87470e1c1d149978ab2160e2c28582932b123424a847893270f9c1df423f84da08fa4c8c453047d263e25582848983154c26041d7812e075a120c26d0481263613684530481262e08f814c93130f9c03d81cc83c709c40f1498784d6062414047ef83be12b61fe83be851312b414447dd8fba1fbc05a88068fbb02dc05c87dc930b088c112861a930700ec07a498180da070a259c3c307a601a401484b28a47154c29144d58aa613524bfc039033925f623b842e92f704cc4bcc941129e135e292850f09ad25de2568311075525d6255847c92e7156c4b8c5730ae2102a4b7c4ad03220a1a4b6c25512d712ac143490f870e0bfc1d0428f87860a3a484c39507260a92281c18f12bd0eb625683ac819b162c28140c7819a057406343ad871e06441d6487b8146031243cc87907920f14484487990f20f0443d4903920624041e3890e92070f041e1890292d303a4196420584ce081228ec4bd0a392556131895492cf008c1474965803203ec0fa82168a03165428044dd8aae164426e496386ba24c2226c44f089a0efa4b0c18d12bf0284065495d87be10024adc26b05110bd61ca80ad05e9256622a832706e1255e28a855d8abe15724aac18504f9254e01b8481003125461c783a882a3109407481fc829f053c0ac81508acf0eec2b383ec929f034c077458d879a010c14d44e98332015c27484bd8b1a12f24a6c56909d5252e293851a8acf159c2c585629293009c0cd4945851e0fb428f85698afe15a227ec94509f912de25b857b085512ce0e184fd0966146c14849478876040c10b45338a6625162c5851a92871fec05988aa92830f1c49fc02d052124f61e4819a927710ec081834e927303bc27684d38ade134a49bc0f90866045449ac44509b6157c2c3493382ba056c0f1849d043124c613380f7086a081c222850b0b2a1602497c38f075924b624080f492570f441f64929877e100420b84a68903036c06c817285eb0ffc17a41e184e2078223fc47f09161202493c41103d913ee1ca82f4897312e427d452f8aa614ba492c58b0a65149e25985268a8b162c27e4529896a14d2284c3670686190a283c4b70a89141625b8508896b12d429444f589ea163428241dd84e20772279c58b09e513fe283857f09fd13362ad85730999040607e8101003103ee07f80fb00310a1e13582869247093c0c4828684f7098c13d405f81ba07f202cc05900be0062490c0dd123f106c0fe491d82b6058c0a6491b82ba05940a64919841208a248bc1f3035d2456249848b023e08fa489c047009605ca488c18504f1) (q (ReplayFast.packedGroup 6 0x24e6283870c8533010c1e682988f4b14cc147479f87860a2a258c583096112de25b85208f270ef4196478d878625123c0c391072a1dc603d83e7059d1c4606e841b03fd134e269870d8a420a322b1c0130125144e0f4851288cf158c233470787260e444b446fd845e095a37cc21b04511bce4cf842a8a270fd40c082fd04c625c428946ef83a6068a375c0df06591b9e1ad86328dc70f6c16d46c18086068a34dc939033513d621d8a1c894b035c0f784f5033509764e1825c834309744e1825d0cda0214137826b0eb21a6c36081a1040608a43b441a18056034c04284a5034113d606684e683431b8c273819b07660ebc0f684f503411b8e27980cd0de5129651584a4827705dc09d431d81ae0c7236dc3cb005e066218ec41306391ace1e5868b805e0a4232cc2490bd115ae221826309ab145c2c4425d84da0974375866d0dc61a2c51586db045a021413886590c25097633686e30dde1a2c136826b04ba28cc359425d8d16034c26a857d0ad61c44208825c8ad715ac136826b1456096436d845f08ee1c341e183ed87a60fb226ac4d504da09ac13e812d04ad09761e3802d04da09ac215845f0dce0972379c1a1076e07b2373c12d09ad134600584d08cdb03a4136826f140a07ec20d833c8cb3074c36f427584e209ac13a465789e6068a13ac2750c2913ae01f851c899309b41378a30898309b41378a04894b1cbc0e9873e88cb005c100444b8042066215ec22d146d087e29482bc810b112c0d981b7036a021410f86590dce042c359421f810a087c1e586c10896021410f8465079606dc085866c843f112c0d981b7010a129410f819a894b00ac4eb8656843f021422581b709de148c10f865700560a44336421f89de148c4b3844b010a087c232c1b50ee21da210fc10b0d81021622581b70366021410f83c908ca1bcc3364465843e008404283c9089609bc13881af007a066c27784eb0982148c2b4805712ce1cfc05980b90d361e4c16b82d30f4a1e343cf84611255087e042844b04de09c40d78013007a06dc0d9821f0dd61bbc32c83c7149a0a4429284c300ae02c4524814513dd087e32c86df0dde0f1c52682910a4a130c02b8a490172119437e4197843e1772042c4a5089609bc13881af002a00340da81b703661bbc336873f0042065c27784c90ed219b413580f5025a021434d81450f0209d42f440858166292c04244a5894a0f2c22581b3036e1bce52689be894b09bc2258271036606dc52681af007a196438884a5149216b65118056894b09bc22582710366248437181af002a003425286eb028a03d2252c44b036e06cc32c8a3d0de606d437386df149a09b4252816f02be09ac13a846505ee1bf406580b90b5a16bc11682e30db6290c37c446585a60b5c37c87070e1a0f441e184651289293601780230cb1292e034806b0e5e290c3c64a498dbe02cc345451d80460a4428e80568ee309bc13881b5036e19a40d986e7005e0f2c39c81af007a1af43b884ef03351dc62608057021a02e43bb82af0ee1291e059805693cf0ef421745c993ce1722522c0690105290e1368271039f0f9c03d81ce93af008400f86b28a1b275c2864a418a0e14b251fc4b709d916ee1ad835d0b7528f613782711477013c0d7408780d6021a51cc50d09b6044a043c4ef0992021a074c26d04de03a42128200946f000c00281c309fe07ba515c26d04e228aa51ac26d04e22742519c14504ad28c620d81fa945f091c2f3461f848e187a516c5510ba7104421545c980d2021a2e3c5c90b8e09242e94a2b80e6071a38cc41301ae0c6a225c26f04d608a44c2871888471544276425b88be04b412d434586b60d12132c2650896122220fc423083d11a62258468945300ac0cb4a27885a12b2173c15d09f5026e04d82e6944b023c0c3814c944714741464935886603e40bf893502252886095845d06e1027604e809f0031133e2678262943f078c4e3848f12450d1607c84330689254e03989529433018c50c44dd82f204641bc84dd073d039e11180e68c1f088c07b8435040d17162e1860f06f217122e1c37706fa170a50ec10306a504560bf8114943710cc22144d981ee03e42fd40e781ee1362071c0e701c605ca26cc17f06ba136250cc30f12c1285e163837293bf245c4ef4a15811e031a056c3ff015a0bda509c1430901283e0398a0e9423018c0654a0f87ba072a4eec25313b9283608f899094171144160836d05b20c9c504c3ef077d133626680ba940f0c841a749ff87fe27fa29ec53d0ab5281606e81f89407040c1a84a019336078a4ffc0ad03c5244617a8989122125de18683ac85930c344bb4129859204a41b949fd802a03d24fcc2c113f127ee26f813893f3122c24789f786e627d60b284fa93e7089c4ad848d091e27b20ebc3f7033e075a4f8c2b700fe0b724f7c037012527ae0d381df03ba12744f549ed834e078c4f5c16b043125660fd81f901ca2562488c0ad122127a604189e78996149243dc08f10f5155e2ab839e93cb059406549e385820d941d383a502b2122c1b949b18396071c1f389b0806b00d40ce413b84f604ec26f851493c3151c2aa83a2835b06b40f880188237046c08e801892d706344b549df841e07f24eec11f1319276e08d80f1029511f6246849508f915b6265856c87f310dc25342e787f20b9a20fc41f094d) (ReplayFast.packedGroup 6 0x28c0318a868abf28844d889b48a93152428a455b884e0cac00c41eb844607aa29fc3bd0801145e51785be89eb049c0e5431382d6032a133c497093a07cc08ac115043507ae0bf8a9b132e0d7453d411794f6179208ac1630485044e28b81eb0226045c1de8401031a0454051808f060e032208ac1eb04ce272424781eb031a2a3410e8113022e0ef4200849d09ea0c4c2f285f1014604540298a868a170c9c160836c84cf07ac247893304cd0c4e10286e684cf07ac2478a8d06260874103c55b0be1045e28b848f03d624cc29f81170be2123c0f5892312da0fcc1c3817f06ba26b41d185550bca17cc2c285e6822f14fc08b85f083ab00dc07a415787ae0fc208bc48f03d606341438a8d043a044c1c3817f06ba16fc2ad82510bca176c2f3826701ee10d408b8a6b14c210a422185870b02055c28581d5040d156e2df85f306ba05fc1be85e5157e0e7a29fc4f50a2f044c26d4503892e123c23d44f5891e0c4c0f544db8bd207942ed4313844e2a32102c29f157907ae0898a88830f0c4c03185028227044c2478962822715c4089860514be061c373860500c602841fe83bf092e127418780cb018e056c10285fd00c602840658159018e02240f54205834e086c2ad81f314c507ae21a80f7044a05f42bd8ac9033e16042c489c70a16145c0f58204830f044c2b8860514be018c05083fd077e12741b081870196056c26cc323069d061e08985710c0a0c3c52f411382fe15c41ff84f5130a157c26c86e70b420be417d86070c022aac2fc8053014229ec06585870b12061c2ae84db0a2e17044d38113026a14fa2d0c55f0dce05fc1d185590b0613d42b8898514f605fc56285fa8abf0ffc2b884f50abe02841fe849d077e0d84561455f8a96088c0bf8aab0a960d7417d8abf074513d60d38571093a13d44f58aad0abe076c37385a100c606fc4bf80c28b432aec2d044f5834e15c41fe8497093a087427a86e70b420284031855b0c060be406580c7077e05645318a8f158d180e10e85ed02fe2b122d0c17f07fe2aac17d860303d22b142d0460382fe0e8c2ac85830c0603e44f08a1b152a0c542148ab089eb069c1fe849d0206086c2f1893b055613d253ec97f018d178e21283be8ae317c453e83ff0ae227cc373817f074615642c185e30bc927ce11389f31597069c2af4a7d87fe29f42b8c2f91596182c17e85710b452b2e17c82fb05fe15c42cf4a7d8be22b2c24e8a7d07fe28641ae817f074615642aa85830a76178c2cd80990bf12b2e14984ad093a2af253ec22714f92b261108a7a958f07cc11f4ac3957a0c8c15482ad15860d3a562ca9b0ab2160c1ae843308892b0e0ad80ca8c0f05fc17d857f0c0d2b060808350957f15642c18a7a957b0d84191834a815f02bc0b9455780ee072a1cec17f01ee0e72234c55708d12aee11285e88b0b10d413240e781ce17921cec58507392ae6081821a952f2a5c4e34ab7844617f255ac52f0d81045607b811509b6161c53d4ab382b20dc2202c2fb02fe1012558c0ed06790d1e21983468a1b05fc307835d0a192abe04680fa8bc710d41118444880b10141d143b58c0a07942f1429d879a0a72034c069076a0702556c1030431195e32b84e6955718040f4859e8d830f343604aa982b60d420f5c1eb04f2091411f454b8bee07a42cd423181ca08c2288c54b0a212a9e090837280b3048c02c4aa58446169a551c12b04852a5e0528a96954309e426a8444846b059411a81dc824304ac090825e846308c40ff4a9f86420cda54ec17f15370d741d14563801a158a542c037150914be27c852f0b191fa605c851c803f007c3f44235846a01e44e34a99846a073254bc07303b92a562c283a2952702cc28e4a918b3207a42f44a8f8142156c0658a63045e056c37c4a8d831a256a545c0410a392a262ed81e70b312a1e18380ca950b051407a801701252a0e2f889e10bd92a0654081e703ca1672540c5e103d2165a53fc08f04c129f608181a7043129ee21a84448acb252c4b3455b81420772202c55b0aca101253cc1d9080129a60ac81650185249e0c380c281a7034c49344a5882612924efc04b13bd13360bc84cc85d3060c17449e186ae278250ec029052124ae1e1892a93c703fc53449d38876287243dc30710f505de0bb89d2874305e41d04259860a278a08fc25904c2047c1214a77878e0a42162c2c5014e0bca501c43b140529d6039806f03c129ce1908a7182420dc2537c18b074d29b60b1815b029129ae1eb83be809301240b94a698356086234dc0d30d35299e1ca80a302e529960be8112943b2874081832f06a113361bc839e87f70fec1df42e983ce025c17f84cd121d026604c82fd07ea0ba2531c07303992986247849708f121ee0c3887a850b06241424a5f83d2168a3e3c5610a2e255239ac7c70f021cd24f0c17f13c20d1252ec3430e31296e20c832c94b3106c217469b80561a6a2a3c5470b01295e4be847714ab0ef41f84a5387760f3c51e4a518e1604d43764a4f802e00440494a4d80020a424ebc393072a275a525c25308f52926211819a8cbb0e4c1ca8675133a1972521c07303951b9e1ae86e6947b0e441ca8075059d28de1b3876e9467037407a429985c60a62511c3dd0399275e36c899d0ded14ce2998290937f0e4c1c886ea933f0f741f8497186ce0c724a2c0dd03fd))) (q (q (ReplayFast.packedGroup 6 0x72403b81e289af00b426b450b8142078a26fc18f059113561ee8a6287f310ec55c430b86162b4a1b7c1a703c50ca61c983f8824b0494194836e892f00cc2a0413b82c608fa08cc11906f604ea243c1c700ee17021d1c1e707ee0e8c17f897283db035c0f6448385b6296c1704467892e08fa041c0b301051106233873f09061da40f2844088cb09c41358a8088830214136826f04e209ac2f085f70882080c0e481c70eb20ef423244838e7e120c515816f02be09c41358a81037a030a241c4830e7d121600b800f01e9120e220846784e2176a220c08503a61cba1bac02905190d4e1a9870b037619fc4ec86d106a61c2c0dc810b0ef50d4e4e187a285cf27a44b342cd8792292451742058cae06620a9c18d142104e65638353071a0b341c482f905ce0eb431d81390852120c0a983a714de0e940c785d7095216dc32581e9044a0934131820508cd0d4e17c82e702720d4c20b841915660e9a1a9c2f905ce0e9c0ac8455142e0efa018c031157d0b9e166838d070e182a166c2e7059a0be44fc42ef831a0a02173c2cd07120e2c1c382f905ce19341b0815485cf0d9416682ef091e0be456b82e6840b04e4214848502a6100c1024301831e0e9a177c2ef06020e2c1c4863086030b3409c8419091e123417c829f06010bbe09c8419059a123c24582f905820bc417784fa86030d4c17b42cd859a0a7c1668a8f15ae0b3409c82f906022b54178841907f50c0614f82cd86020e1c1c583890c9a0be428582c107f627d422a83bf059a0dca180c2f9132e0be41d28259159109e620b841914e1081613184d5088104e617c8ac706ea0e9409c8375040a2b1c17c848d140e056c1d34155891e12344aa413985f22b1c1ba83ad0602121c1c6815502a60e2c2dc863913f629bc1d386470baa063c112824d0b6a09e40f48515136a137c23081390bb303b419f45b986ea0964102437586ea2b1c19b437586ea081417c8455064e0fec1df82cd13ed16561c3838d07162a7c3224375871a0e1c1c58645040a2b1c54f436d858e0db2177c16505de0dd2102cac707120e2c17c82050b2a16e44fd864e8b730be45638205075a0e2c1c485950c7e0c042438153139a1764126874908c20e9c4da818f03d216e23a4c38b0b2a0e2410282f9158e0eb431f83a7031e16e40f487488b2b0be456382050b2a0a7c1c6838912c6192c4fdc4a90749258e1c682f906022b1c1028595053e0e24164818f0b6e27342eb83ad0c76121c0aa8153049a0cfc076822503d209e44da851508c227ea2cac2c902b60d442468962840b0e1c1c4838d0c920e2c3268ac705f22b3410282f702d6165424e843705e22b5e16183be95ab0bc4179849d06a705ac1a949bb825626ea563c36106ca2b1c1c6838907160e1c17c864d0c8a2b5424b83fb064e0aac1ba816505e52b561c5838706ca0e343228ac705f20aac178445588aa11641df4ac795aa0b041c58361071a2b1a56ac36115912b4e05182f695a310dc1df4003871a0e240014533805214cc3894acf871a0e2403683d5057d2b361c6838907160e1c326829f0c911536392854d0f552b261c4838b070e0d943264ac7870e0d9432240038a56149c29b851b0576000c1484ac386c60eb2389c38d07121c4a3d5c389070e1eaa55fc07500311eae230837e8e9f01bc03a84fa8e4b0e341c483d105711c4e03582ba8d0b0e241c580d506311536492854c86030c043d5454181be006225fc041052d0c0618089c30e250c060dd868500461d3c1808057007e06cc3924301871a0e1c25f854106011d3e05c874e83db104c0f6428389560a0a316c2ff05fa18b22b8c18d0ae10b9e17383a6957b123c17b4913922606ba51fca3f03352ac620f81fa8843108420e84a6955f105c20a84a6934f06044d382628a1711542854aad88b60f9c120477981e203cc4cd47778ef21ddc0b94aab88660d6c2224955853e16540b582f6868f03e41ad8346926324c413143a383060bfc1d146f3844a255213ec3c704fa10443794a5b87b60b3a267c33f14b60ce205dc4cf01752a860c58aa095530ef402f4aa1861a0e9a32cc5e70cb217ca54dc3d907e1277e07089de94f30f8453c489187d6224226cc43709b12a3e21b8abc94ef008c53b49a988a226a2506c43b155924d61298a0c86af0d5c49a4a0b8606282a1d5c18f075516062c0893a9517215c4e188bc950f058c1b84a7b86fe150e2a1851e8813098c2bb840894bf270c3f945938b260f241e588c4945f103c2154a1b8a460a3a40bc817021621aa4f2c3c70a3922461e188788a7b010401f8890813714f404d48bf879613aa320c35b0c81216645f89c310b1271e16082f2936b101c13dc57704f5088621a82210ad526460448aae89eb266427a8990818b056c0b580c4901b203405987f8834b010c0d249b186c216524d3c4d51435265e1b183a4830b06141d149458482251230ccaa9125d16c621a822115410a76021829c8b4b18642d885a48c33079c0f486188b6307942d84205893a08141fd492381be0cda303c5910e220ce2234c2a100a1049e1be846880b3049c02c409f813e0142301c3c309d517ee1e18a8a8b1f278c2c7431382b60c4a2fcc3c30a39156e24b849d0ab501c6038806f02e5170603c81728b4305644f2458986720cfc20c842e8b0b0cdc06f80f48b03040c2f1821a8ae3) (ReplayFast.packedGroup 6 0xe6a1f6c00b05aa1df41e1839b8fd21cea1c2c00b07260e441ca84cf002a0e14152876c870b002c3b586bf0a32146c29383930722133c00b8395070a0ac40db877309061c6c14c873b0ede0b54201877c870b002c0b4817102da05843e5877686d30d0c2bc8a410e310cae271870485cb023c54042bd806603d209ac22d057901363c982ce801706d40dc85d3055e013400587d080cb0f2c3f4404d826a174c157804d14ae0b62005c5d302c2013409a8335093205a43c0800b14b2279c1218a3d0292097a005c04d0ba604d40dc8335065e0aac157800b08ee270c3d484030e85002e1c883950db21ad437887030dee1c0401680d500860a3428d851f0a4e002c2b4829900ca1bec52d82cf0f021c3c4f386dd0786117c1f641358ba6013419783350372134c2e982af05560134197833506aa10a410e89c302c205a40a5838f070a0e441ca86510d8a1c743cd87830f161e5c09a85cb0ba2173c195844705ca0e6c1b484b089a71ad4378870314a2035401684d301dd174e0dc862d0ba61c12316c4e30ba70e3c1c986e68af30d0c2c6456793861e2a276c9c30f35138e4e1879c896f10b450444a393ce0fc2207c3dd08ee0fc21e8c391072a0aa448480130905032606483bb941210ba064c3bd085a0fc2026c17102c20f44026830f0192032c04482b300b6125c19b404d837a0eec02681b909460b5c20784b70082138c38a86f10d1e0f1c54944e389da0f244e087cd09d112de32d89c30ce1128e0dc840f07a205c425181e307760a4c15a8331009a12dc24881611502089c143805f140a0ef431c44b787a2013424c816d0922058424f821b084e08a414383bf150a1b8a1bbc3770bdd0f4619f82af096e0f421bbc5f106ee17ca25bc171067e0abc159816101960e3c1ca84118c5a1662207c5930dc227043a143d183721f4c3cb834b0e010eee0dc83bb0f7a1bdc1a5878a877706e415682a9121200f40cd83bb0de219c43cb83c90f9213a21ddc1b9078e0d2c1548701055a196c484803d0fd21b821a5c3c71381066e2768714809b0d2c026819b0f7901361a5804d03361e2a026c34b009a11843dd819b855225543ed404d89c60f2434585210aa20d2c0cd83bb07a20cf419b82ab00990f46383875f0d760aa43ed89bf10d60b821ddc3c90ba50d2e271819b0526103c2b383c906960134362833d0d161c1c25b84110d7501360b8816d093e0acc157804d05c20b6401b8075003203c406e821b0452054c4f742cd80420b321a5c7af081a0eec1e687230e3a00bc1a543bb879212dc34587a9085615e41dd83d107a61e443c08730896f0f2425b456789c613b64e187ac881f138c2b383cb081e1c9c02184ed05660abc34387d30fd21d42207c4e30336159c1e5802f0522146c23087230daa0f3427683310faa0abc20782e114a60b622b3c7ad08c21ea2276c1b909c61ebc20684ed1122118439387ad079a1a2c28d83bb07a20f4c39a44ed89c6270c3d444e3833606e438a86d90e1e1ad41e0891509da159c49884e30a460a2c37845678e2a1c3c23089150782159c37b82a912ab0aac17087af10d70ef451e456789da0f342b3419b837203b40cd87150db21c3c1e084ed10d6255437b83cd09c6148c4a086f092ab0aac19f486b881e1044435870292630f3437b87db85520b62276c3d107a61bec3c086dc8337066c1e283c90fb5066e01580ed067a1c1c4e0819b0f5a1ea43ae84ed08c228b248ac40d081e26fc381486b8e0e1b923e8c79713861c023e7c483001e06723e6c0b30d3d1f2e086810f0cd51f2605c87428f8f1d8c1a1875e8f7f03e432547af867e26fc19b463781ba16da1a5c3c708c212dc14740fd869603f41a6437b8ba20dec31b463984a20fc2244c9c311890cae07c80f7065501360b6817100a101260268048864f10b4193833680f701ec1f381ca886f02ac00c40bd85fe060c05e434b8696280c21b81fc889303dc325439f88920ddc2448555073d14be1af895102b6281a195c52f034903ae195841b01d514261c889d70e0a1bec380870305c614221b8c371090505e60b38638824f05e4093440b87ee102a2e0c2730b81046612681188f47114423c46d182461b42365c3c7143904e609c86ca8f2b04e43ca467b827219ea3c2c1390f991c7e09c871e8ec304e43b0473382721cca37fc1390dfd1a9609c86a48ef704e43e7476982721efa3acc1390f911d2609c87d08e7f04e43d7458f82721f2a202c4390b1d0fd61fa840488d302ac234472f814613ea252c1390f090af620982bd094915de15881be880f150c1454277880e15dc13b470b861a27ea0c5c18b05911b460f8824287cb08fc11d83e51485151e5558547068d189e12586268cff05f44988a64850b093c1424657892a11ea327c7c70309192e0bf8a948c8f12ac546463f81420dba31dc84d09fb270c45341ef882607ba205c1e50815070e03583d5038613f4359463982d2129a2eac86b1386236227fc4f3034907be06b822d03de13fc4c0431f87160e2418f45c18baa17020d2c3cd0349175e12785d684ab062412a898e8c3f058c0ad814a8baf24544d045d5849a171a2e0c61f0b8d0f5e1eb83d9094d02be03880ae8b0310ec2c045b9895a0efc1ee81e086770c9419d45b7828a075205bc029016d15061ee8540816f02dc52245b5911a074c44e45419446)) (q (ReplayFast.packedGroup 6 0xaa454744878026287c0064481855e0b8222bc39104350e564bf81be832b06541ca417382e606fa02dc05b136d0b3e16782d887270f1c1e58891110d090e12184570725116e0ca842e88ab0cfc19b80df03a9111e0ec81be83ef07dc00c441f892a107a04ec6d1013910860e183f0883f0fa41c843ed88ba2a8a1f3c3ef072105be0af816f01850f8e21e83d986c20cfa1ebc59106790f460f8809c817f030405f80ee876f01ec16c43a193c216aa1cdc39101e903f60a880fc87330f6422b83be86530ca41df41cd877a07321cac19b06790e4e22d83be86f70dec19e439188720efa1c7c3e301e90e162a081de82db0f741df414381ea090c0b8843c820b05b40a1813f02090dee138847507de066c1df437588de11d407a405980b209021b9c07307ca071a1b6c9d9029d0da60318a7c829705940ae814a859f01cc1f3898914420b3a082c10501dd0d9e01f805686a711c40ca41a3807e008c02b84bb098613cc29281a3075e259a1a6c53f14d50d2e06e801886871154166432b82020d3218dc08900310b760b881fc859b0f8c167429b88aa0dca041c01d0105026e04d83a0850b2a744ab86f28457264c1ee82dc84330c841b640478096011c07741ed88a6094423d410f80f203ba024c049021e04440868814821f1f9c08787de8093205c3f6400b801601220e2c00b156102be00580ae8387002c1eb41a58016121a038c00b00e1066e0058420832b002c55741738016244a0b8c00b083d05b60058a1282d3002c4a940e38016038a0b0c00b125104be005848081eb002c25340ef801605ca069c00b027a24b2066c0d1025e03ba005c00b06a502de0598596801b00344fe407d806628ca005c07d05660334338807d01ea0cd43d683310f36002c3b5816d0922058424f80b7059a0c6c37840b7816e0334338804100fa03d419a87ad071e0e4423180d30f0627640a286f10d3e0f2415784e9016a1e5a069c5c306f5033603e82b3138601f407a8335019a276438a40cd938605a403e80f5066202dc1e380d303661c0c32d804112ce147428d8521019a15441118a2f03da118c37286ed055e1c0431b80b50d1d034e4e180f501a6276436c40d3878e270c0b480b701a6196c4b3851b044613fa0b4c0f5001627644e186e881eb03d4362807d00161dac159810b0ce103d606989c30d6a002c374807d0566042c32d40d380fa0abc1c8839512fe1f3a05bc07d0556002c3b680d3066a1b24155810b016d034e03e82ab01ea1bdc3c5800b0eda1ef44ec833d0d921c1c4a0875f0a36033411180d281eb01f41558566816f0acc33a407d801605b41c9849f072a02dc03e80f502d22674156821902e20654199836703360694359851b019a070c33e8667035a19720e1c111065506b610181ec832b05a41e882ad016e06544bf819b87321c120cac169055a02dc0ca819b069606961c2879c82e30e4c1c883ec82d301f43c580b70016270c1b386f681eb01f405b83930722133c00a89090d92043c3da407d80fa1c1c24f800b02da085c05b800b0922058414d407d816e002c1b3832b073613b41cd8339066e02dc0d2800b06ce0da40b6849f06ea085c20d83bf0e2208ac1498343036e0ad4187807d0f020b4c16881110ce21a0c32f84b30ca901f6115807d006e0b7c1ee81110ce219e432f81c30ca901f60b6800b093e085c06e8491072603d4142807d035a1694088866280fb05c40b481c5011601f21cdc339066e02dc0d2800b06ce0da40b6849f06ea085c20d83bf01ba0e4c1ca8399008a0ac40198019059614221ccc1110cb50dd619c8337016e0694005836706d224840db83750e061bc4372865b14ba008c49c437589da0dd41c2c1110ce10dd6359851b09ca2974088866686d3002c0b6849f04321c8436c871d12421acc38b851b09ca29721b3c16d0922058424f831b8366086414dc95b1309069619b83390526002c0b6849f033e0864490829b0b1a0c6c2bc87c70f36080c0d284f90a461acc1ba870312fe1aa218dc339066e002c24f816d033e0864490879d0eca080c18d828b09fe146a18dc79d06720f2c4ec870485370cdc19c85270a360a6c3ce86b306ea1c144bf86ac8537149c28d852d0a0e002c24f816d033e0864490829305361f1c3ae876305160a341d9800506350a6e29884b90406069205bc00b02e205b40b081690eee0e6c14d875506ce1c6c05b83690ee902de00583670e360e6c1c2876b066626fc3bf83bd078e0a2c28d85250a4e132c1cc877305321dbc3c08a3d0e5a1a6405b873a8733002c3b5838506661dfc1e3828b0a3613cc1cd83670e36010c158866b0d8214740f3873a86cf002c14d875502da0e6c1c2876b02d205c40b08777036e19ac011828d0a36149427284f114ba1dd4199877f036624f4374429b87360a4c1c2800b0ed605a40b8816d02c21ddc1c9849f072225a406e83370eea2484388841b0686086411581b3077e1ba4359851b0a4e13941cc82b10cd6010414d83b7062e0d9c3b7878105a60b44396869909661df21ccc00b02d205c40b681610eee0e3c1c98391056a1dcc02280330732006432682cb146d0e6e1c2800b02da0e4c24f8391072a1db44ce821907361d541f6c96912420cda1cdc00b0ed61db41e882ad0cd60aa43b98909007a0fb43b78023051a146c272838512e21dd4199877f078e) (ReplayFast.packedGroup 6 0x13c128846f12da12ac113826b08be024c10e81b5055606e41f783bf081a0f8c48882c503da2a241ab849d00360cc4310401b8b260cf40a882ed0472006c5454357832a03b41ab43e387c60e14089843687c72a2421b437581260dd452a81b5133e162c1f88a9b0372013c32883e308422a2415a829f086f1044545437586c2013c328842106e90d162088344884329541358227087a10821bac4a3086d024e04984b706e90ca61f7832888f7044c540827101e90dd6186837501260abc19f833713b211ea1bac375150209c40898093009e15041144375812625b44a78375055e0cdc173847b88aa0c8c50444558dce21621bac093009e12ac113826b02260dd41578337033610f41f78ad081272954217830d012612bc21bc3f1133e2a6c1f1c04f0452195408f409394aa024c02782d1061a06d44cf8a9b0b162a9c54483770471024e027827f044e09ac52a89d900db0f8c210401b886e0b54049806d09da006c51f44378b5604cc31343718b5e0bfc21b43578bda0d5c2f842ed85da2144412869b11490bb64e1837110bd004e16d848305da004a0e1c1c3077d049e2f985f10b7e049c2f343e1833615d21cfc2af067d0dc64e1837110250db61c3838b071a191202fc16700bd0a0e1b2833e83b70f840ed414384da050a078c0a9090d034e1c4839e80bf0564069404f80be013c173804f012325fc1b6404f81e2017c22a80f10506017c027826b0121013e045804f045209bc048c08b01220cfc31e800b00c20ad2027c33f0c7a172403082b5009e06fa078c28305b60f6c02f80f104d60cdc1df83f106fa11ea078c28305b60f6c02f80f113f60fc20f6c9d103da267a23dc4ab03350a0e23d805f05f20c3419f80ed07420a0a224c2a906a10a0e141821d044e17c422485e48507261c14180a709f1147e42c8489087e18ea23dc30d01e10146154805087430d742f8437d8a06055a1acca550b7107be15981be80bf0d9402f411b8236053202fc05f01e212ac226847a8357104426940f195220e84142405f8a3e017c2ab40a78be616fc1be85f080bf06ac52a851f13b20fac2a48037027a022c0a085d7014e09ac113805f01160b5401b82d70662002c265841103dd029e10e8229152209bc07d860501de03b41b080f106b2029c20845d7828204f401b8a35141e1814113805f0bad181611480fb0ef203ba2ebc5d71445172607980f1003106ae28f81ab0aaf1524109ca4f03a906ae28f854905ae00dc09e82d5011629544ec80f10032267c27d841109a606ac4c38984835703ec0d589e3042612544a24549855e145a28fc361067a0c541d08a828a2f0b6c27ac3db07e10e862cc82ff0be10d161a2817b074112c61ee84f513a107ee2d181e90c0903960fe81fb01ca2632234c5170bd1076e0ed8556868b0cf419f831506aa0d8423486250c66098c2a4834488d3193c4f08622850b17c414285e88813246c48e84b102990d663738359081205f40c186248813102430a851f0c4903fe2e486ca80bb01740d580ff08d10e661cc82408cab09bc10681c289f7029c1fd84fa8657037c1954233841a08cc07a42e382ba24ba06dc0db05c5194613f84ae8b57204c4e188248b530cdc31e832c86b316ac1ac85a88017050400545af8b5e16ca31ec923067d18e6220862d93861b7a1d0c3a10b5107764cd81dc85cf0cfc19b80df130508ee00382e681b700dc0ea8a3301b608ea313c80313862022310ca05084d171e4f38457045117064cd81e08473216c4e188c082f3082c106823902f203ba2d7c2fb05fe16ba171c5c105c6171a30bc92102a20ce221bc2fd0c79029e05384368813193c20486168973123432b41ef8b8612e44e181ee847303bc11c85188c3b03ec10d45c390e2270c47743478a920d1a29fc873138623c2204c3f70811120e16d82ed0905048e09181fb0a7e0712091c2410246059429f85c28b9300a42e441ef913e233c47c81ef11f50a8e15181fc8c1f089431041eb8be207ac2f2410f80ee043a2ffc07113dd174e1f6807b137517464a1880e8b3b167432785a2801703c409e800b0031173e21683be8b8703840fe45a590c6270c4694597880203d22c6ca5f0fc90c6e046831a8af31f7440688a88aeb10f407a4569804600b43f04567808227922a0c3e706e9147e1fb85748a3303840ff44cb87f60bc220fc49d083d038607084ca80db231c445889b00da2322073c0e70be1142648f841b0547039407082a303f513fe23b828287bf270c415438f87be0e3a15ec33701be0af227cc9051386220a244c48910bd133e47e89c31101116625681e286e30dc4425435986b21efa1b8c02d12f1033601280cc8433116410c41ed895607b2030c06100ba0062173c02305cd0d0e1a18370858f0b1c26744ed90a62154422885700da211a115c3bd0455138e07d8216873709bc1cd44d390d2270c46b44cb81ca03ba171c6270c390406080834e81c70ce407184ce808b067c04280450b42011a125c5f305c617a2093c24b024d12e6430887f10fa21240f788708967213c4e188b287ab092c2ff42e3849a16fa16eca030dcd08f644c88b9111222d403688b68247090409182dd047903164c880c48027004c15242a384da03ba10fc2a3003101b61ea806d05c6087c14c44b180a2046a253c391042d127e07b8a390c1d126603c8a988923)))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc31c81b90e7206ec1018661032202d42d340d5888209b413580e909921d1c3a680d5078e2504290855109ae096c5174109888218b435b81b902121ce213dc69312fe068210fc9d90c7207de24981f702de09ac250849b08f505be031816e832309bc138826b0c22064430d41c1879e07020bfc21f05c104c6098873c81fb0f1407e406f814601ba02fc16500bd05a60fb8168824b0d7c092409382fe024a133ca590b8d002e01b800a84cb088c24f425d900a270c40540d1933e034401e423f922e0efa068c063133e034420783dd146a0efc1a9841b0962272c4bf844681a3267c207896b07ba06d41df89cb08361054044808d0c3a08a2066c0a108b1019606884d10199010e11f87e300ca206402188410372044441a40438556010c4218839055e20fc1e1883b047e1f8c0118967008214942618264849f0104274423f80ca06ec40c4065938620e2021c6d7008620fc15782b1047d010e021881d036e06cc0da87e3103220d4414811110820aac41d883900820192021c839049e20ec021825d0976139c13387e303761b6c40c42678046099602b80b9105109761e680430a4e13cc14c86c1107a074403d88210dde20a2127c6d7055a0aac11fc7e31082044441a805b001d084e3b8807305b502ae05582128317013c23f40ab8316092a037c1f702ba05ac03780ab0b9217fa0fbc44100fe25fc12e41ed845a184a0edc2f103b60bca038c9c30fce219c2b3886e807b018c18780c7061e018c127848f08ea28541f784a90956124c24583bf00b629f40468089080a168416a872f037e00f45078a23035207dc11f403d8b4202c449b898d035e00f413283b5130a134c2d281ed00e109962c9858d09d21474428424f80c60c3c063808d142a24cc0bc824b86c2090a0bcc585067d05c60b88178848717c404d85ec847b0f242254239817213a210fc2df06061dc210dc06b125615b44ea41c586060b8202ecac100ba087a0a4ca6309320522069c5430521021e55d863a804f009c0438948813705fc04d8ac505f20bfc17d85990bd6028c219835d02fe15fc2a3844500a60a4c2c3887b138e15742df84cd0bdd026e55d809b05fe0bec2cc85710bd5026e55d82230bca27cc2ed83f704d20874219834106ba05fc1cb8387153a2a0c2aa8315074616640c682810c8e17cc13280d30bce17bc12789bb0b7e0adc04d82c10bd505e60bc82a282a30544510895882ab07140aa4207915a208c40388a7114615bc45841e582fa0d6c21982250ad507360768429050505561b18309053e055417182f6838b0c2414f848f093a0d8c30c419b806e00cc4d14197871e165a0c8c1e504f6102a0a1c1e5032d049e1e483cb11b90496190852f12a2125455940db81ea08340e2407185f6180202dc05b037206d418780c70b420c4c01b8089011e01c41f5800d03aa28cc31e8355028606441f282ab09be036c4b5812681b7283c04782d503aa049401b8a330452086c1f380db047a0ed42e2853e832301c418780c700b6023c0ea863d06aa0b54092807f048a066c0bd41438142142c2ad845880e30c3c063808f00b6168410e807108fe050c1138191040d050e0dc8037011e28cc0da814306e611fc06d809e80e3016c18780c7011e075406f803714660c4c2d081b5039a06344b08a6700e2097c2e982430ee20b620e6c08f04c208a44ca8208833727244d941438142142c2338a96820324744c581a480db1e3442e405b80b601b44e581b50372087404782d706fa16842858a0f09be0e64080822712d6081a080c3d70202027e26d84b280db272c02d84df011e06d410e806d044e25ac047820680db11fc058824b00da044c28584da80db22ec45988890c061fc202dc9cb013e01b413f830f06261684046808902860fbc187818d00b6066a0a1c30f00e101b604f827f044e050c52a806c8287272c04f8227011e097c2b8808904fe0c3c4b085a105b201ec4ae833d07b205440a183ed0599027e0da81cd061e272c1898089011a023c130833f07de11d4155809f03370cf42f183bf0ab6066a0e6c9cb067e29fc187808f011a02240da82ab0626027c53082d90a162b4c03d81cd091608a412b86d1003108d607d82288413264410d41f9933e0e620fac47508de0ca20f9c209054501e6105807901dd01c60c6827f00e2299c0e682d883db07942de82470bbd07363d182cd08f1070e1e2894d134905ee2f885ef09ba16fa09ac1f90022067208ac39310f10406125899908d101e603c8237039a146207ec3d30269024e0be817b0b65017600b83250201006e50180fc801f06f400784a3085a0eec007c093001e006c02789fb075a29bc130401b86ca003a009c11306de2a02007c01b001e0dd419f804f066e11d4049844d036a0ad41148a8504720fe41f7839b077e0c9c009401b86ea024c007844d056a09ac11384ab12da013c19f8337150a0034242801b06460d240e1401b87c20a945058482801f006c1148375009e11bc23a809306c20aac0da81b9022a0cc4542800f015a017416283ef0b92072c1cd83bf04ce095a007c46f08ea0fbc1f382db07360efc1a68427046a07cc0fa83431312003c0ee411586ea11d4237822903da164c049821d067a0c5411c82ed068a04b405682c504ae0fbc1f381cb022908e632a85e283db044c540839b07ba077a00dc36106ea) (ReplayFast.packedGroup 6 0xab4003c001000619cc158873e8007043400186c30006034c19987950f3207d429c850701ae04dc3ad400381a6000c1998139061a00043638acd000608ec18181388007000c00086c7055204e2001c0030d66146c272892501a6001401b838d07120e2c003875906320c5c06b8009019e0ee4206876100be16dc15f83bf0e222ab43b4400780060004359851b0a422494272854f000e0aa43d84007871a0e241c58319062e002406783b9081a0afc00280d307120e1c0ea842f025a117c1c1824e80070014001897f0dfd000e00089d905521bd2000c1f7000207d429a84b50285000600281f705a6080400085270a36001c2958537071a0e2400183b10571001e3cf87c4800300140fb82d3071a0e241c581ed052e0a540038001075e0a4428d892505760ac433b41f784021e543bd83c303ee0a2c28d8527047206dc38f4201800a0e341c4838b05ae0b543ca876904020ec41d782b90a520a52100c38d07120e2c0018233052e001c15d41f78f2a19ec1e1856503d907d600282d705a607dc3d3414384061e52002c201000a0e341c381f4824b0494246814284030c34002413781a61c44490838d07120e2c1c38333066a288449d864d060a190a002c21f027208040698389071625ec3bd8005094a276419986ff0eb21acc28d84e5062e10344be40058f0a080410f8139000a0e241c381370702153c29086b30435087e002820100520e241c3878502660e042a7870c8287122c0a142018f2a0014154878904021e52101c1ed040508061008203856219ba100c01d008207b429884c3148e1d02002c69d000a1a8410f86a704060d5410086890d4a034c1c68389071608b434686b30a362494272831d062e0c6434a83b900121c4430b82bf144224ec35182eb0c8508b6002822d0d41001612385270a3614b428382010d12034c1c4838b06661a9c18b8319076600141484247847207b434881b70ca508b610182ad0372194c088869681af104c06b831e8407080c355421f84021a2419980d28407034c10083350d11080635282af0d561a94158810d0ca507de392878e81a7080c12e80230492096c123821f03ee0b4c06987d9045a1f0a069c201078e0a44290854f03ee0e241c380d306fe118c5428786848f080c12e80230492087c100826b021a093413682d3054e091a136c1f704021edc06987b884d707dc10086cf01a61b4a101c21f040607dc135820084bb087c10181f704020974135c69d0f4e1e842a682d30f1d0976135821f03ee09743ec826f0d9e2764384802f04d909be0fb87d9043e00b4136c22d049d097610f81f704ba0ac4340425d84020f1c12e426b84020f1c10181f70d621abc12ec4070f55096e10f838d070e0c44183860a849f0b4c3e140d3878e034a126c1ed12962502124c201078e080c0fb86b10d5e034e06987aa848f07dc3eb86cd0f8200b4116c7a50e49087e10081f70ef61e143ca87ab0a9e148410f420383ee0804101877b0f0a1184116879484770c841b64239871a0e2c14e4203855e0e341c48387061a0c0c2ca864883ef0804101823903ee0f1c35285330ed20f6c3c2822d08be0fc211cc203071a0e2c3ca869d05620aa4337878900820a5c295853705a21c4c3c74233871a0e2c29a8925096a146c5268296845b0e241c38a7b0d95080e100820305ae0b5439987690f2a2b3c492851b043f250435981390437276437f420385ae283c1c6838905aa0bd4304896509a908063a481f7871a0e1c18681f58606182a0f6c38d071612fa0e7c1cf0af218ec12e818103da270c46d840311ad07b6432886d078608ec2fc41db808208e20e7c2a90c7609740c080b3039e219443385fb10d9073e4e188db11aa0f1412741818fee270c3f340bb830202ea0e4c063061e28520e3c97f1395070e1e2894d0331043e08981e11501009e013810e832f009c0cb41a5804e07d2080c0270201036e01380da80f3009c03c4171804e05c20b9c02702e5068601382328017009c0054123804e048a0cac0270a31038601380e08323009c1c740e3804e038a0b7c0270329059e013845a820b009c08240bf804e02fa0b0c02706a5011e0138046815f009c057415f804e06920a3c02702c104be013812e81eb009c07a40ef804e03ba0a1ca0706422a1a098c4ad126d042643a89c311e5041e00881f109c503a6056807b03b5016e013805a81ab00dc170405185620142042c4350885009e0fb80e901aa1104042826d04de09c439e8729039e1d144e88a2b0392071c3a58693079e0ef400b83c304021cdc08382030e7209b413581b90dbe009c0e1824d07a9041e136826f04d617d42fb82470492086a074c0e9020e03a406a815f02ce09c413581a100fe051c2df8131021103a622080e903ee18b2098c16f150103a606a81f709820214136826f0e7a1cdc0dc822d01d21ce2084c1310d6d041e0dc80d5010a09bc138810703a619b408487670eae080c3084109810a074c136827104ea07b43a941078d6e1ce40dd810b0cc103a610185f481ab087c06a810901d2041a084c1a100fe041e0b7846481d306e406a821f048a28ac33681bb020e1af407486b8820f041c08580e90cc9041e1358271010a09bc395866903a6043408385dd0b621782074c26b04e202141378203028617da06ac21f0d6e0914042826f04f601fc0b7810901aa)) (q (ReplayFast.packedGroup 6 0x6cc02b880100b200d43f0882b008620c4168882f00d6020c26384bd016600a41b3881a80b320ac41980571002010c41882b105521f8402c882c80af20ac02b883300d206ec2b4808880af010c16b8830808720ac049897f006a1f8440080b50366206c02b84eb078e010a049c3df102902460b083be806b20ac01a80699386205202bc1bb0fc206cc40d882300ae02444194057807e25fc400801d0166015c25d854509e601a440f899f02da044c0b040698dde074c034409183761f840d9881b007e208c4158569051e14942618057016625fc400408992fe205436d8a1b09dd021e4a382a480fb034449b407b80b606fa03cc0c1011a0224097801880df028c050814680db22144e1890680c30a6c3754059816617ea00dc037140606bc53a832b00310046008841b089e0efa008c011031e092c004896b00220564187841b1232033400d8009076e0904303401b80220564004841b08e211ac068824114d6036a008c0090836018400d847108d603440088123041a195420080f48037106c004801b0a120654105845301de08dc02c800500360384284820b01de29a40ea80cb0836065409582a913a60abc071401b88360594004801b131a164438880e513920ce415589d30485006e20d8061001225ac03d82290036023416f4061819a02840f9401b8416057c1e8807880230fec0518170801301b430b806d001209443034009800a004420d823108e611dc23686fd001225fc00d8061026200e41fd806f037e257410780bf05b101be030820b017e0242004c00504ae07c437e806d08ee01bc4ec8009072210ec163841e8013106c23b800880df004423b841b00c2002601c8a2707f60022030c20d042206fa008c01108ee018c00d806d0c0e185c002846d03e2018403e833905be0b2c094858112d1004623b806300da006c30b801105bd01b60368087083608c40378093132202fa049c08700de25fc0498039041a08440f7409388e611b423b841b07f612b424e8091832e0b62043c08700df01bc23b82e0810f01bc518825302a211cc23b824500fe006c1d5835502f501be187806d88ee120400dc06f003500c60188851118600840e140318046270c036401b800a006c527856300620b62008c47304220042018c031083607f423980870422069c0c8823e810f08bc239841b0b160e541df81a105862572037c41b000a006c52781fd0ac60944117897f04620b4c20f8039144e0fec186806f010e15da037c9df00dd021e105806f832602ba00dc0050836293c0ff4005800a006c23b8091003607244b680cf012601bc007808680df02940678005003611dc0e4896d0752052c16b82e500de10da052c005003611dc06980a5015217240a540d3819e024c0028a2703c1033e0e48005003611dc48d80d3019e25b406b8087821e021a06bc3e70451034e002842d000a006c235847114d603d2067c0050036033c20d816c819f006c002847708d611c425880cf144e03d2067c41502d9024e002801b09aa0f7449a841b077d017e1ae864080030004270403988e611b407a401b819e001421681c912da0ea404984291576006c2f482630a2a15742878039030a1674110856b03ca17f4218860d0206274c4d882930132182a01cc2f908222b5c16c401b87520e82008c1910b9d00264ae82de800f26140e740058036001c00880d307ae006c0e4800712da2a04002859300110046002801b000e07244b6812d08fe094c54080110b22017a008c01b0679001600d8007000a07244b6845f025a004401c847f04a604d45408985114e22c4411827d114500e6003801b01a60044002896d007225fc09a8985040d00e600381c912da2a02008c01b000e00e400880d393ba094c507814e8023006c01c800512fe06745368011067a16444a38217094e10e41ed80d28073006c002847f132a094c4bf803881a726a4196403994da0f5c10b401b93b225b40e48005000e2a040434007800a001c2478a6107fa140c1ff8039003627ac56581a71312288c0a489a913b215dc109401b800e123c01c800502260ffc53081c912da0ea406b898501a6044c16b801b0aed035e00381d90a06091453083eb000a044c1ff83f312da04b44c288b1112e035c45482d7114e03fc40340d7839225b41d4827706e1034e20888a88037276409a8206800f006c003403988a6292a00dc00513da069c4ca84b904a60e12003c01b000e094c01c814505be26243bc81e0807325b44c2801b000e094c00281c908be04b454888af1162208c45383c1127e09f429288a309e204d42a9884c8037001c1bd800704a60e140d481a50ef20412003c1c90315001601c8253000e1644002833c800f006c00280cf025a001c02f40cf839225b4548405f822a0bb201cc00708fd006e003847f04a626540d8800512da00e4536801a8073001c23f8253132a00144b6803900be022c11a405f8362006e19e85910df1001602f800708fe094c00281c912da0ea416f82e1131227641148a61036a077c54088590dce0aa400d83f880bf001c0028480801304b417640078392003a002c14508fd000e10c8ad08003000400180050552163a002c2ab00030004002800712fe1bd2003c00100061ecc06980070002000c3d9878901a61acc28d84e50d0a0cd43634007865e1ec2001c0070012000c154867a8013) (ReplayFast.packedGroup 6 0x10540de81b900a22a3c1a782a9062625dc016800a80a300d44bb86e6803700c4007801a80630024018842f13ce098420a827f00a20c3c037815280a300c421784170012098413f841501ea044c01a8977037a06e4028801d056a104414f845480a300c421784170012098413f841501ea044c01a897703720aa402c4031885a00d40de81b90e16117c0078029005a0c3c018403793861faa018c3a100da100c26740298b1a00c41e783be80170e8442c4009806e0024002827f02ce044c0dc803512ee10bc0078051001600a402cca8f08a90146002842f08320142004c005085e106401a8339006e0014004842f04f2105c007800b000a05fc08f4037806e06d4002826700ba247201bc005085e1064113818913b6014448f803680a300d419c40378312276c002842f08320a1c247848d036a06e40de803512ee003c079800b1402053448e891b124e046c2048101023a01641508051082200da02ec00b0c3d00de46888a11216243447a80fd110100d61b2824a8023004452c402b8ffa042c41b400d801e0174251833f00560a044ec805d005e2a1400681b70aee145a015c02b001a062415e805d094500ae064833e801b00bc02e800d056a032427a815714aa267c02782db067e18f44ec8637028a00dc27d85c1037e158c0438a3a801b01742c4802f001a0324027400d80ba0b4452a89d9037e03241548337005605640ae818900c20d64501800d035d00ae02e82d113b2032419b82a914aa256c246805f02c6059409f82310056085c1ac80350b51017e0308351140605ac1ac817280bb25dc1f784ff0956256c0ad83bf000a0cfc0bc82e709b2001c22a405782fa0d1c1314047808e05da025c3bd07b6132a01ec04b13dd003e007802f805e295c02b402f807a015c251801112d608a401e8063061e0fbc062802e80af00f4031805a807b015c01e84b700af0c3c02b805d139e097a02ec05702ae018c54d807d061e0da406885a1018e023c0468261031a054c04e817280af018c18780570b4207e202bc15700fa0c3c1b482ef0cb2027a024c3ef08f900e65138038808f14441b5402f836a115a005c08b0016050409e80470b91002e02582d3005e015c0058227028a25dc0a0828705ae122c247804900e6017407885c880bb01cc0a2813d06e62aa40e5405980ba1b9a024c3e90dce12441df400b80ae0164114808b0092012c17c802f027a050401b807f043a002c07d802d140603bc2dd805f012a02ea02cc02f1541015e4ec802f10b201240178aa1005b00b4544404b80ae06f402540578116002a025c02f056901260a2813d144900be04780aa8047008c01787e48013002452c4017802e041a01dc35f024900ce033806480570abc2244013861a0072003c02b03362a0401d8033000e069c00981bf02ba0b2401640078056066c07985bf02ea00ec01980ed0452152c0df819f04ca15cc1aa800703f501060168a80800f00cc01d802b006e010c003402b809200ac019803b037e069c020402b806600ec02481bf033e0a240154049808226e4016404183362a22016c015152217c400a81b513fe104410e822706ba2a742ac8583022d00ae2f285730be1006e2e7844f12e9005650c81130c7e08a403181130c7e261428581a9126e01f40c3830f018e29d404680190036031c15580150616037c167401b8742006a00fc15d1579007600f87f51516007446581b9022222a200fc1bb1515007615987f5003e233419a8827003a06e4545401f803e00ac42b86db1179007e00f89d9104d00ae277852305661fd453b88bc803f0acc45e801f0372271200fc7f5003b042c454401b8baa006c0dd87fa803717544bf85d50036238c46c880f016a007c47581b3111a13ac0d188ab078e16d408988ed133e0f74048401b803e23ac407801d00a6174445581b305a223a4470801b00d616fc0408005098a267c1f88545113a16d40e0401f87d6007c46f802985520b8200fc04100a617442fc88d8803704cc4ec8028802b00a40d981b7002a007c42687e710ca006c15582af10ce134c02080b90b59006e0d98015036e012200ac02b002a06bc0db81b3003613f40c089c3005a015c15582af0142168446a84d301d6076c2dc804a80af00540d981af005a0aac1578365015a06aa025c3c511b500b64e181b3036e0604014810d11b100ae0db81b3005618f415784d30c7600b405c8180805b01c43fb886511aa049c0ed402b833e00540d981af055618ec2ea802d030e00aa016c33b0dcd00ae2f2857b15220a241d0401b836606dc01581b5003600a42ea810d030100ae15982af03660aac0da815b005603a41898a790bd6166428982fd0bd222a44ad8289151212344f681ea80570aac0da816b062618ec089810f05ee0a240d5401b805606dc0d980d9009606d40b5815b00ae00dc0b4801900360c4c269810f0512044c3a784108037015c016802b0366012c0da815b05521754164811300361b9a02bc02d036e06cc0da816b02b6030c0e7804300ae0e842e840578086168c1ae85d4805b00ac0db81b3009606d40b5815b033e0d5415582af005a02ac0e7857902260fac17b859f0af60fd42cd85a30512004a016c0cb00f2030a015c1b3036a18ea00fc02d0056007a021c30d06021c2c550897714aa0984217804e806b097c090845d0252157a014c8230126))) (q (q (ReplayFast.packedGroup 5 0x36006811913e2011a010c62b02aa0d6c318401d85f2273200bc5f105fe0022008c22500ad003e0128032801b002c1b280068017010c003c0070016003422f83ef0192003c1df840d0566164c0088023051a14842a889c30856217a008c59310a223143f9842b084608f2007c00d07de003c003800b0b26117c1df840d10b21224215857d0a460a2c21f88a680170324006801713b20f6423a800b022605bc23780f507ce10f2005c00b003a27641cf400b93b225fc00683ef0192003c19e83bf0366109420e8215040e002c17f8ab6801b0044003c00704860d840064011804e0044157801c8023009c17c801105560082013c4a3001e0cfc4ec851e8043012c1f8400184d2025c000401f8be20ba42ed4005800a2a2200bc005009d004600284108017001455240098b3200160048021038e0014031830f002206343238a8d018e26b400f800b008a123418d801704bd00861778011957600bc0e380050022270c43684030c75004600288db0806229a002c0050013018c0044005800a00841878027022200d42674005805e0c3c0028021016206cc0138111002217e401a890c80430c3c03180c712fe0c3c4348021078a0f2447280c911cd0086031830f0ff221a4010819909de148c18786b30009009e187800500c6071c01b401985b20b8403a833f0c7a0cdc06a801905420132008c03f0a7a0aac44940098012016a005c5a112be05ca003c0111521001600281b511ae06dc3fe8035022223f2002c01d0226223c0028877003e009c0e881df03c605740b580a900ee001c0078009037a240c3fe82e1007e008401e8205106e0f3447b82ab021a23f2003c1d110ee223c00e88d7037e0ab447b86c109ee13cc28284e7145220dc003800b092e233c0d688fa804f00740028a89003f018c03d8009037d00160dd802912fe007c408822b12020fc400285bf11fe04cc01340298ffa223c00e8113113e077c0e9897f003a20444d580b6803f06ec3fe81b312fe204400f802793b220da00fc0ed00a6007c01588d6803f0074059888f007e06e443b83c509d1006e1d2801f074d005604b81e70179004600a84da801703741a5802703b90026004830d001200d401881b512de0e9c1d2815b0952099a004c009001e00d40dc81b5037a216401680b10016100c3ff8907110a22fc44a400b806a00240dc8859005a0c3c2674009801606d40dc8229037a00c401a80090052279c024801b002208244e54029836a00c41df85cf082e106c09d82668037003c1de89e708be1c2c02080288013002c0dc822900620024007803508d212cc08484030b860aa418682dc801700d400d842f0832) (ReplayFast.packedGroup 3 0x39c4f985da800700342f485f100160e841218a9d0ab2160c001821d044e179407b808506c2192c21485d88007000c00685e904aa0ddc539848b0fdd000e00685e90be2001c2df80a706f217bc2288975000e00342f484ab0f4600242f883a104860e8c00185da801b09cc00481e900160a12001c0030071002e0048017004600344de82fd05f2096401381e9003a0d94005801b038a0a4c00c807f0852008400885cd023218d2010c2250042269c318402785f200964d785e88047003417e862905f226bc2f4860f03d20d6c0f280f9039a19fa006c9bd05fa0be40aa862f15860d8c2f48a6f03d2172c006803b0c55)) (q (ReplayFast.packedGroup 2 0x4a000c00b0be20024001890f0aaa14ec04d80050bca14340cf800103a22ad44ff80990bd5000600580030be200142f2822307420e7407b8009000e015448785610306176c00f800f000100162f880090486000c48785550a0200342f489f3044e28342ed800503ad001e2f88009000600342f4800b002a) (ReplayFast.packedGroup 0 0x41868001004a0024000800b03d2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15636 : (runProg 6 (evenMask 217) (s15636,get4 s15636 0) p15636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h76 h86 h88 h90 h100 h102 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u12 := (R (R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86) u90 90)
  have u84 := (R (R (R (R (R Z5194 u20 20) u22 22) u26 26) u86 86) u90 90)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u56 := (R (R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90) u120 120)
  have u60 := (R (R (R (R (R Z5338 u22 22) u26 26) u86 86) u90 90) u124 124)
  have u64 := (R u63 (R u60 (R u56 Z3269 56) 60) 63)
  have good : Claims4 f s15636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6889,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1287 u81 81),(R (R Z2855 u115 115) u120 120),(R (R Z5365 u22 22) u86 86)⟩,⟨⟨(R Z268 u22 22),Z7273,(R Z268 u22 22),(R Z268 u22 22)⟩,(R Z1653 u88 88),(R Z3229 u110 110),Z6023⟩,⟨⟨(R u79 Z556 79),(R Z7752 u98 98),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z2052 u36 36) u38 38),Z3536,Z6208⟩,⟨(R u15 Z766 15),(R (R Z2370 u38 38) u42 42),Z3858,(R Z6494 u98 98)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7081,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u60 Z1401 60),(R u113 Z2955 113),(R (R Z5534 u26 26) u90 90)⟩,⟨⟨(R u79 Z334 79),Z7469,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u100 Z1798 100),(R u127 Z3259 127),Z6067⟩,⟨(R u79 Z648 79),(R u106 Z2110 106),Z3637,Z6272⟩,⟨(R (R Z939 u17 17) u20 20),(R Z2478 u64 64),(R (R Z4793 u22 22) u86 86),(R (R Z6555 u98 98) u110 110)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7166,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1497,(R (R u60 (R Z3093 u52 52) 60) u64 64),Z5739⟩,⟨⟨Z394,(R (R (R Z7527 u88 88) u98 98) u110 110),Z394,Z394⟩,(R u102 Z1899 102),Z3357,(R Z6130 u98 98)⟩,⟨Z708,Z2189,Z3691,(R (R Z6363 u88 88) u98 98)⟩,⟨(R (R Z1046 u17 17) u22 22),(R u49 Z2546 49),(R (R Z5080 u22 22) u86 86),Z6611⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z7220,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R (R Z1552 u86 86) u90 90),Z3194,(R Z5974 u88 88)⟩,⟨⟨(R u65 Z446 65),Z7662,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R u102 (R Z1976 u98 98) 102) u110 110),Z3463,(R Z6180 u88 88)⟩,⟨(R u79 Z746 79),(R u106 (R u100 Z2270 100) 106),Z3764,Z6423⟩,⟨(R Z1179 u88 88),(R u113 Z2739 113),(R (R Z5316 u22 22) u86 86),Z6736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6949 u88 88) u98 98),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1369,(R (R u56 Z2883 56) u64 64),(R (R Z5392 u22 22) u86 86)⟩,⟨⟨(R u102 Z277 102),(R Z7309 u88 88),(R u102 Z277 102),(R u102 Z277 102)⟩,(R Z1657 u88 88),(R (R u63 Z3247 63) u64 64),Z6031⟩,⟨⟨(R u12 Z577 12),(R Z7768 u98 98),(R u12 Z577 12),(R u12 Z577 12)⟩,(R u100 Z2061 100),Z3559,(R Z6219 u110 110)⟩,⟨(R u79 Z787 79),(R u63 (R u15 Z2417 15) 63),Z3864,(R Z6535 u98 98)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7094 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1443 u76 76) u90 90) u124 124),Z2965,(R (R Z5560 u26 26) u90 90)⟩,⟨⟨(R u79 Z343 79),(R Z7505 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u116 (R u100 Z1850 100) 116),(R u127 Z3293 127),Z6080⟩,⟨(R u79 Z659 79),(R u106 Z2116 106),Z3644,(R Z6294 u88 88)⟩,⟨(R u84 Z949 84),(R Z2503 u110 110),(R (R Z4820 u26 26) u90 90),(R Z6564 u98 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7195,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1504,(R u63 Z3127 63),Z5828⟩,⟨⟨(R Z403 u88 88),(R Z7545 u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,(R u102 Z1906 102),Z3378,Z6136⟩,⟨(R Z719 u110 110),Z2229,Z3722,(R (R Z6387 u88 88) u110 110)⟩,⟨(R (R Z1071 u81 81) u86 86),(R u49 Z2550 49),(R (R Z5104 u26 26) u90 90),Z6631⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7231,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u63 (R u15 Z1573 15) 63),(R Z3201 u64 64),Z5982⟩,⟨⟨(R u65 Z452 65),(R Z7678 u110 110),(R u65 Z452 65),(R u65 Z452 65)⟩,Z2002,Z3489,Z6188⟩,⟨(R u79 Z750 79),Z2302,Z3813,(R Z6454 u98 98)⟩,⟨(R u56 Z1202 56),Z2750,(R (R (R (R Z5329 u22 22) u26 26) u86 86) u90 90),(R Z6754 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6994 u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1382,(R u49 Z2921 49),(R (R Z5418 u26 26) u90 90)⟩,⟨⟨(R u102 Z291 102),Z7363,(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R (R Z1737 u33 33) u38 38) u42 42),(R u127 Z3251 127),Z6039⟩,⟨(R u12 Z585 12),(R u102 Z2071 102),Z3615,Z6230⟩,⟨(R u79 Z794 79),(R u127 (R u79 Z2443 79) 127),Z3875,(R Z6540 u98 98)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7111,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1479,Z3018,(R (R Z5572 u26 26) u90 90)⟩,⟨⟨Z353,(R Z7511 u88 88),Z353,Z353⟩,(R u116 (R u100 Z1863 100) 116),Z3317,Z6095⟩,⟨Z688,(R u106 Z2166 106),Z3651,(R Z6312 u98 98)⟩,⟨(R u84 Z998 84),(R u49 Z2510 49),Z4853,Z6579⟩⟩,⟨⟨⟨Z139,(R (R Z7205 u88 88) u98 98),Z139,Z139⟩,Z1530,(R u127 Z3153 127),(R Z5914 u98 98)⟩,⟨⟨(R u1 Z411 1),Z7613,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u102 Z1953 102),Z3412,(R Z6156 u110 110)⟩,⟨(R Z723 u110 110),Z2240,Z3746,(R Z6400 u88 88)⟩,⟨Z1129,(R u49 Z2706 49),(R (R Z5111 u26 26) u90 90),Z6651⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7241,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u127 (R u79 Z1599 79) 127),Z3214,(R Z5992 u98 98)⟩,⟨⟨(R u106 Z492 106),(R (R Z7693 u98 98) u110 110),(R u106 Z492 106),(R u106 Z492 106)⟩,Z2024,Z3496,(R Z6196 u98 98)⟩,⟨(R u79 Z755 79),(R Z2344 u110 110),Z3829,Z6466⟩,⟨Z1273,(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R (R Z5336 u22 22) u26 26) u86 86) u90 90),(R Z6795 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z7052,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1392,(R u113 Z2946 113),Z5458⟩,⟨⟨(R u15 Z309 15),(R Z7400 u88 88),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1788 u33 33) u36 36),(R u127 Z3255 127),Z6056⟩,⟨(R u15 Z622 15),(R (R Z2105 u33 33) u42 42),Z3620,Z6246⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z2465,(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90),(R Z6547 u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7136 u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1492,(R u127 Z3057 127),Z5726⟩,⟨⟨Z372,(R Z7515 u88 88),Z372,Z372⟩,(R (R Z1892 u33 33) u38 38),Z3328,Z6118⟩,⟨Z694,(R (R u106 (R Z2184 u98 98) 106) u110 110),Z3666,(R Z6354 u88 88)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u49 Z2518 49),Z4889,Z6595⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z7210 u88 88),(R u84 Z173 84),(R u84 Z173 84)⟩,(R (R Z1548 u86 86) u90 90),(R u127 Z3164 127),Z5962⟩,⟨⟨(R u65 Z434 65),(R Z7647 u98 98),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u102 (R Z1971 u98 98) 102) u110 110),Z3434,Z6172⟩,⟨(R u79 Z742 79),(R u12 Z2249 12),Z3760,(R Z6410 u98 98)⟩,⟨Z1168,(R u113 Z2731 113),Z5178,(R Z6695 u110 110)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7255 u98 98),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1629 u64 64),(R Z3224 u110 110),Z6000⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z7741 u98 98),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,Z2030,Z3505,Z6202⟩,⟨(R u15 Z762 15),Z2352,Z3842,Z6476⟩,⟨(R (R Z1282 u81 81) u90 90),(R u63 Z2826 63),(R (R Z5344 u22 22) u86 86),Z6822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6903 u88 88),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1343,(R u56 Z2875 56),(R (R Z5367 u22 22) u86 86)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z7283 u110 110),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,(R Z1654 u88 88),(R u63 Z3239 63),Z6024⟩,⟨⟨(R u79 Z557 79),(R Z7753 u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u102 (R u100 Z2057 100) 102),Z3553,Z6212⟩,⟨(R u15 Z767 15),(R Z2371 u42 42),Z3860,(R Z6496 u98 98)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7083 u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u60 (R u12 Z1404 12) 60),(R u113 Z2956 113),(R (R Z5536 u26 26) u90 90)⟩,⟨⟨(R u79 Z335 79),(R Z7489 u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u100 Z1800 100),(R u127 Z3260 127),Z6071⟩,⟨(R u79 Z656 79),(R u106 Z2112 106),Z3639,Z6288⟩,⟨(R (R Z940 u17 17) u20 20),(R Z2479 u64 64),(R (R Z4795 u22 22) u86 86),(R (R Z6556 u98 98) u110 110)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7172,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1499,(R (R u60 Z3094 60) u64 64),Z5823⟩,⟨⟨(R Z400 u88 88),(R (R Z7529 u88 88) u98 98),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u102 Z1900 102),Z3359,(R Z6131 u98 98)⟩,⟨Z709,Z2191,Z3697,(R (R Z6364 u88 88) u98 98)⟩,⟨(R (R Z1048 u17 17) u22 22),(R u49 Z2547 49),(R (R Z5083 u22 22) u86 86),(R Z6615 u110 110)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z7227,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u63 (R u15 Z1563 15) 63),Z3196,(R Z5976 u88 88)⟩,⟨⟨(R u65 Z447 65),Z7668,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1978,Z3465,Z6182⟩,⟨(R u79 Z747 79),(R u100 Z2273 100),Z3765,Z6428⟩,⟨(R Z1180 u88 88),(R u113 Z2743 113),(R (R Z5323 u22 22) u86 86),Z6747⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6972 u98 98),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1370,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R Z5393 u22 22) u86 86)⟩,⟨⟨(R u102 Z282 102),(R Z7319 u88 88),(R u102 Z282 102),(R u102 Z282 102)⟩,(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R u127 Z3248 127),Z6034⟩,⟨⟨(R u12 Z579 12),Z7818,(R u12 Z579 12),(R u12 Z579 12)⟩,(R u100 Z2063 100),Z3572,(R Z6220 u110 110)⟩,⟨(R u79 Z788 79),(R u63 (R u15 Z2420 15) 63),Z3866,(R Z6536 u98 98)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7108 u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1447,(R (R Z2990 u26 26) u42 42),(R (R Z5561 u26 26) u90 90)⟩,⟨⟨(R u79 Z344 79),(R Z7507 u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u116 (R u100 Z1852 100) 116),(R u127 Z3294 127),Z6083⟩,⟨(R u79 Z660 79),(R u106 Z2119 106),Z3645,Z6302⟩,⟨(R u84 Z951 84),(R Z2504 u110 110),(R (R Z4822 u26 26) u90 90),(R Z6567 u98 98)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7202 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1510,(R u63 Z3128 63),Z5831⟩,⟨⟨(R Z404 u88 88),(R Z7547 u88 88),(R Z404 u88 88),(R Z404 u88 88)⟩,(R u102 Z1907 102),Z3380,Z6143⟩,⟨(R Z720 u110 110),Z2236,Z3735,(R Z6394 u88 88)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u49 Z2551 49),(R (R Z5107 u26 26) u90 90),Z6635⟩⟩,⟨⟨⟨(R u1 Z201 1),Z7233,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u127 (R u79 Z1589 79) 127),Z3208,Z5984⟩,⟨⟨Z455,Z7680,Z455,Z455⟩,Z2004,Z3491,Z6190⟩,⟨(R u79 Z751 79),Z2319,Z3816,(R Z6456 u98 98)⟩,⟨Z1235,Z2753,(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90),Z6757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7039 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1388,(R u49 Z2932 49),(R (R Z5419 u26 26) u90 90)⟩,⟨⟨(R Z294 u86 86),Z7378,(R Z294 u86 86),(R Z294 u86 86)⟩,Z1765,(R u127 Z3252 127),(R Z6046 u88 88)⟩,⟨(R u12 Z588 12),(R u100 Z2074 100),Z3617,Z6231⟩,⟨(R Z810 u76 76),(R u127 (R u79 Z2446 79) 127),Z3880,(R Z6542 u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7116,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1480,(R u63 (R u60 Z3024 60) 63),(R (R Z5573 u26 26) u90 90)⟩,⟨⟨Z365,(R (R Z7512 u88 88) u98 98),Z365,Z365⟩,(R u116 (R u100 Z1864 100) 116),Z3318,Z6102⟩,⟨Z689,(R u106 Z2172 106),Z3661,Z6323⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u49 Z2511 49),Z4855,Z6583⟩⟩,⟨⟨⟨Z141,(R Z7206 u88 88),Z141,Z141⟩,Z1536,(R u127 Z3154 127),Z5955⟩,⟨⟨(R u1 Z414 1),(R Z7633 u98 98),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u102 Z1954 102),Z3417,Z6163⟩,⟨(R u15 Z730 15),Z2241,Z3756,Z6402⟩,⟨Z1130,(R u49 Z2707 49),(R (R Z5114 u26 26) u90 90),Z6652⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7244 u110 110),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1606,Z3216,Z5995⟩,⟨⟨(R u106 Z503 106),(R Z7695 u98 98),(R u106 Z503 106),(R u106 Z503 106)⟩,Z2025,Z3498,Z6198⟩,⟨(R u79 Z757 79),(R Z2345 u110 110),Z3830,Z6468⟩,⟨Z1274,Z2806,(R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90),(R (R Z6796 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z35,Z7056,Z35,Z35⟩,Z1393,(R u113 Z2947 113),(R (R Z5510 u26 26) u90 90)⟩,⟨⟨(R u15 Z320 15),(R Z7410 u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1789 u33 33) u36 36),(R u127 Z3256 127),(R Z6062 u98 98)⟩,⟨(R u79 Z645 79),(R (R Z2107 u33 33) u42 42),Z3632,Z6248⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z2469,(R (R Z4786 u22 22) u86 86),(R Z6548 u98 98)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7144,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1494,(R u127 Z3063 127),Z5727⟩,⟨⟨Z377,(R Z7520 u88 88),Z377,Z377⟩,(R (R Z1893 u33 33) u38 38),Z3351,Z6120⟩,⟨Z695,(R u106 (R Z2186 u98 98) 106),Z3680,(R Z6356 u88 88)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z4890,Z6596⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z7211 u88 88) u110 110),(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1549 u90 90),(R u127 Z3165 127),Z5964⟩,⟨⟨(R u65 Z437 65),(R Z7650 u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u102 (R Z1972 u98 98) 102) u110 110),Z3437,Z6174⟩,⟨(R u79 Z743 79),(R u60 (R u12 Z2252 12) 60),Z3761,(R Z6411 u98 98)⟩,⟨Z1171,(R u113 Z2732 113),(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90),Z6712⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7256 u98 98),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1630 u64 64),(R Z3226 u110 110),Z6003⟩,⟨⟨(R u79 Z550 79),(R Z7748 u98 98),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u56 Z2038 56),Z3506,Z6204⟩,⟨(R u15 (R u12 Z763 12) 15),Z2358,Z3847,(R Z6480 u110 110)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u127 Z2846 127),(R (R Z5346 u22 22) u86 86),Z6824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6905,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1364,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z5369 u22 22) u86 86)⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z7285,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,Z1655,(R u63 Z3242 63),Z6027⟩,⟨⟨(R Z562 u76 76),(R (R Z7759 u98 98) u110 110),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u102 Z2058 102),Z3555,Z6216⟩,⟨(R u15 Z768 15),Z2401,Z3861,Z6507⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7085 u88 88) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u60 (R u12 Z1413 12) 60),(R u113 Z2958 113),(R (R Z5538 u26 26) u90 90)⟩,⟨⟨(R u79 Z340 79),(R (R Z7491 u88 88) u98 98),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1817 u97 97) u115 115),(R u127 Z3261 127),Z6075⟩,⟨(R u79 Z657 79),(R u106 Z2113 106),Z3641,Z6291⟩,⟨(R (R Z941 u17 17) u20 20),(R Z2501 u110 110),Z4807,(R Z6562 u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7174 u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1500,(R (R u60 (R Z3096 u52 52) 60) u64 64),Z5824⟩,⟨⟨Z401,(R (R Z7530 u88 88) u98 98),Z401,Z401⟩,(R u102 Z1901 102),Z3372,(R Z6132 u98 98)⟩,⟨Z714,Z2212,Z3703,(R Z6370 u88 88)⟩,⟨Z1069,(R u49 Z2548 49),(R (R Z5087 u22 22) u86 86),Z6623⟩⟩,⟨⟨⟨Z194,(R Z7228 u98 98),Z194,Z194⟩,(R u63 (R u15 Z1569 15) 63),Z3197,Z5978⟩,⟨⟨(R u65 Z449 65),Z7671,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1984,Z3467,Z6184⟩,⟨(R u79 Z748 79),(R u106 (R u100 Z2279 100) 106),Z3773,Z6432⟩,⟨(R u56 Z1191 56),(R u113 Z2744 113),(R (R (R (R Z5327 u22 22) u26 26) u86 86) u90 90),(R Z6750 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6975,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1371,Z2912,(R (R Z5404 u22 22) u86 86)⟩,⟨⟨(R u102 Z286 102),Z7338,(R u102 Z286 102),(R u102 Z286 102)⟩,(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R u127 Z3249 127),Z6035⟩,⟨⟨(R u12 Z580 12),Z7825,(R u12 Z580 12),(R u12 Z580 12)⟩,(R u102 (R u100 Z2067 100) 102),Z3578,Z6226⟩,⟨(R u79 Z792 79),(R u63 (R u15 Z2421 15) 63),Z3868,(R Z6538 u98 98)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7109,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1452,(R u106 Z2997 106),(R (R Z5562 u26 26) u90 90)⟩,⟨⟨(R u79 Z346 79),(R (R Z7508 u88 88) u110 110),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u116 (R u100 Z1854 100) 116),(R u127 Z3300 127),Z6084⟩,⟨Z671,(R Z2135 u97 97),Z3647,Z6304⟩,⟨Z960,Z2505,Z4838,(R Z6568 u98 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7203 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1516,(R u127 Z3151 127),Z5853⟩,⟨⟨(R Z405 u88 88),(R Z7551 u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,Z1911,Z3395,Z6151⟩,⟨(R Z721 u110 110),Z2237,Z3742,(R Z6398 u88 88)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u49 Z2610 49),(R (R Z5109 u26 26) u90 90),(R Z6639 u110 110)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z7236,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u127 (R u79 Z1595 79) 127),Z3210,(R Z5990 u98 98)⟩,⟨⟨Z459,Z7681,Z459,Z459⟩,Z2015,Z3493,Z6192⟩,⟨(R u79 Z753 79),(R Z2342 u110 110),Z3817,Z6460⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z2778 u22 22) u38 38),(R (R (R (R Z5334 u22 22) u26 26) u86 86) u90 90),Z6759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7041,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1389,(R u113 Z2940 113),(R (R Z5420 u26 26) u90 90)⟩,⟨⟨Z300,Z7390,Z300,Z300⟩,(R (R Z1786 u33 33) u36 36),(R u127 Z3253 127),Z6051⟩,⟨(R u12 Z590 12),Z2083,Z3618,Z6232⟩,⟨Z864,(R u127 (R u79 Z2447 79) 127),Z3881,(R Z6543 u98 98)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7117,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1481,(R u63 (R u60 Z3025 60) 63),(R (R Z5576 u26 26) u90 90)⟩,⟨⟨Z366,(R Z7513 u88 88),Z366,Z366⟩,(R u100 (R Z1866 u98 98) 100),Z3320,Z6104⟩,⟨Z690,(R u106 Z2178 106),Z3663,Z6348⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u49 Z2514 49),Z4877,Z6584⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z7207 u88 88),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1542,(R u127 Z3162 127),Z5956⟩,⟨⟨(R u1 Z415 1),(R Z7643 u98 98),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u102 Z1960 102),Z3418,Z6164⟩,⟨(R u15 Z734 15),Z2242,Z3758,Z6404⟩,⟨Z1135,(R u49 Z2719 49),Z5166,Z6668⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7246,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1617,Z3218,Z5996⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z7713,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z2027,Z3500,Z6199⟩,⟨(R u15 (R u12 Z759 12) 15),Z2347,Z3831,Z6472⟩,⟨Z1277,(R u63 (R u56 Z2814 56) 63),(R (R Z5340 u22 22) u86 86),(R Z6799 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7067,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1394,(R u113 Z2952 113),(R (R Z5521 u26 26) u90 90)⟩,⟨⟨(R u79 Z328 79),Z7429,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1791 u33 33),(R u127 Z3257 127),(R Z6063 u98 98)⟩,⟨(R u79 Z646 79),(R (R Z2108 u33 33) u42 42),Z3633,(R Z6256 u98 98)⟩,⟨(R (R (R (R Z915 u81 81) u86 86) u90 90) u114 114),Z2476,(R (R Z4788 u22 22) u86 86),(R Z6552 u98 98)⟩⟩,⟨⟨⟨Z88,Z7151,Z88,Z88⟩,Z1495,(R (R Z3068 u115 115) u124 124),Z5728⟩,⟨⟨Z378,(R (R Z7524 u88 88) u98 98),Z378,Z378⟩,(R (R Z1894 u33 33) u38 38),Z3352,Z6122⟩,⟨Z702,(R (R u106 (R Z2187 u98 98) 106) u110 110),Z3684,(R Z6358 u88 88)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u113 Z2534 113),(R (R Z5073 u22 22) u86 86),Z6600⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R Z7213 u88 88),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,(R Z1550 u86 86),(R u127 Z3166 127),Z5968⟩,⟨⟨(R u65 Z440 65),(R Z7651 u98 98),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u102 (R Z1973 u98 98) 102),Z3452,Z6176⟩,⟨(R u79 Z744 79),(R u60 (R u12 Z2261 12) 60),Z3762,(R Z6412 u98 98)⟩,⟨(R Z1176 u88 88),(R u113 Z2733 113),(R (R Z5314 u22 22) u86 86),Z6719⟩⟩,⟨⟨⟨Z244,Z7265,Z244,Z244⟩,(R Z1631 u64 64),(R Z3227 u110 110),Z6008⟩,⟨⟨(R u79 Z551 79),(R Z7749 u98 98),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u56 Z2040 56),Z3517,Z6206⟩,⟨(R u15 (R u12 Z764 12) 15),Z2364,Z3848,Z6488⟩,⟨(R (R Z1285 u81 81) u90 90),(R u127 Z2847 127),(R (R Z5348 u22 22) u86 86),(R Z6841 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6947 u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1366,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z5391 u22 22) u86 86)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z7292,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R Z1656 u88 88),(R u63 Z3244 63),Z6028⟩,⟨⟨(R u12 Z576 12),(R Z7761 u98 98),(R u12 Z576 12),(R u12 Z576 12)⟩,(R u102 Z2060 102),Z3557,(R Z6218 u110 110)⟩,⟨(R u79 Z786 79),(R u63 (R u15 Z2411 15) 63),Z3863,Z6527⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7088 u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1425 84),Z2961,(R (R Z5541 u26 26) u90 90)⟩,⟨⟨(R u79 Z341 79),(R (R Z7502 u88 88) u98 98),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u100 Z1849 100),(R u127 Z3263 127),Z6079⟩,⟨(R u79 Z658 79),(R u106 Z2115 106),Z3642,Z6292⟩,⟨(R u84 Z948 84),(R Z2502 u110 110),(R (R Z4813 u26 26) u90 90),(R Z6563 u98 98)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7188 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1503,(R (R u60 (R Z3097 u52 52) 60) u64 64),Z5827⟩,⟨⟨(R Z402 u88 88),(R Z7538 u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u102 Z1905 102),Z3373,Z6135⟩,⟨Z718,Z2214,Z3716,(R Z6378 u88 88)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u49 Z2549 49),(R (R Z5103 u26 26) u90 90),Z6628⟩⟩,⟨⟨⟨(R u1 Z199 1),Z7229,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u63 (R u15 Z1572 15) 63),(R Z3199 u64 64),Z5980⟩,⟨⟨(R u65 Z450 65),Z7672,(R u65 Z450 65),(R u65 Z450 65)⟩,Z2001,Z3488,Z6186⟩,⟨(R u79 Z749 79),Z2300,Z3810,Z6450⟩,⟨(R u56 Z1192 56),(R u113 Z2745 113),(R (R (R (R Z5328 u22 22) u26 26) u86 86) u90 90),Z6752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6977,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1381,(R u49 Z2920 49),(R (R Z5411 u22 22) u86 86)⟩,⟨⟨(R u102 Z288 102),(R Z7355 u98 98),(R u102 Z288 102),(R u102 Z288 102)⟩,(R (R (R Z1735 u33 33) u36 36) u38 38),(R u127 Z3250 127),Z6036⟩,⟨⟨(R u12 Z581 12),Z7832,(R u12 Z581 12),(R u12 Z581 12)⟩,(R u102 (R u100 Z2069 100) 102),Z3613,Z6228⟩,⟨(R u79 Z793 79),(R u127 (R u79 Z2437 79) 127),Z3874,(R Z6539 u98 98)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7110,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1478,(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R Z5565 u26 26) u90 90)⟩,⟨⟨Z349,(R Z7510 u88 88),Z349,Z349⟩,(R u116 (R u100 Z1861 100) 116),(R (R Z3316 u120 120) u124 124),(R Z6087 u110 110)⟩,⟨Z676,(R u106 Z2165 106),Z3649,(R Z6310 u98 98)⟩,⟨(R (R Z969 u81 81) u115 115),(R u49 Z2509 49),Z4851,Z6575⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7204 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1529,(R u127 Z3152 127),Z5856⟩,⟨⟨Z406,(R Z7590 u98 98),Z406,Z406⟩,(R Z1923 u97 97),Z3397,(R Z6155 u110 110)⟩,⟨(R Z722 u110 110),Z2238,Z3745,(R Z6399 u88 88)⟩,⟨(R Z1075 u81 81),Z2700,(R (R Z5110 u26 26) u90 90),Z6647⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7237,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u127 (R u79 Z1598 79) 127),Z3212,(R Z5991 u98 98)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z7690 u98 98),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,Z2016,Z3495,(R Z6194 u98 98)⟩,⟨(R u79 Z754 79),(R Z2343 u110 110),Z3823,Z6464⟩,⟨(R (R Z1260 u17 17) u26 26),(R u102 Z2787 102),(R (R (R (R Z5335 u22 22) u26 26) u86 86) u90 90),(R Z6794 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7048,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1390,(R u113 Z2943 113),(R (R Z5427 u26 26) u90 90)⟩,⟨⟨(R u15 Z308 15),(R Z7399 u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1787 u33 33) u36 36),(R u127 Z3254 127),Z6055⟩,⟨(R u15 Z621 15),(R (R Z2104 u33 33) u42 42),Z3619,Z6244⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),Z2454,(R (R Z4784 u22 22) u86 86),(R Z6544 u98 98)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7130 u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1490,(R u127 Z3056 127),(R (R Z5577 u26 26) u90 90)⟩,⟨⟨Z369,(R Z7514 u88 88),Z369,Z369⟩,Z1871,Z3324,(R Z6114 u88 88)⟩,⟨Z691,(R (R u106 (R Z2183 u98 98) 106) u110 110),Z3665,(R Z6350 u88 88)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u49 Z2515 49),Z4878,(R Z6587 u110 110)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z7208 u88 88),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R Z1547 u86 86) u90 90),(R u127 Z3163 127),Z5958⟩,⟨⟨(R u1 Z426 1),(R Z7645 u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u102 Z1966 102),Z3420,Z6166⟩,⟨(R u15 Z741 15),(R u60 Z2248 60),Z3759,Z6406⟩,⟨Z1154,(R u113 Z2727 113),Z5167,Z6683⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7250 u98 98),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1628 u64 64),Z3221,Z5999⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z7734 u98 98),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z2028,Z3503,Z6200⟩,⟨(R u15 Z761 15),Z2351,Z3832,Z6474⟩,⟨Z1280,(R u63 (R u56 Z2815 56) 63),(R (R Z5341 u22 22) u86 86),(R Z6819 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7070,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u12 Z1400 12),(R u113 Z2953 113),(R (R Z5531 u26 26) u90 90)⟩,⟨⟨(R u79 Z331 79),(R Z7446 u98 98),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u100 Z1796 100),(R u127 Z3258 127),(R Z6064 u98 98)⟩,⟨(R u79 Z647 79),(R Z2109 u33 33),Z3635,Z6267⟩,⟨Z917,(R Z2477 u64 64),(R (R Z4791 u22 22) u86 86),(R (R Z6554 u98 98) u110 110)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7157,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1496,(R u60 Z3087 60),Z5738⟩,⟨⟨Z383,(R (R Z7526 u88 88) u98 98),Z383,Z383⟩,(R Z1897 u33 33),Z3353,Z6124⟩,⟨Z703,(R (R u106 (R Z2188 u98 98) 106) u110 110),Z3686,(R (R Z6362 u88 88) u98 98)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R (R Z5074 u22 22) u26 26) u86 86) u90 90),Z6603⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z7214 u88 88),(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1551 u86 86) u90 90),Z3177,Z5972⟩,⟨⟨(R u65 Z441 65),Z7655,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R u102 (R Z1975 u98 98) 102) u110 110),Z3456,(R Z6178 u88 88)⟩,⟨(R u79 Z745 79),(R u106 Z2269 106),Z3763,Z6416⟩,⟨(R Z1177 u88 88),(R u113 Z2738 113),(R (R Z5315 u22 22) u86 86),Z6731⟩⟩,⟨⟨⟨Z247,Z7272,Z247,Z247⟩,Z1645,(R Z3228 u110 110),(R Z6016 u110 110)⟩,⟨⟨(R u79 Z555 79),(R (R Z7750 u98 98) u110 110),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u56 Z2050 56),Z3521,Z6207⟩,⟨(R u15 (R u12 Z765 12) 15),(R (R Z2369 u38 38) u42 42),Z3854,Z6492⟩,⟨(R (R Z1286 u81 81) u90 90),(R u127 Z2852 127),(R (R Z5352 u22 22) u86 86),Z6876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15636 ok15636)
