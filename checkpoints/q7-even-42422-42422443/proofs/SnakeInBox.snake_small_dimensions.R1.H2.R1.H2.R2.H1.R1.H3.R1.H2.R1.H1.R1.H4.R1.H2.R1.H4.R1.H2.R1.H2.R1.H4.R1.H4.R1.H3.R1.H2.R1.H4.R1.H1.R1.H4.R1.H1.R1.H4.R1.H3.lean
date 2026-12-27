import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s27231 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 89619861700624) (lf 9003074068540780544074) (lf 90117)) (node (lf 56628540137479) (lf 7379562404179991855128) (lf 56628540137479) (lf 56628540137479)) (node (lf 7583948817) (lf 8855401038958056620110) (lf 7583948817) (lf 7583948817)) (node (lf 2023543) (lf 1062972122370768988) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 119857706909740) (lf 11476787339) (lf 11476787339)) (node (lf 7852171301) (lf 9150449837458353291292) (lf 7852171301) (lf 7852171301)) (node (lf 66526426767385) (lf 105012756004876) (lf 66526426767385) (lf 66526426767385)) (node (lf 2105583) (lf 1062958370958917640) (lf 2105583) (lf 2105583))) (node (node (lf 10182836931262867980292) (lf 1117005968225271886) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389042205) (lf 1135017065582231596) (lf 8389042205) (lf 8389042205)) (node (lf 942181) (lf 122610311200804) (lf 942181) (lf 942181)) (node (lf 3522841) (lf 1062930883167944724) (lf 3522841) (lf 3522841))) (node (node (lf 85837127537679366701088780) (lf 9297969740255699828752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4899528713) (lf 8265042165009354391606) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930605) (lf 1004418178778546244) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359063) (lf 129749620686884) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 1135014318145765392) (lf 1597575) (lf 1597575)) (node (lf 3020251149) (lf 9298086838244058185752) (lf 3020251149) (lf 3020251149)) (node (lf 12470512453668770955282) (lf 9298167937122211463254) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943320) (lf 891789696731021320) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537279629) (lf 963877534721294388) (lf 10537279629) (lf 10537279629)) (node (lf 12953510069) (lf 8855419025868775440412) (lf 12953510069) (lf 12953510069)) (node (lf 68725987057755) (lf 122604942589964) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 666609713215078412) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 1117015863829921888) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 1135039055815114796) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 115461539381286) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 8707664924895688933396) (lf 3211559) (lf 3211559))) (node (node (lf 86441664369572614215221262) (lf 8265069165716397735952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646790) (lf 8265123232001670463546) (lf 1646790) (lf 1646790)) (node (lf 16175194343) (lf 1004413780866187334) (lf 16175194343) (lf 16175194343)) (node (lf 3375457) (lf 134148204068902) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 1008895936929988632) (lf 4630814725) (lf 4630814725)) (node (lf 1433745) (lf 864776894657429532) (lf 1433745) (lf 1433745)) (node (lf 16443482309) (lf 122604941836296) (lf 16443482309) (lf 16443482309)) (node (lf 16980599003) (lf 93461307228168) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 1008908582051905594) (lf 13892706439) (lf 13892706439)) (node (lf 2039961) (lf 927840484519739436) (lf 2039961) (lf 2039961)) (node (lf 16980353243) (lf 1004411578487455764) (lf 16980353243) (lf 16980353243)) (node (lf 17248821441) (lf 1098955282677268492) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573015638421454868) (lf 6641530507245635469328) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13490495621) (lf 7084387492795500675124) (lf 13490495621) (lf 13490495621)) (node (lf 15906676933) (lf 1004410480452206634) (lf 15906676933) (lf 15906676933)) (node (lf 3277117) (lf 1098959680724336660) (lf 3277117) (lf 3277117))) (node (node (lf 2214830105) (lf 7895909108658213191704) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 8043744292016778559552) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 1062972121162809418) (lf 1990771) (lf 1990771)) (node (lf 3178861) (lf 882803390479368242) (lf 3178861) (lf 3178861)))) (node (node (node (lf 79791760533807327459983364) (lf 963877533110681628) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92487031319405306755432466) (lf 8043591149838238384156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215052822) (lf 122609640030216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719085) (lf 882803388063301640) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10134659219) (lf 963880284506996808) (lf 10134659219) (lf 10134659219)) (node (lf 4362559517) (lf 1008908577555300396) (lf 4362559517) (lf 4362559517)) (node (lf 778327) (lf 14965588004) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 9002893890470824935436) (lf 3293449) (lf 3293449))) (node (node (lf 14698127515) (lf 1008885487811002384) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 8855364995867386429492) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028488) (lf 1004413779524010034) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3342663) (lf 107758045659172) (lf 3342663) (lf 3342663))) (node (node (lf 15100813457) (lf 8855220865286147522584) (lf 15100813457) (lf 15100813457)) (node (lf 1062970471896088716) (lf 8265105225299742343240) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727597867061) (lf 120959097602136) (lf 68727597867061) (lf 68727597867061)) (node (lf 3424633) (lf 909834883848290372) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 837759150552727568) (lf 129749620686936) (lf 155659)) (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 7584096273) (lf 9298140911126400680014) (lf 7584096273) (lf 7584096273)) (node (lf 16712130803) (lf 129757338239080) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 136350381572140) (lf 1155085) (lf 1155085)) (node (lf 16443154611) (lf 8043681221830785957916) (lf 16443154611) (lf 16443154611)) (node (lf 67626206978131) (lf 882810539720867852) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056431) (lf 1062960569982205960) (lf 2056431) (lf 2056431))) (node (node (lf 10537312403) (lf 1008923975214694486) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 1135020364117164076) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 129757338239012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 990873288056291348) (lf 3408159) (lf 3408159))) (node (node (lf 121506840682645) (lf 8265006115321614434320) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047028805) (lf 7379562422871689527354) (lf 7047028805) (lf 7047028805)) (node (lf 13429788191944845590572) (lf 990899682979577924) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178841) (lf 1062942977795899430) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335443) (lf 810737553325326360) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 9298122867041077215256) (lf 7315234853) (lf 7315234853)) (node (lf 14430134419) (lf 9298167939321234718810) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070710259417176) (lf 1062926485121237000) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3154255887) (lf 1080962877555081268) (lf 3154255887) (lf 3154255887)) (node (lf 1499289) (lf 9298167905236374257692) (lf 1499289) (lf 1499289)) (node (lf 1567320846489067610) (lf 1098983321835044876) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658034753) (lf 7748299120674179547148) (lf 8658034753) (lf 8658034753))) (node (node (lf 10268893319) (lf 1135043456478969976) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 9297969756748374245422) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 14965997606) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 882786896731209748) (lf 3244331) (lf 3244331))) (node (node (lf 1564833) (lf 8855401004873196158992) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 9298167921729048674362) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 122608834904134) (lf 16040911055) (lf 16040911055)) (node (lf 3514795) (lf 882798991359115306) (lf 3514795) (lf 3514795)))) (node (node (node (lf 107762072780933) (lf 1116982327987077144) (lf 107762072780933) (lf 107762072780933)) (node (lf 1581201) (lf 981870486713892892) (lf 1581201) (lf 1581201)) (node (lf 134155184259268) (lf 14965571592) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846250203) (lf 5905874952) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140957193) (lf 1116999922454822970) (lf 1140957193) (lf 1140957193)) (node (lf 67623924883483) (lf 1080962874132037676) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980386013) (lf 105013293285396) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 1062926485121449996) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 8264843985735028801552) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 93464864423978) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 6979633188) (lf 3506497) (lf 3506497))) (node (node (lf 2214797329) (lf 9150287705672744402968) (lf 2214797329) (lf 2214797329)) (node (lf 13624713357) (lf 8855446067257749012544) (lf 13624713357) (lf 13624713357)) (node (lf 7718199347) (lf 115455096979538) (lf 7718199347) (lf 7718199347)) (node (lf 3342701) (lf 990889780731117618) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1006739467) (lf 95668450738220) (lf 1006739467) (lf 1006739467)) (node (lf 8929061901273753084066) (lf 9297969746852769595420) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951382) (lf 120959097602056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606975708) (lf 1062947375842476040) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013723795) (lf 1008916280780783688) (lf 12013723795) (lf 12013723795)) (node (lf 8389091381) (lf 900825483422728236) (lf 8389091381) (lf 8389091381)) (node (lf 1827031) (lf 122607492284452) (lf 1827031) (lf 1827031)) (node (lf 3244301) (lf 1062926485121859596) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 6862972500923845558288) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 9298122882434240004148) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 1004423675128807474) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 108857557303332) (lf 3260747) (lf 3260747))) (node (node (lf 319523) (lf 8043591147639215128600) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 8265123239698251857992) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 6980100184) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3539321) (lf 107759119564868) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 927831143100301328) (lf 1098999263142936668) (lf 1106053)) (node (lf 837765199679471754) (lf 8043681219631762702360) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271053890682896) (lf 9150666037728258162766) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16577880247) (lf 1099008064269221996) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652997286160605194) (lf 837765199141748782) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1499191) (lf 9298059818845317169180) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 1004413776973873164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023647) (lf 134148203937800) (lf 2023647) (lf 2023647))) (node (node (lf 12147957909) (lf 1135024766928781398) (lf 12147957909) (lf 12147957909)) (node (lf 1581247) (lf 1135024762163740716) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 105014769303590) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 7231889370199221420052) (lf 3522847) (lf 3522847))) (node (node (lf 990879889489084564) (lf 7896107262643771342864) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259970569) (lf 8855301948771138011194) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177957) (lf 107759119622212) (lf 16175177957) (lf 16175177957)) (node (lf 3293529) (lf 1062957271447273510) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1409359877) (lf 878304192119652376) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 8855446045267516456984) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092909203) (lf 9150666047623862812768) (lf 133605092909203) (lf 133605092909203)) (node (lf 140754200477940) (lf 882786895388639240) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5301723143) (lf 837769597188259894) (lf 5301723143) (lf 5301723143)) (node (lf 12953493657) (lf 819750793317302316) (lf 12953493657) (lf 12953493657)) (node (lf 1567320846489067548) (lf 122605478903828) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 17249050873) (lf 9002677717688710758412) (lf 17249050873) (lf 17249050873))) (node (node (lf 14429642899) (lf 7084234350616960499728) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 8265006131814288850990) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 14966128678) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 909808495569223700) (lf 3457327) (lf 3457327))) (node (node (lf 1564827) (lf 8855446040869469945872) (lf 1564827) (lf 1564827)) (node (lf 12175328519691862294538) (lf 8265042170506912530496) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 111063492919370) (lf 1974385) (lf 1974385)) (node (lf 3309923) (lf 990885382684606506) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4765048839) (lf 89620667007004) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 1134992876326191132) (lf 1466419) (lf 1466419)) (node (lf 1098999269451923604) (lf 105015306240008) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072701) (lf 134148203511816) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 1008913531800387648) (lf 1204243) (lf 1204243)) (node (lf 138001260044443) (lf 864791188308672556) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218653) (lf 105013293416468) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 8707628891700623392780) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 810727101253910544) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768226848834) (lf 7600959377255090946100) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 1062942977796333610) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 990885382684229668) (lf 3195205) (lf 3195205))) (node (node (lf 6509830161) (lf 864774695634173976) (lf 6509830161) (lf 6509830161)) (node (lf 15906611397) (lf 9298276011418640646208) (lf 15906611397) (lf 15906611397)) (node (lf 16443662515) (lf 115461539561554) (lf 16443662515) (lf 16443662515)) (node (lf 3539313) (lf 990889781536456754) (lf 3539313) (lf 3539313)))) (node (node (node (lf 5033287691) (lf 100060054863916) (lf 5033287691) (lf 5033287691)) (node (lf 1482805) (lf 8043618171436002656284) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 14966128648) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056887) (lf 107758045659144) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 1117002671837872200) (lf 14161436819) (lf 14161436819)) (node (lf 4362510381) (lf 1116998268757737516) (lf 4362510381) (lf 4362510381)) (node (lf 106390194929471084095537184) (lf 111063492804644) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178773) (lf 1062926485121990668) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069845) (lf 7084360451406527102992) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486466157489704943750) (lf 9150593965840568942644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 1098976173398679602) (lf 16846266603) (lf 16846266603)) (node (lf 3244369) (lf 115454627168292) (lf 3244369) (lf 3244369))) (node (node (lf 1466531) (lf 7379517368183718068248) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 8855446071655795523656) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662517) (lf 129757338239064) (lf 16443662517) (lf 16443662517)) (node (lf 3539325) (lf 1098986069003403332) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 1008895936393117712) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 9298059816646293913624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 9150566962934502342742) (lf 63228026183699) (lf 63228026183699)) (node (lf 9150697582724241866934) (lf 76968229961736) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731940491) (lf 819754099167117364) (lf 9731940491) (lf 9731940491)) (node (lf 11437512784544503480342) (lf 8855364982673246896156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956933029675162) (lf 122604942458892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 129749620686856) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12147925125) (lf 1117012567442522202) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 1080987063388209196) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 122608700391462) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 7231925398996240449556) (lf 3260709) (lf 3260709))) (node (node (lf 270359) (lf 9150485859658302554128) (lf 270359) (lf 270359)) (node (lf 57730333745161) (lf 9298059835337991585850) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1062972120760156228) (lf 1957999) (lf 1957999)) (node (lf 3178845) (lf 134148203937830) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483134469) (lf 963859940656201752) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 9298275989428408090648) (lf 16040452267) (lf 16040452267)) (node (lf 14832787605) (lf 12818571302) (lf 14832787605) (lf 14832787605)) (node (lf 8255266907) (lf 990873288056143880) (lf 8255266907) (lf 8255266907))) (node (node (lf 13892722831) (lf 1135007172595253302) (lf 13892722831) (lf 13892722831)) (node (lf 16711590041) (lf 819754091852234796) (lf 16711590041) (lf 16711590041)) (node (lf 123709890977949) (lf 860285395295158292) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018097) (lf 76971719819276) (lf 17249018097) (lf 17249018097))) (node (node (lf 1253401) (lf 9150269686876188377104) (lf 1253401) (lf 1253401)) (node (lf 11953940559313576148996) (lf 9150666020136072118318) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 134148203995174) (lf 7852564549) (lf 7852564549)) (node (lf 3309875) (lf 1098959680724205588) (lf 3309875) (lf 3309875))) (node (node (lf 1826967) (lf 702645107706527768) (lf 1826967) (lf 1826967)) (node (lf 13893197963) (lf 7896134310629814681664) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323242088) (lf 1004423676739420234) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3228009) (lf 8707854088174666743850) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13745036271623) (lf 837759151358033948) (lf 13745036271623) (lf 13745036271623)) (node (lf 63225878454323) (lf 7084360458003596869660) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426915254355) (lf 122608700391432) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389566557) (lf 93464394285064) (lf 8389566557) (lf 8389566557))) (node (node (lf 5570207763) (lf 1135014321366990912) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998013082) (lf 1135007169977434156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353181) (lf 1062972117538930708) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 9002812825677532119052) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957988797898440714) (lf 900799095143497744) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 127007486189767) (lf 8855337974269622157364) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044900) (lf 1099000916034355242) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342661) (lf 990889780730806308) (lf 3342661) (lf 3342661))) (node (node (lf 12953329821) (lf 1008889885857513496) (lf 12953329821) (lf 12953329821)) (node (lf 129757137682628) (lf 8855365006862502707272) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846315699) (lf 1062972121699680338) (lf 16846315699) (lf 16846315699)) (node (lf 3309941) (lf 9003074055346641010738) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9597722763) (lf 107215269134380) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 7379562406379015110684) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882073) (lf 134155384815624) (lf 66526426882073) (lf 66526426882073)) (node (lf 909407) (lf 1098986069003108360) (lf 909407) (lf 909407))) (node (node (lf 83417800140907063963435012) (lf 963883583041880142) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8389140525) (lf 981894675969933356) (lf 8389140525) (lf 8389140525)) (node (lf 1153045214564941984) (lf 12818513956) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326229) (lf 801722100888141844) (lf 3326229) (lf 3326229))) (node (node (lf 1946329101) (lf 8043591143241168617488) (lf 1946329101) (lf 1946329101)) (node (lf 57729259987013) (lf 9298276004821570879540) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 909834883244310596) (lf 16846250155) (lf 16846250155)) (node (lf 3162451) (lf 134148203937828) (lf 3162451) (lf 3162451))) (node (node (lf 10773348927598900822020) (lf 8264979098121896673304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583948873) (lf 9298239987019668127816) (lf 7583948873) (lf 7583948873)) (node (lf 16980549861) (lf 120959097700444) (lf 16980549861) (lf 16980549861)) (node (lf 3506559) (lf 1062960569982320714) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 79169333854224) (lf 990907372917162066) (lf 155653)) (node (lf 10847144912193109418018) (lf 7896071238244798824472) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7584096329) (lf 9298122896727891165262) (lf 7584096329) (lf 7584096329)) (node (lf 8121147479) (lf 1098999263142862940) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 123156241842220) (lf 11476885643) (lf 11476885643)) (node (lf 7852171285) (lf 9298023790048298139676) (lf 7852171285) (lf 7852171285)) (node (lf 12691900407449987498056) (lf 122604942049292) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105567) (lf 111056580591624) (lf 2105567) (lf 2105567))) (node (node (lf 10182836931263069331460) (lf 1117005970372755534) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8388976669) (lf 1008919572671741996) (lf 8388976669) (lf 8388976669)) (node (lf 876647) (lf 12818645028) (lf 876647) (lf 876647)) (node (lf 3162395) (lf 1098959680723779604) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 7379535378184181071888) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745223) (lf 8855337975369133785142) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314408036) (lf 107764958036036) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424599) (lf 134148204068900) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 89620398571544) (lf 1204363) (lf 1204363)) (node (lf 7315234859) (lf 8043744270026546003992) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222074355730) (lf 9298276023513268551766) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515496) (lf 76971719622664) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537246853) (lf 981883685752750132) (lf 10537246853) (lf 10537246853)) (node (lf 1499317) (lf 9150566931048665137180) (lf 1499317) (lf 1499317)) (node (lf 53332555816989) (lf 1062954524816015372) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 6272559594774731063308) (lf 8658067521) (lf 8658067521))) (node (node (lf 3691175955) (lf 1117015865977405536) (lf 3691175955) (lf 3691175955)) (node (lf 581699) (lf 1135043453861691436) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 122609640030246) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 9002812830075578630164) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 8855364976076177129488) (lf 1319067) (lf 1319067)) (node (lf 1646788) (lf 9150566947541339553850) (lf 1646788) (lf 1646788)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319)) (node (lf 3408225) (lf 1099008059235991590) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 1008889885857701912) (lf 10000375941) (lf 10000375941)) (node (lf 1974447) (lf 900805692213264412) (lf 1974447) (lf 1974447)) (node (lf 14832672917) (lf 105013292728328) (lf 14832672917) (lf 14832672917)) (node (lf 16980598971) (lf 97859890610184) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 1008913531397734458) (lf 13892968591) (lf 13892968591)) (node (lf 1116998272919437464) (lf 963869282075574316) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 14832853149) (lf 909808494965243924) (lf 14832853149) (lf 14832853149)) (node (lf 9482761497348356702400) (lf 882782497342275596) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10330573011789929414664) (lf 7084252365015470014480) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13490495621) (lf 7379535397975390371892) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 1004413778987139114) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 9003074038853966594068) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 8043483061248158040088) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 8265105220901695832128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 1098989367538212938) (lf 7852679251) (lf 7852679251)) (node (lf 3244397) (lf 9002893911361545863218) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740205138888510980100) (lf 1008913529384468508) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816619602099) (lf 8264952078723155656732) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164807) (lf 12818513928) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527069) (lf 909824986230177800) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10403094675) (lf 981894680869027912) (lf 10403094675) (lf 10403094675)) (node (lf 8389140539) (lf 1080966172666970156) (lf 8389140539) (lf 8389140539)) (node (lf 778319) (lf 105014769303588) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 909804097522712588) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 1080943082922672144) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 9150512901047276126260) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 1004418177570586674) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 990899676335603748) (lf 3162443) (lf 3162443))) (node (node (lf 15101075617) (lf 7379508360984463310872) (lf 15101075617) (lf 15101075617)) (node (lf 129757137633420) (lf 8855401035659521736776) (lf 129757137633420) (lf 129757137633420)) (node (lf 13724936103172250681444) (lf 120952655151192) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3449251) (lf 945863679793578052) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 864780748316999696) (lf 134148204068952) (lf 286731)) (node (lf 32438747504683) (lf 9298023787849274884120) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890732104) (lf 8855446074954330406990) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 16712130791) (lf 134153237332072) (lf 16712130791) (lf 16712130791))) (node (node (lf 80999653353768227677749252) (lf 136352529055788) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702322573461) (lf 8265042150715703230492) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626072694859) (lf 882782499154460684) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056415) (lf 1098989367538040840) (lf 2056415) (lf 2056415))) (node (node (lf 12147925139) (lf 1008923977362178134) (lf 12147925139) (lf 12147925139)) (node (lf 532543) (lf 1008923970718318636) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 134153237332004) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 81370840088596) (lf 3440927) (lf 3440927))) (node (node (lf 121506572181645) (lf 8855301925681393827856) (lf 121506572181645) (lf 121506572181645)) (node (lf 4899512329) (lf 7600923351756606799930) (lf 4899512329) (lf 4899512329)) (node (lf 13429788193594314358828) (lf 990899676537126980) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211609) (lf 882803388063301670) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 878300893584719896) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 8265123213309972791320) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309248211) (lf 9150666044325327929434) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710125199448) (lf 1098955282677071880) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 3154239499) (lf 1135006073083625524) (lf 3154239499) (lf 3154239499)) (node (lf 2039991) (lf 9298239962830412316700) (lf 2039991) (lf 2039991)) (node (lf 1567305453124927516) (lf 1098955282677751820) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8657969249) (lf 666609716570521612) (lf 8657969249) (lf 8657969249))) (node (node (lf 12282175639) (lf 5756068777307456864272) (lf 12282175639) (lf 12282175639)) (node (lf 1630403) (lf 8264979110216524578862) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 120959097602086) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 882786897804951572) (lf 3326251) (lf 3326251))) (node (node (lf 1826977) (lf 9150548910053085855760) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694914) (lf 7600959383852160712768) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 1062972120894373958) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 882798992432857130) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 1116999920173121560) (lf 1105927) (lf 1105927)) (node (lf 1974465) (lf 1008892084880769052) (lf 1974465) (lf 1974465)) (node (lf 120960373522580) (lf 12818104328) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846250171) (lf 120952453365768) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956877) (lf 1135009371618508858) (lf 9731956877) (lf 9731956877)) (node (lf 102816351084699) (lf 1116991671687872556) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 81370236518420) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 765688908372852748) (lf 3219847) (lf 3219847))) (node (node (lf 10805780629) (lf 8855139796094808195088) (lf 10805780629) (lf 10805780629)) (node (lf 47834058006599) (lf 8855301945472603127860) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1004423674591936554) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 129749620146212) (lf 3522881) (lf 3522881))) (node (node (lf 4362346521) (lf 9297861658262689251352) (lf 4362346521) (lf 4362346521)) (node (lf 15906611403) (lf 9150593972437638709312) (lf 15906611403) (lf 15906611403)) (node (lf 16577896691) (lf 122609640079442) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 97863514914866) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812045835) (lf 98966985670700) (lf 1812045835) (lf 1812045835)) (node (lf 8929043885775664726162) (lf 7084387479601361141788) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 122610311200776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606910172) (lf 1098976173398310920) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14161207443) (lf 1080973872671359048) (lf 14161207443) (lf 14161207443)) (node (lf 3959791645) (lf 927847081589604396) (lf 3959791645) (lf 3959791645)) (node (lf 1827023) (lf 107764957872164) (lf 1827023) (lf 1827023)) (node (lf 3260685) (lf 1098955282677694476) (lf 3260685) (lf 3260685))) (node (node (lf 14698373275) (lf 7379481334988652527632) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 8265123228703135580212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 122607492726834) (lf 7315742763) (lf 7315742763)) (node (lf 3342667) (lf 108858631045156) (lf 3342667) (lf 3342667))) (node (node (lf 352291) (lf 8264952076524132401176) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 8855419050058031251528) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250566708) (lf 14966128728) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3187075) (lf 1062957271447437380) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 927848735286345744) (lf 1099008059235991656) (lf 1138821)) (node (lf 1053944579064422562) (lf 8265042148516679974936) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1728595) (lf 9298239990318203011150) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 1099008059235991647) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997285959254020) (lf 864786796906020910) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 30239992635415) (lf 7896134290838605381660) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855771) (lf 1004418175020449804) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 120953259130888) (lf 2023615) (lf 2023615))) (node (node (lf 99516339626117) (lf 1008926174237950042) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564859) (lf 1008926169741606956) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 105015306240038) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 765693307493105684) (lf 3178789) (lf 3178789))) (node (node (lf 990879889489084556) (lf 8043681215233716191248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7047159881) (lf 9298023806540972556346) (lf 7047159881) (lf 7047159881)) (node (lf 16980517101) (lf 122608700686404) (lf 16980517101) (lf 16980517101)) (node (lf 3359067) (lf 1098986069003108390) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 900809545872900120) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 9150593950447406153752) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 9298240000213807661152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056315) (lf 891794094777597960) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 900827140072210486) (lf 5301985295) (lf 5301985295)) (node (lf 16711688373) (lf 837765192095219756) (lf 16711688373) (lf 16711688373)) (node (lf 15101305051) (lf 105013292875796) (lf 15101305051) (lf 15101305051)) (node (lf 17249050865) (lf 76968364376076) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159239) (lf 7379382255796850196496) (lf 12282159239) (lf 12282159239)) (node (lf 1459221259681833026) (lf 9298023799943902789678) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7852630117) (lf 129755190755366) (lf 7852630117) (lf 7852630117)) (node (lf 3522863) (lf 990873288056700948) (lf 3522863) (lf 3522863))) (node (node (lf 1826971) (lf 9150593946049359642640) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 8855337980866691924032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211049) (lf 111057050468426) (lf 7584211049) (lf 7584211049)) (node (lf 3342691) (lf 93465468403754) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 85766403620892) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 8264925057125391384604) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184144532) (lf 122607492284424) (lf 134155184144532) (lf 134155184144532)) (node (lf 70926889558125) (lf 882798990016725000) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1543675923) (lf 1080971125838446656) (lf 1543675923) (lf 1543675923)) (node (lf 855786745484361882) (lf 900819985864507436) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2072797) (lf 81370840555540) (lf 2072797) (lf 2072797)) (node (lf 3293443) (lf 7231925394598193938444) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 819734300642869264) (lf 6107144219) (lf 6107144219)) (node (lf 98531217785703672605851654) (lf 7896107282434980642868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135255904018630) (lf 1062972119015325738) (lf 135255904018630) (lf 135255904018630)) (node (lf 3227973) (lf 93465468026916) (lf 3227973) (lf 3227973))) (node (node (lf 6510092321) (lf 900803493190008856) (lf 6510092321) (lf 6510092321)) (node (lf 14832672909) (lf 7896134315027861192776) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 115455701016658) (lf 16577880275) (lf 16577880275)) (node (lf 3178869) (lf 9003001997752602951730) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2885902347) (lf 102265520603180) (lf 2885902347) (lf 2885902347)) (node (lf 3557187621) (lf 8264979100320919928860) (lf 3557187621) (lf 3557187621)) (node (lf 53332287348761) (lf 129755190755336) (lf 53332287348761) (lf 53332287348761)) (node (lf 1056863) (lf 990899676335603720) (lf 1056863) (lf 1056863))) (node (node (lf 7748434236364146507923) (lf 1135017068199903304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362510365) (lf 1135012667535654956) (lf 4362510365) (lf 4362510365)) (node (lf 140752589668572) (lf 122609103093796) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195157) (lf 1098955282677825548) (lf 3195157) (lf 3195157))) (node (node (lf 1946378253) (lf 7379508356586416799760) (lf 1946378253) (lf 1946378253)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1099000916571226162) (lf 15906726091) (lf 15906726091)) (node (lf 3260753) (lf 120952453791780) (lf 3260753) (lf 3260753))) (node (node (lf 10773132750418740527108) (lf 8264961083723387158552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1071978770998018190) (lf 9150593976835685220424) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582645) (lf 134153237332056) (lf 16980582645) (lf 16980582645)) (node (lf 3359103) (lf 108858631192646) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 1080953530431176720) (lf 1138823) (lf 1138823)) (node (lf 3020251173) (lf 8265069170114444247064) (lf 3020251173) (lf 3020251173)) (node (lf 12470512453668972421186) (lf 9298140915524447191126) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 765688905285599240) (lf 2039929) (lf 2039929))) (node (node (lf 10537246859) (lf 837768497676632116) (lf 10537246859) (lf 10537246859)) (node (lf 12282388631) (lf 8043744272225569259548) (lf 12282388631) (lf 12282388631)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 134148204068872) (lf 2105473) (lf 2105473))) (node (node (lf 6641530511650192507012) (lf 1135026963804553306) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1441222253865320480) (lf 1117015860944044076) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892515) (lf 122608834625574) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 7748434233061047418900) (lf 3309861) (lf 3309861))) (node (node (lf 778273) (lf 9298059812248247402512) (lf 778273) (lf 778273)) (node (lf 13490503876) (lf 8043744288718243676218) (lf 13490503876) (lf 13490503876)) (node (lf 7584210991) (lf 1098986074036666436) (lf 7584210991) (lf 7584210991)) (node (lf 3244381) (lf 1062970465587003430) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4630618117) (lf 963877532842246168) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 783712100156801052) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443400389) (lf 12818571352) (lf 16443400389) (lf 16443400389)) (node (lf 8255135803) (lf 81370839941128) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222795) (lf 864793393975787578) (lf 11745222795) (lf 11745222795)) (node (lf 1581209) (lf 837768490630152236) (lf 1581209) (lf 1581209)) (node (lf 1810651) (lf 1004400583371014164) (lf 1810651) (lf 1810651)) (node (lf 17249018081) (lf 990868890009763852) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945346057) (lf 9297843639466133225488) (lf 48929945346057) (lf 48929945346057)) (node (lf 1459221259480481796) (lf 9298239972726016966702) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852564517) (lf 134155384815654) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 990873288862040084) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 6641530511643681980440) (lf 1564815) (lf 1564815)) (node (lf 15772377291) (lf 8043708263219759530048) (lf 15772377291) (lf 15772377291)) (node (lf 16175194349) (lf 111063493050442) (lf 16175194349) (lf 16175194349)) (node (lf 3260777) (lf 1062942977796407338) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13745036271621) (lf 864780749122306076) (lf 13745036271621) (lf 13745036271621)) (node (lf 32439284424723) (lf 7379508363183486566428) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215151174) (lf 108858027065352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389501021) (lf 990885382684229640) (lf 8389501021) (lf 8389501021))) (node (node (lf 3422773267) (lf 927851485340483656) (lf 3422773267) (lf 3422773267)) (node (lf 9224227823600260169882) (lf 864793387331960876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1098959680724262932) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 882782498684698636) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 927820693310373904) (lf 10537361555) (lf 10537361555)) (node (lf 113812943986823) (lf 9298059832039456702516) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282160193960349040712) (lf 882810542271004722) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162439) (lf 97863514603556) (lf 3162439) (lf 3162439))) (node (node (lf 15100813469) (lf 1080947480969183256) (lf 15100813469) (lf 15100813469)) (node (lf 120959836651660) (lf 9150512912042392404040) (lf 120959836651660) (lf 120959836651660)) (node (lf 16309182643) (lf 1098993770618060882) (lf 16309182643) (lf 16309182643)) (node (lf 3342709) (lf 891820484265033796) (lf 3342709) (lf 3342709)))) (node (node (node (lf 10403029131) (lf 109962102112300) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412517) (lf 7600923335263932383260) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769417) (lf 1004384090159480844) (lf 66526963769417) (lf 66526963769417)) (node (lf 115457138689183988937637950) (lf 909835981346619400) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182728842672787832836) (lf 1008919577168183374) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8389140509) (lf 1008916274136809516) (lf 8389140509) (lf 8389140509)) (node (lf 140752589668512) (lf 6376063012) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375385) (lf 882786895388770324) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 8264952072126085890064) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 1004413780731969604) (lf 15772246187) (lf 15772246187)) (node (lf 3227987) (lf 120953259130916) (lf 3227987) (lf 3227987))) (node (node (lf 88255274414894044026257412) (lf 8855274908481676066840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302198289) (lf 9298276015816687157320) (lf 5302198289) (lf 5302198289)) (node (lf 16980549813) (lf 120953259155548) (lf 16980549813) (lf 16980549813)) (node (lf 3539327) (lf 990902975675990090) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 90119) (lf 810737552788455440) (lf 120953259130968) (lf 90119)) (node (lf 10847144907794593103878) (lf 8265006119719660945432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510157841) (lf 8265123242996786741326) (lf 6510157841) (lf 6510157841)) (node (lf 8121147447) (lf 1099000919389798492) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 123158389325868) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 7600959364060951412764) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438467608) (lf 1004396184787566604) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2105535) (lf 990902974870536200) (lf 2105535) (lf 2105535))) (node (node (lf 10268876947) (lf 981902377450422358) (lf 10268876947) (lf 10268876947)) (node (lf 11658900732827557789724) (lf 1080977167783411756) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 942183) (lf 14966128676) (lf 942183) (lf 942183)) (node (lf 3244315) (lf 801722100888158228) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230805) (lf 7379562399781945344016) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 9298059833138968330294) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429734148749317144620) (lf 107758515585092) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490135) (lf 1099008059235991588) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 107212584615960) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 8265105198911463276568) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698602707) (lf 8855446081551400173658) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515480) (lf 990868890009567240) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 702640716170477700) (lf 1008905283517022260) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16711606453) (lf 8855446047466539712540) (lf 16711606453) (lf 16711606453)) (node (lf 68725718605853) (lf 1062926485121916940) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 6567707499954620760076) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838921751) (lf 1135030264486920288) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 6862999539014284247086) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 12818513958) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 7305793440084505690132) (lf 3326247) (lf 3326247))) (node (node (lf 1319063) (lf 9298086833846011674640) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 108858027212870) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 9002812842170206535722) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 1008913529116033048) (lf 13221601413) (lf 13221601413)) (node (lf 12953444497) (lf 927827290380140572) (lf 12953444497) (lf 12953444497)) (node (lf 16443482261) (lf 122605478772744) (lf 16443482261) (lf 16443482261)) (node (lf 16846315739) (lf 107756703219720) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 1080966176089964602) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 981883680853491756) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 1004413777510744084) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162371) (lf 76971719835660) (lf 3162371) (lf 3162371))) (node (node (lf 10330573015638421454856) (lf 7379400270195359711248) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1876165) (lf 9297996781644673400884) (lf 1876165) (lf 1876165)) (node (lf 1892455) (lf 1004418177033715754) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 93461307244580) (lf 3375425) (lf 3375425))) (node (node (lf 4362346525) (lf 8264843990133075312664) (lf 4362346525) (lf 4362346525)) (node (lf 14832722117) (lf 8265123235300205346880) (lf 14832722117) (lf 14832722117)) (node (lf 7852679219) (lf 1099000918181838922) (lf 7852679219) (lf 7852679219)) (node (lf 3260781) (lf 909824988243640370) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9740205143286557491204) (lf 1080953531236483100) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133603213631667) (lf 8855247889082935050268) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 6376062984) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345131228) (lf 97862440861704) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013707411) (lf 981894683016511560) (lf 12013707411) (lf 12013707411)) (node (lf 3959857197) (lf 1116994970222805036) (lf 3959857197) (lf 3959857197)) (node (lf 1843423) (lf 122606955348004) (lf 1843423) (lf 1843423)) (node (lf 3522827) (lf 990868890010189836) (lf 3522827) (lf 3522827))) (node (node (lf 14698111123) (lf 1116971880478507024) (lf 14698111123) (lf 14698111123)) (node (lf 127007486173319) (lf 9298086853637220974644) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449976939) (lf 105015306551346) (lf 7449976939) (lf 7449976939)) (node (lf 3195211) (lf 107759119400996) (lf 3195211) (lf 3195211))) (node (node (lf 8265006124671490523280) (lf 7600869289869380583448) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1695823) (lf 9150548940839411433544) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389300) (lf 122610311200856) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3473785) (lf 9002956971651933814852) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286739) (lf 878307490117713936) (lf 1099008059235991640) (lf 286739)) (node (lf 90068884532266470469812234) (lf 7600959361861928157208) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513262256589701136) (lf 9150593980134220103758) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16712130775) (lf 134148204068959) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 138549404860460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16443154581) (lf 8855337961075482624028) (lf 16443154581) (lf 16443154581)) (node (lf 67626072694811) (lf 1004410478438940684) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056383) (lf 6980042760) (lf 2056383) (lf 2056383))) (node (node (lf 10537345173) (lf 1117010366271782998) (lf 10537345173) (lf 10537345173)) (node (lf 516151) (lf 1080981565829988396) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 134148203995172) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 1062930883167961108) (lf 3473695) (lf 3473695))) (node (node (lf 720662262378037388) (lf 9298023783451228373008) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57730333745221) (lf 8043645209526441345082) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177963) (lf 1004423676336767044) (lf 16175177963) (lf 16175177963)) (node (lf 3227993) (lf 1098976173398310950) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 878301993096364056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 9150566928849641881624) (lf 7315234829) (lf 7315234829)) (node (lf 14698569875) (lf 9298239996915272777818) (lf 14698569875) (lf 14698569875)) (node (lf 16712130805) (lf 81366276538376) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301723147) (lf 1135006070465912884) (lf 5301723147) (lf 5301723147)) (node (lf 16711606425) (lf 9298275991627431346204) (lf 16711606425) (lf 16711606425)) (node (lf 12839492374438441861148) (lf 1099000914021089292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8657969217) (lf 666609717644263436) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429659287) (lf 684626311150501904) (lf 14429659287) (lf 14429659287)) (node (lf 1663171) (lf 8855274920576303972398) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 122610311200806) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 9002893894868871446548) (lf 3359023) (lf 3359023))) (node (node (lf 1269911) (lf 8265123208911926280208) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 7896107289032050409536) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 945866978798223434) (lf 16040714415) (lf 16040714415)) (node (lf 3162467) (lf 8707746001783609655338) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617319431) (lf 1134996726496591896) (lf 2617319431) (lf 2617319431)) (node (lf 1974417) (lf 1080949679992438812) (lf 1974417) (lf 1974417)) (node (lf 134155184259220) (lf 14965587976) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846119099) (lf 6979616776) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805715085) (lf 900827140743299136) (lf 10805715085) (lf 10805715085)) (node (lf 138001260109995) (lf 1135006070465789996) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980386013) (lf 122605479329812) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 8117333081340843999244) (lf 3227907) (lf 3227907))) (node (node (lf 87971199107220) (lf 9297861653864642740240) (lf 87971199107220) (lf 87971199107220)) (node (lf 47834057990151) (lf 9150449850652492824628) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 105014769811498) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 882798990016725028) (lf 3547567) (lf 3547567))) (node (node (lf 6509830169) (lf 810731499300421656) (lf 6509830169) (lf 6509830169)) (node (lf 14832722061) (lf 9298167925027583557696) (lf 14832722061) (lf 14832722061)) (node (lf 16846332147) (lf 990907373118521426) (lf 16846332147) (lf 16846332147)) (node (lf 3457393) (lf 1062947375842787378) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2885787659) (lf 98960543219756) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 7379535384781250838556) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 12818645000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703836) (lf 891820483057057800) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013756563) (lf 1080973874818842696) (lf 12013756563) (lf 12013756563)) (node (lf 8389091373) (lf 1008911876090232876) (lf 8389091373) (lf 8389091373)) (node (lf 1843297) (lf 107758515421220) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 990868890815528972) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 9150368766067990708240) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 9298140896832749518900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 1062972119552196658) (lf 7181262891) (lf 7181262891)) (node (lf 3178833) (lf 111056580591652) (lf 3178833) (lf 3178833))) (node (node (lf 417827) (lf 9150395792063801491480) (lf 417827) (lf 417827)) (node (lf 1071978770998051014) (lf 9150566955237920948296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712114419) (lf 129755190755416) (lf 16712114419) (lf 16712114419)) (node (lf 3219847) (lf 1098986069003272260) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 981874338628845584) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 8855337958876459368472) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026216531) (lf 8265123247394833252438) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 1099008066416705644) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997286160605188) (lf 1116999921649516590) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 65424633258023) (lf 8043708243428550230044) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 105012756414476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 1062970465587003400) (lf 1958111) (lf 1958111))) (node (node (lf 10537312389) (lf 1008926176385433690) (lf 10537312389) (lf 10537312389)) (node (lf 1564855) (lf 1080983764853276716) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 122607492284454) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 8707628896098669903892) (lf 3195173) (lf 3195173))) (node (node (lf 990878240020267148) (lf 8265042144118633463824) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973286921) (lf 8265042167208377647162) (lf 5973286921) (lf 5973286921)) (node (lf 16980484325) (lf 1062957277017636932) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 6980042790) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 900827138058944536) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 9298167903037351002136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832787653) (lf 9298276029010826690656) (lf 14832787653) (lf 14832787653)) (node (lf 8389615707) (lf 909808493555515400) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 1116992774085738550) (lf 9731956875) (lf 9731956875)) (node (lf 1482905) (lf 864786790262095916) (lf 1482905) (lf 1482905)) (node (lf 15101305051) (lf 122605478920212) (lf 15101305051) (lf 15101305051)) (node (lf 17249050849) (lf 765688905285795852) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429642887) (lf 8264825971336519286800) (lf 14429642887) (lf 14429642887)) (node (lf 1459205866317692932) (lf 9150593962542034059310) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7315693637) (lf 129757338239014) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 81370840498196) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 9298167898639304491024) (lf 1237135) (lf 1237135)) (node (lf 14698537163) (lf 9150485886046581620800) (lf 14698537163) (lf 14698537163)) (node (lf 7584194665) (lf 122609103208522) (lf 7584194665) (lf 7584194665)) (node (lf 3178857) (lf 1062942977796276266) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 13355901063) (lf 13355901063)) (node (lf 30240126951443) (lf 8855220867485170778140) (lf 30240126951443) (lf 30240126951443)) (node (lf 1761367) (lf 107764957872136) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 891806189405683720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1812111379) (lf 1135012670153392192) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078634) (lf 1008906378532012076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810589) (lf 122605479460884) (lf 1810589) (lf 1810589)) (node (lf 3318163) (lf 801717706465624076) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 837748699420786704) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821732469624815622) (lf 8043681235024925491252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1098983323848310826) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 1062942977795899428) (lf 3260741) (lf 3260741))) (node (node (lf 10805813401) (lf 963853888912719896) (lf 10805813401) (lf 10805813401)) (node (lf 15906414733) (lf 8043708267617806041160) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 122609640210514) (lf 16577880243) (lf 16577880243)) (node (lf 3228021) (lf 1062947375842918450) (lf 3228021) (lf 3228021)))) (node (node (node (lf 5033517067) (lf 102259078152236) (lf 5033517067) (lf 5033517067)) (node (lf 3557187605) (lf 8855274910680699322396) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882121) (lf 134153237331976) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007735) (lf 107759119400968) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 1135017070347386952) (lf 1220629) (lf 1220629)) (node (lf 8389140533) (lf 927851479636181036) (lf 8389140533) (lf 8389140533)) (node (lf 123709958095008) (lf 115461539381284) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277077) (lf 9003074034455920082956) (lf 3277077) (lf 3277077))) (node (node (lf 51129505521685) (lf 7600869285471334072336) (lf 51129505521685) (lf 51129505521685)) (node (lf 4899528773) (lf 9150666023434607001652) (lf 4899528773) (lf 4899528773)) (node (lf 15906726059) (lf 891820484734795844) (lf 15906726059) (lf 15906726059)) (node (lf 3293521) (lf 6980042788) (lf 3293521) (lf 3293521))) (node (node (lf 10773348927599370608674) (lf 7084387477402337886232) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8781650092016033906830) (lf 9298167929425630068808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 134148203995224) (lf 16712114405) (lf 16712114405)) (node (lf 3383707) (lf 1062958370959196230) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 1116999919636250640) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 8855364980474223640600) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470404365078690807826) (lf 8855446079352376918102) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621122649) (lf 801717702841434120) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 86321394720901) (lf 864790095440904244) (lf 86321394720901) (lf 86321394720901)) (node (lf 16577388723) (lf 8265105201110486532124) (lf 16577388723) (lf 16577388723)) (node (lf 9224371956382669815962) (lf 1004423672578670604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 1099008059235991560) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237015) (lf 1080987066810892384) (lf 1237015) (lf 1237015)) (node (lf 1581217) (lf 1135030259721961516) (lf 1581217) (lf 1581217)) (node (lf 1990891) (lf 111063492804646) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 801722103438393364) (lf 3326245) (lf 3326245))) (node (node (lf 221207) (lf 7896134284241535614992) (lf 221207) (lf 221207)) (node (lf 13490503876) (lf 8265105217603160948794) (lf 13490503876) (lf 13490503876)) (node (lf 7449731119) (lf 1098986069003329604) (lf 7449731119) (lf 7449731119)) (node (lf 3277149) (lf 1098999263142838310) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2483200005) (lf 981891931351760920) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260750) (lf 810733698323677212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14161584277) (lf 12818645087) (lf 14161584277) (lf 14161584277)) (node (lf 16980599027) (lf 1062930883167813640) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 900827140340645946) (lf 13892706443) (lf 13892706443)) (node (lf 2040001) (lf 864790088797028396) (lf 2040001) (lf 2040001)) (node (lf 16980353243) (lf 882810540257738772) (lf 16980353243) (lf 16980353243)) (node (lf 17248952545) (lf 76972793561100) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945329673) (lf 702640709660016656) (lf 48929945329673) (lf 48929945329673)) (node (lf 1646789) (lf 6863008549512073887796) (lf 1646789) (lf 1646789)) (node (lf 6778560549) (lf 882810541734133802) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 8707854076080038838292) (lf 3424567) (lf 3424567))) (node (node (lf 1826959) (lf 7084252369413516525592) (lf 1826959) (lf 1826959)) (node (lf 14698504331) (lf 8265069192104676802624) (lf 14698504331) (lf 14698504331)) (node (lf 17248952557) (lf 122609103339594) (lf 17248952557) (lf 17248952557)) (node (lf 3309929) (lf 9003074050948594499626) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40133852274697) (lf 878307490923020316) (lf 40133852274697) (lf 40133852274697)) (node (lf 63225878470707) (lf 7600869292068403839004) (lf 63225878470707) (lf 63225878470707)) (node (lf 103366625961301253300994070) (lf 111063492804616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672658419804) (lf 93465468026888) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5570256915) (lf 927851487487967304) (lf 5570256915) (lf 5570256915)) (node (lf 4362559541) (lf 900822184887795756) (lf 4362559541) (lf 4362559541)) (node (lf 794719) (lf 1099000914557960212) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 882782499758440460) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 963849490866208784) (lf 10537361547) (lf 10537361547)) (node (lf 127008023060679) (lf 7896134304032744914996) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757368004680) (lf 1004410480989077554) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211591) (lf 1098976173398310948) (lf 3211591) (lf 3211591))) (node (node (lf 10805780625) (lf 1116976278525018136) (lf 10805780625) (lf 10805780625)) (node (lf 129755929673868) (lf 9298086864632337252424) (lf 129755929673868) (lf 129755929673868)) (node (lf 9224480056519836713138) (lf 1098993765584724050) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3252619) (lf 891820485338775620) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11476770955) (lf 109964249595948) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 8265006121918684200988) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287234073) (lf 105012755988492) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105595) (lf 108857557303304) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931263069331474) (lf 1008919579315667022) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3557138461) (lf 1080973869248479276) (lf 3557138461) (lf 3557138461)) (node (lf 843877) (lf 14965997604) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 81369766330388) (lf 3424537) (lf 3424537))) (node (node (lf 6241361941) (lf 8855247882485865283600) (lf 6241361941) (lf 6241361941)) (node (lf 5973286983) (lf 9298023804341949300790) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023324234301610) (lf 945863686705791044) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277139) (lf 1062970465587003428) (lf 3277139) (lf 3277139))) (node (node (lf 30239724199943) (lf 9150422813661565763608) (lf 30239724199943) (lf 30239724199943)) (node (lf 7584096335) (lf 8043744299713359953998) (lf 7584096335) (lf 7584096335)) (node (lf 16443547829) (lf 122610311299164) (lf 16443547829) (lf 16443547829)) (node (lf 878285499884830736) (lf 1062960569982451786) (lf 878285499884830736) (lf 878285499884830736)))))) (node (node (node (node (node (lf 155655) (lf 878301992559493136) (lf 1062970465587003480) (lf 155655)) (node (lf 10847144912192639614982) (lf 8855301930079440338968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7583899665) (lf 9150566958536455831630) (lf 7583899665) (lf 7583899665)) (node (lf 7986667575) (lf 129755190755432) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 131952334995500) (lf 13624500363) (lf 13624500363)) (node (lf 12148170901) (lf 7896107269240841109532) (lf 12148170901) (lf 12148170901)) (node (lf 51133398278219) (lf 860285394758287372) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 111057654333448) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626131) (lf 981902379597906006) (lf 99516339626131) (lf 99516339626131)) (node (lf 11658900736126092673052) (lf 1117005965339246636) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 942187) (lf 129755190755364) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 882786895388786708) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 7600923328666862616592) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973286981) (lf 8265123229802647207990) (lf 5973286981) (lf 5973286981)) (node (lf 13429788193594314407980) (lf 122608700555332) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3539287) (lf 93465468026918) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597579) (lf 878297595049787416) (lf 1597579) (lf 1597579)) (node (lf 3020201997) (lf 9150548914451132366872) (lf 3020201997) (lf 3020201997)) (node (lf 16309215443) (lf 9150593986731289870426) (lf 16309215443) (lf 16309215443)) (node (lf 13872496543863466164312) (lf 76972793364488) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1171471) (lf 1008913530995081268) (lf 1171471) (lf 1171471)) (node (lf 1581239) (lf 9150593952646429409308) (lf 1581239) (lf 1581239)) (node (lf 68725987057693) (lf 1062972117002059788) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 7231790286609372577804) (lf 8658034785) (lf 8658034785))) (node (node (lf 10268893331) (lf 1135039058432458864) (lf 10268893331) (lf 10268893331)) (node (lf 680003) (lf 8264952088618760306734) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 6376063014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 7453367392674450538516) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 8265105194513416765456) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 9150593969139103825978) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 122608834773062) (lf 16040943791) (lf 16040943791)) (node (lf 3490145) (lf 7453367404769078444074) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 1116976278524944408) (lf 13221666949) (lf 13221666949)) (node (lf 16174669969) (lf 963856087935975452) (lf 16174669969) (lf 16174669969)) (node (lf 16443285653) (lf 12818087944) (lf 16443285653) (lf 16443285653)) (node (lf 16846315707) (lf 108856349065224) (lf 16846315707) (lf 16846315707))) (node (node (lf 1140973577) (lf 1116994973108994106) (lf 1140973577) (lf 1140973577)) (node (lf 3959840811) (lf 1008905279020367916) (lf 3959840811) (lf 3959840811)) (node (lf 1843421) (lf 1004418175557320724) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 990868890009780236) (lf 3187075) (lf 3187075))) (node (node (lf 10330573015638421438472) (lf 7600761199080276983824) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613957) (lf 7379562419573154644020) (lf 1613957) (lf 1613957)) (node (lf 7047274567) (lf 105014769680426) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 5905891364) (lf 3440961) (lf 3440961))) (node (node (lf 6509830173) (lf 8855139800492854706200) (lf 6509830173) (lf 6509830173)) (node (lf 15906463941) (lf 9150566950839874437184) (lf 15906463941) (lf 15906463941)) (node (lf 8255332435) (lf 115461539430482) (lf 8255332435) (lf 8255332435)) (node (lf 3309933) (lf 945853784188928050) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 9150395794262824747036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 14965997576) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606975724) (lf 97863514603528) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161191059) (lf 1008916278633300040) (lf 14161191059) (lf 14161191059)) (node (lf 3959857181) (lf 1135009369000722476) (lf 3959857181) (lf 3959857181)) (node (lf 1827035) (lf 105015306240036) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 76972793987084) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 1134986279256424464) (lf 12550627467) (lf 12550627467)) (node (lf 127008023044231) (lf 8265105214304626065460) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255283307) (lf 122607492595762) (lf 8255283307) (lf 8255283307)) (node (lf 3244363) (lf 1062957271447273508) (lf 3244363) (lf 3244363))) (node (node (lf 303139) (lf 7896017195049270280216) (lf 303139) (lf 303139)) (node (lf 5302214727) (lf 9298122893429356281928) (lf 5302214727) (lf 5302214727)) (node (lf 13724918087124272316468) (lf 12818645080) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3506553) (lf 990899676335767620) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827137522073616) (lf 1062970465587101788) (lf 77978150488493595035746308)) (node (lf 102816082649227) (lf 7896107267041817853976) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271052682723344) (lf 9298167932724164952142) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16577880279) (lf 134155384815720) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652990688889487364) (lf 810743601377476654) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134152566751380) (lf 9150485866255372320796) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608357357961242) (lf 909804096918732812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 129749620555784) (lf 2023663) (lf 2023663))) (node (node (lf 10268876933) (lf 1117010368419266646) (lf 10268876933) (lf 10268876933)) (node (lf 516143) (lf 1117010363385823276) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 134155384815652) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 1098959680723795988) (lf 3490079) (lf 3490079))) (node (node (lf 8117288054694580748428) (lf 7600959357463881646096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933166948361) (lf 8265006138411358617658) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484331) (lf 107764958167108) (lf 16980484331) (lf 16980484331)) (node (lf 3277145) (lf 107758045659174) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 837759151089598488) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 9298140881439586730008) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 9298276025712291807322) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249018101) (lf 801722100888010760) (lf 17249018101) (lf 17249018101))) (node (node (lf 3154239495) (lf 1135014320561684532) (lf 3154239495) (lf 3154239495)) (node (lf 1581237) (lf 810743593928343596) (lf 1581237) (lf 1581237)) (node (lf 1567320846287716380) (lf 105013292859412) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8657838145) (lf 8707529812508821061644) (lf 8657838145) (lf 8657838145))) (node (node (lf 12282159251) (lf 6862873421732043227152) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 9150422825756193669166) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 12818645030) (lf 7047258181) (lf 7047258181)) (node (lf 3440943) (lf 891794097059708948) (lf 3440943) (lf 3440943))) (node (node (lf 1269903) (lf 9150566924451595370512) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 8043681241621995257920) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 1004418179181199434) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195235) (lf 909820590197129258) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764803079) (lf 85764860043292) (lf 4764803079) (lf 4764803079)) (node (lf 131954281660560) (lf 1116978477548273692) (lf 131954281660560) (lf 131954281660560)) (node (lf 134154513055892) (lf 105014769303560) (lf 134154513055892) (lf 134154513055892)) (node (lf 9298289549712696230074) (lf 129749620129800) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970662170764) (lf 927848738507571264) (lf 87970662170764) (lf 87970662170764)) (node (lf 138001260109979) (lf 837769590141796396) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304989) (lf 1004423673115541524) (lf 15101304989) (lf 15101304989)) (node (lf 3252619) (lf 765688909446594572) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 783705503087034384) (lf 1269787) (lf 1269787)) (node (lf 56630687883271) (lf 9298023803242437673012) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911047) (lf 122606955855914) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 93464394285092) (lf 3178821) (lf 3178821))) (node (node (lf 4362346513) (lf 837753097467297816) (lf 4362346513) (lf 4362346513)) (node (lf 15906463885) (lf 9298239982621621616704) (lf 15906463885) (lf 15906463885)) (node (lf 16443662547) (lf 1004423677276291154) (lf 16443662547) (lf 16443662547)) (node (lf 3482023) (lf 1098976173398622258) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033271307) (lf 100066497314860) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273685835922) (lf 7600896313666168111132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348809) (lf 6980100104) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609204256988) (lf 909834881834975240) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14161240211) (lf 1117002669690388552) (lf 14161240211) (lf 14161240211)) (node (lf 8389091357) (lf 1080969471201902636) (lf 8389091357) (lf 8389091357)) (node (lf 6510321753) (lf 122608700391460) (lf 6510321753) (lf 6510321753)) (node (lf 3326221) (lf 8707854071681992327180) (lf 3326221) (lf 3326221))) (node (node (lf 1946378261) (lf 9297942718657935556624) (lf 1946378261) (lf 1946378261)) (node (lf 8486466154191170060422) (lf 8855446060660679245876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 1098983324385181746) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 111057654333476) (lf 3211601) (lf 3211601))) (node (node (lf 1400995) (lf 9297969744653746339864) (lf 1400995) (lf 1400995)) (node (lf 999912930287337614) (lf 9298140907827865796680) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549875) (lf 129749620613208) (lf 16980549875) (lf 16980549875)) (node (lf 3416479) (lf 1062957271447568452) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 981891930814890000) (lf 1335429) (lf 1335429)) (node (lf 1053944578863022218) (lf 9150485864056349065240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618214931) (lf 8855419057754612645974) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 666609712007053320) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720907) (lf 1135002774548742190) (lf 86321394720907) (lf 86321394720907)) (node (lf 11437512784544503578646) (lf 8265069172313467502620) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8191345281055680184474) (lf 76972190007308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 1098999263142838280) (lf 1958079) (lf 1958079))) (node (node (lf 12147990677) (lf 1080983768276009050) (lf 12147990677) (lf 12147990677)) (node (lf 1564847) (lf 1135026961187029036) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 107764957872166) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 9002776801278559600660) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489035404) (lf 8855337954478412857360) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7047028745) (lf 8855337977568157040698) (lf 7047028745) (lf 7047028745)) (node (lf 1135039063399416036) (lf 1062957271447494724) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490139) (lf 129749620555814) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 927848735823216664) (lf 1409392645) (lf 1409392645)) (node (lf 11745452175) (lf 9298239960631389061144) (lf 11745452175) (lf 11745452175)) (node (lf 16443482323) (lf 9298276037806919712880) (lf 16443482323) (lf 16443482323)) (node (lf 8389615675) (lf 81369766199304) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 1116999922186387510) (lf 9731956871) (lf 9731956871)) (node (lf 2039989) (lf 1008901980485435436) (lf 2039989) (lf 2039989)) (node (lf 139103322218715) (lf 1004396185324437524) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050817) (lf 882782497342259212) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429905047) (lf 8855121781696298680336) (lf 14429905047) (lf 14429905047)) (node (lf 11953940559313576148996) (lf 9298167915131978907694) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 134153237332006) (lf 7315693605) (lf 7315693605)) (node (lf 3227955) (lf 1062930883168370708) (lf 3227955) (lf 3227955))) (node (node (lf 1564823) (lf 9150666003643397701648) (lf 1564823) (lf 1564823)) (node (lf 15772278987) (lf 9298059838636526469184) (lf 15772278987) (lf 15772278987)) (node (lf 8657969257) (lf 990902975072010314) (lf 8657969257) (lf 8657969257)) (node (lf 3211625) (lf 990885383489945642) (lf 3211625) (lf 3211625)))) (node (node (node (lf 108861718642823) (lf 810737553593761820) (lf 108861718642823) (lf 108861718642823)) (node (lf 32439150206995) (lf 6862999529118679597084) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 107758515421192) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566573) (lf 909820588183601160) (lf 8389566573) (lf 8389566573))) (node (node (lf 3422724115) (lf 1135012667535679552) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078618) (lf 1080963973643681836) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353181) (lf 1062930883168428052) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 8707664920497642422284) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 864770297587662864) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 8265042163909842763828) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820872) (lf 1098971775352168490) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293509) (lf 97862440861732) (lf 3293509) (lf 3293509))) (node (node (lf 10805813393) (lf 981868287690637336) (lf 10805813393) (lf 10805813393)) (node (lf 15906611341) (lf 8265069196502723313736) (lf 15906611341) (lf 15906611341)) (node (lf 16846315731) (lf 1062964968028889170) (lf 16846315731) (lf 16846315731)) (node (lf 3277173) (lf 1098976173398753330) (lf 3277173) (lf 3277173)))) (node (node (node (lf 80396297311661228071944203) (lf 105564055535660) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7852171315) (lf 9297996768450533867548) (lf 7852171315) (lf 7852171315)) (node (lf 48934106505241) (lf 134148203995144) (lf 48934106505241) (lf 48934106505241)) (node (lf 974943) (lf 1062957271447273480) (lf 974943) (lf 974943))) (node (node (lf 29139004497941) (lf 963883580894396494) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362444829) (lf 963880277192015916) (lf 4362444829) (lf 4362444829)) (node (lf 1153045214564941984) (lf 122609640030244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 765693303332306964) (lf 3293461) (lf 3293461))) (node (node (lf 51129505521677) (lf 7896017190651223769104) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933166964805) (lf 9298239976024551850036) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 909834889686761540) (lf 16040943787) (lf 16040943787)) (node (lf 3342673) (lf 129749620555812) (lf 3342673) (lf 3342673))) (node (node (lf 10773348923200854310916) (lf 7896044216647034552344) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510207049) (lf 9150666034429723279432) (lf 6510207049) (lf 6510207049)) (node (lf 16712114357) (lf 134155384815704) (lf 16712114357) (lf 16712114357)) (node (lf 3441023) (lf 111057654448202) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335431) (lf 1134996725959720976) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 9150512885654113337368) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512451469747699730) (lf 9150593984532266614870) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077785) (lf 882782497342062600) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731940485) (lf 900827139937992756) (lf 9731940485) (lf 9731940485)) (node (lf 1107989974220161174) (lf 8265123215508996046876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 105012756545548) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 666609713080860684) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691192343) (lf 1080987068958376032) (lf 3691192343) (lf 3691192343)) (node (lf 2105537) (lf 1117024657037197356) (lf 2105537) (lf 2105537)) (node (lf 1925315) (lf 122609103093798) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 801722104512135188) (lf 3162407) (lf 3162407))) (node (node (lf 778263) (lf 8043708236831480463376) (lf 778263) (lf 778263)) (node (lf 13490503876) (lf 9150548933142830039098) (lf 13490503876) (lf 13490503876)) (node (lf 16175194347) (lf 1099000917779185732) (lf 16175194347) (lf 16175194347)) (node (lf 3318163) (lf 129749620686886) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 1008889885857439768) (lf 4630683653) (lf 4630683653)) (node (lf 1581231) (lf 837755296490553372) (lf 1581231) (lf 1581231)) (node (lf 16443400341) (lf 105012755791880) (lf 16443400341) (lf 16443400341)) (node (lf 16980599019) (lf 1098959680723648520) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 963872585778118714) (lf 11745222791) (lf 11745222791)) (node (lf 16711688345) (lf 900818886352863276) (lf 16711688345) (lf 16711688345)) (node (lf 14832853149) (lf 1004410478975811604) (lf 14832853149) (lf 14832853149)) (node (lf 17248952513) (lf 1062926485121433612) (lf 17248952513) (lf 17248952513))) (node (node (lf 48930482233353) (lf 6420169578360718196752) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369576645) (lf 9297978767246163886132) (lf 15369576645) (lf 15369576645)) (node (lf 16443613413) (lf 882798991828877354) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 1062930883168501780) (lf 3506487) (lf 3506487))) (node (node (lf 8191210140627507527822) (lf 7379400274593406222360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 8855365002464456196160) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 1062960569982378058) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342697) (lf 882803389405626418) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9739988966106397196292) (lf 900827138327379996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 92487031301390908245950482) (lf 7896017197248293535772) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 122609103093768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245805) (lf 1062942977795899400) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570453523) (lf 963880282359513160) (lf 5570453523) (lf 5570453523)) (node (lf 4362559533) (lf 927843783054671916) (lf 4362559533) (lf 4362559533)) (node (lf 778331) (lf 12818104356) (lf 778331) (lf 778331)) (node (lf 3227913) (lf 8707745985290935238668) (lf 3227913) (lf 3227913))) (node (node (lf 12550643867) (lf 981863889644126224) (lf 12550643867) (lf 12550643867)) (node (lf 118210990497927) (lf 8265069185507607035956) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860044872) (lf 1004411580500721714) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3260743) (lf 891820483057057828) (lf 3260743) (lf 3260743))) (node (node (lf 15100813465) (lf 1134990677302935576) (lf 15100813465) (lf 15100813465)) (node (lf 129757137682572) (lf 8043744296414825070664) (lf 129757137682572) (lf 129757137682572)) (node (lf 2007157) (lf 1099000918718709842) (lf 2007157) (lf 2007157)) (node (lf 3375481) (lf 909834882774548548) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13624254603) (lf 117658683621420) (lf 13624254603) (lf 13624254603)) (node (lf 3557072917) (lf 8855301932278463594524) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769369) (lf 122604942032908) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105591) (lf 108858631045128) (lf 2105591) (lf 2105591))) (node (node (lf 10182836929063844724740) (lf 1080977171206242382) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8389042221) (lf 1117002666804314156) (lf 8389042221) (lf 8389042221)) (node (lf 876645) (lf 120959097602084) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 81370840072212) (lf 3490073) (lf 3490073))) (node (node (lf 6241361933) (lf 9150395787665754980368) (lf 6241361933) (lf 6241361933)) (node (lf 7047028807) (lf 7896107283534492270646) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 945863680263340100) (lf 1941613) (lf 1941613)) (node (lf 3293523) (lf 1098999263142838308) (lf 3293523) (lf 3293523))) (node (node (lf 56628540203047) (lf 9297996766251510611992) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510206993) (lf 8265105228598277226574) (lf 6510206993) (lf 6510206993)) (node (lf 9298276040563618513076) (lf 1062970465587028060) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 878287698908119056) (lf 1098989367538286666) (lf 878287698908119056) (lf 878287698908119056)))))))
set_option maxRecDepth 524288 in
private def p27231 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e063fa87808e771fd439d47b18f961f5a3cec7cb0f391e3e3e5878e8e831f2c3a046d78fba1b5a3cdc7dd0f351dc63ee87708ecf1f743b346e98fba1ba23c5c7ed0f151dbe3f6876e8e1f1fac38741598fd60562362c7eb0d891de63f587788cf71fec33d47af8ff219ea3d6c7f70cf51c463f9867a8a131ebc284470f8f5a1422386c7b30a111c2e3d8850883431c3c0d047058e1a0682381c71103411b9638581a082b31c0c0ac46d78e0a056203bc6e500ed003e36b800e8da71b4c00746cd8d9a003a364c6c9001d1b16362800ea0eb079c2999074891f137c247445b89c2116a22fc4e108bd1176270845c88c3138423043ad864a0eb21d8c32507610eae19283aa88430c9c21044f189ba13c2871c1ef21cd437e0e990e2a1af0c4c86f503d89ce40f227dc4e509f5434e34490d2a16b13a485a50d183de435a865c31321a142be05090caa10b1abc84250a58ada42ba05fc0bf214942462ed9090a0ab0c8482a50638a6e418a840c1db21010d5619183548c970c4c3255021898a408211ec31704790fd627583f4842307bc108421583de0852109c1ef04251256273849487870cb41e1501d83e240721f7c4eb07dd0fb627583ec87e713ac1f9429f862a0a7a16dc31305b50b5618982d485a70c4c169421783de085a133c1f104cd09ae0f8826a88670cbc219436f86560dba236c4e908d911ae274846a88d313a4234426f83e209ba134c1f104d109b60f8826c843307bc10c437186560dc21b6c32b06d90da6195836886d70cac1b5446589d21192233c4e908cd407e2d1901e893b139c24e449989ce126224bc4e7092d126e273849a89eb139427a44f389ca13ca27cc4e509f143160f790c4a09f13a4827419783e2065a87ac1410f4a1bf63f186fca1e704340a647098e120682878c0d9215143be28b85fe8f0b1ea43c2473d8fc61cf2876c5e706721d5c3ec50eb81ae42a2874c1791d91439e11b80810429439637b87d8817702fc05d802c86730c8419c50e389ba1abc27844f7899213da870c641098a19a286fc64305a943762d0859f0a4d1f863f187e09c73389c0bc8e3a9c2f38e40be817f1c2d38e671c81791c4942a6190803f01fe42a419c50db865e0ca422750d989d2184c1ae846aa1af0cb42bd8526a1ab010c81d4ec79e1205e476342d786260b5a395c7430e55434e340856f0cd5097e0f6825ea1a3190c16b50838d66420a867c55d00ca43363de86e18f3e1b82865c1d709b2431a16cc31305b14326189864305b1431e0af8192a18b15ec0438216a16f42dc86050c38a5e15722d3c5ab0b4e149a860c1eb00da083227dc6bd09f542fe85f8fe9070a3f6a363c2250d8d42fe1c8837b1fe542f62408be0a17711e4239847717e542e61c8852f067142de81786e6a16b04b423450b380760cea858c1a3035a0532857c1eb00ea083219dc53506751b1e29a856b064207ac036803b0d8d1d5e3cf8756a15b412c07f46f78f3e1bda855c32102f6415483f90a98eb21be63a186f8a14f1a24345835707d9429634686890479428e36084f8a1431adc335509f8b360c3c0548234a13b01b4834509b8a66195c2c45099865613ac2748370a12f1b0484b47358fd61cd284bc4e503c613ea84ac1dd212702e4067509181e210ca14bc30d052d0cde01a833700c2423e36e8750a10b0c2c842508d806a0cda396c7f50e59422e0d481bb019d1c1e3f787068c7b18fc31e8526a1131904262866a87e313ac06183f0a10f1d243d3c7a90f4d42160e9831aa107167c34c508189ca132c27b41978bb603c41354195832a068c0cb507f84fa035c080507d8a6207e21aac54d00a20d5283dc1f720f3018c83bc7150dbb1fb436e5075850208a40fd507382720192838c6b30cc941be2c3906da0b21c5a37dc7810fea1bea367c1f70e2e1b3c3749068a0d719542c45069805e419e064808e8f871d4c2da86cf0f861612199c3210665419632a85e8a0c7079c01c822b03f541862b48584a0bf0c8419d505d866e162482dc75320b31f743e150578cae17a236ac7570daa1c9e38d81f68da31b443eb85e88d8f083439386c70e9e0cea3b1c7630fd61d3a82ac539007e0cea829c0d90201414629d828503f5413e30b813708d14136080904b8e321bd63e586f4a093023c2008584a08f1d8c3f586e6a08b05ec04a50438242180c0a290418c5240fe37f87a90fcd40f63208498a07701f4052458b89ca13ea2c3c58b09fe161a81cd0390296046a81cc0e1037e052408d50378ad21622325c64b05a940c6281855a81c7046c01180e1019a0292070c0e301c206fa38fd0310e3d0fc62d683f08cdf088c7a8466d8cda19f4337501b83e20a2c80d472589d60fc236cc6d90e4940d63f587628eb71b1c3ad50338eb640c63f587b4a05f1fac393475d8eba1d927d3c56b0ad23e9a3bec6d10ef91ede2a383528d971b2c3db502d8aba14142f1475d8d961d72815c7670fba1dea814c7630fd61f02390c7ed0e41409e3f5871e8e531f7439450258a921572099c131026a00b2097c133025e00b2811c129024e00b2810c64102c2126280fc4e7076a0fc280ec28701ca09aa80dc0e50ba209aa80cc1a5035a064a80bc1a7035e064a0fbc1e703ed4056342867d02be0b5a19ac32106693a7e80a9017005e00cc74f5017a02a38b401c8e16a02b00c401b803d1c31) (q (ReplayFast.packedGroup 6 0x29a28f7cd2f0d0a1a4c2238d371a4a18c48f6c61f12fd47ae03e8210a3d303fc82587a8a3cf00f48f2c0ff209607e28f1c4471a6d47860208c10a3bf172406f841ea3bb27ac4f484a113dd47461898315062209a4133916b0ba203446598d37050a00f429d81f90e361c6437b87b101fe47448edc13923b3186c16151d79a6608ac64051d5858e34428e9c5c50bcd4746189831504d217042e885e71a6d473e189831501a2035c1338d12a35311e48d451cda39a473c5eb84011329473e20483fd131d47364cb8bd907fe2fc28e5c0410daa0cca8e4d1c9080a0fdc4ce51c9934e0fec5ff45d58bb217528e3c03d03e5471635e90a2a387069c39251bf89aa29ac8e18b410bf646fa8e1c4d514d60bf456d51c1825a05328dfcb9306062b6a8dec0a103ae064a8ddc38d218546e6032907703f146de026803500ca423c19a51b582d6193424c51b3816a02dc01651b18996423635d908ca35f077c27b47dd83c61f728d6c615053d46ae35d858aa3530484301845ea34f09442ef828e982314f419c4bdb9822100c1fe8bdaa34b100c1fb8a98a3470ff454651a197de100c616519f823e181414c50bd983e28cc50984751449307e85d90bd183d465658d8afb090227628c9d1932329467623e847b13913aae0be817f1d552c5e8ce8b17094629428cec4a1094e29228c9c47d2325466e09b846ca33312844e55197839a05128caca1717ca11fc5074a1788e211cc50b519388f611bc51340ef8c061892075c0ef01d606fa8c8c42508c9463e189815f037d0d6e06085a306b546360af82d8a3171354051834707c5017602e9142a1e7075482890f2a2db1354891916d005930465fb83f71821455610a85a522a946262d680c307e5461e1f880c30b5a431411e518580fa46028c1c3cf07e146062ba8214a2ff1364335517d8b2616fa8bdc15f21951cb60e7909f0d5a1cb48bcc745063545de0d790e305b145d6092860703421cfc14b410f820a043c0165173884a11a28b8c04d040d45be02e8144a2db056c084818ea2d703941335169826e11aa1dec3bd084a459e3438498a2cb0cbc1968496a2c7082c84f516182be0642828c4d5035a04a409390f9224641421dec425092e11a41de8132a2bf0ed433e86812297126c890c1af0e492e8e31b863517452de637e86e496eb010c0524b71835e126a5b1c6cb0a112d36212904e9597023c377875894cf1b2c3a8497f94ce457c4bf4a6794ce2b2c5bc4a6794ce452c5b18b7522422dc2565cb6315960be41258b4ca127075c849515f94ce075c8a580a122bb405c0674b7583b644ba5b1cb7522ba25fc8af8b63224a299a8afca6703ae452c1fe84f516e145768a58a6708122dc48adc1db09e9452e26a8a66a263078427a4a67a2962d348988a66a2b3104c22551578dfa1d1c18d51558af61c928a9c6b30b2619ac34485bea2431acc89051518d7a13ca8a7c3b509ea13cc0d1867d0935452e124897f2296102484b8b70a29b1e0c3d2435b86b60fca8a5c24b16e9452622383e2a28f134c1f15145a23a0ce20aec15b02ba00b28a1c11f028945060af90c8a27f056c0848190a27b19fc343866aa277183c34c45d58baa1a6289cc1d9218d44de2ae91358d961c52899c42509321a1c23444f78d6a13da898c2f7159544be35e84f8a25b15d4109512b8d7a4202894c33d07b1449e19e83a2885b407c1da80c1017a125c216802c89a31ad426850fd82c243f2892c1d70142424a891c0a3022a063a266c6b5099a13ca890c3ff16c6164c822509d8d6a427288fc1f9223b1c743ac511b8c9a127288cc46f0696445e3039115824a1182889c3a507bd4446765822b1f69443e2f78664a21b0cf41ce510b867a0f72884c1a7036a0532883c213042243142c6809b07bd44160b0849aa20706bc067510182a6129431a8490a1ff076c26584f4a1fb0ed424d50fb8456418c8368588a1f30754086818ea1ef0ed41f850ed876a05ac326849aa1cf0cf41f144d189a2423285cc5950bf219923e8c74b0fa142ae362874ea147078427c509d83c213da846c1db09f11bfe37f8748a107077c27c507f8efa1d52395c72b0e1941f6369870aa0f706843d7506b8b460fca832c53921d941760ea90f2a0a3026c01650458b4616fa821c35708d540b625384f081c7010c07147fb864241723fcc52d20590cde19083368fef00cc83d47f588f2410a3f9c03720891fbe29990648fdb14cc83544f789ca13da3f5c03521711f8e31f90828fbb1394851433b86420cea3ebc32121191f3e01f90aa8f9b089484e47b786461eda3e5c03d20a11ea60f3907c8f3f00fc83f47978c1618c20f9c1e703e50c6e185831a846b0c3c11a420d83d608321d9c32507650d46191835085330c3414c420783d2081a101c1e9040508160f48204875f0c941d741f983ce07e20fac1e703e907ee0f381fa84c307b4130474d807e0cd220fc327083d0d4e191835288370c9c20d4423864e108a20ec3270839124626f84908e071d3438140778e9a01da3a5c74d0e951cce3a687328e031d3438041a18f5206823a1c7a90f2d1bfe3d486fe801f1d0c007471d8e861c72377c7430ddd1b8e3a186e28da71e7c36947918f3e1e423bac79f0ee91bb63cf86ec8eff1e7c3bf47b38f9e1f32398c7cf0e611e0e3f187828f2b1fbc3ca47118fea1c423c9c7f50f25) (ReplayFast.packedGroup 6 0x33d46758caf035206c414192511a66341c1eb8cff032219640be8a68a4a31a3434291d98cce0f5c3344d33807e0c4c18882830cae49245a28b4f0fb20b846994c3da4a21f623a1d02704091246248852d0a72363a248c0710e86342a038c25100e214f429d920f0512366a038c491248e47649058cd11ba2495461e804100e149563a18e0aa4a715ac2c252518eae4152927c0411a6d376e0688dda80e30a1403847e7809a0e2c910474386260c542e8828904d112468ec8d8e80e307e42e180d9064e02ac0f483090e261c6c38c87790dee1ec420f842120a603fc2f385e908f2180c0908635094a054c0e0869d0c521fd43f3804d0e860684362807109214936142920ea49705b405252498b86415a923c313062a0a1c8b5520d86260c5c9065245871631d28f4c04d00c94766189831523d201048ec916b04e249128ecd1e9248e010419080ab0a920c541888c43009a0e443f587590ea21b8c38e86cb00ca1ea4861813904e24762923d1e904fe0104922c7a90e361d5c61c521ba33e1c6a8f4c25106260c548f4827122d6483c1428cbca3d332248f481f523fe486a8f4cc550e2a1b2c38d86e10156152418b8311009a00cc1cb91e8a4870c4c18b85752419490611581f6a47f15ac3f6523d8e3a07d291dc1f5247341b42c252378b0a47d43e452338a8e16d49195235862e0c44127523386fe156a918c063219a156a917cc89043a34f28f1c6ed20d136ee2b585691a9a478c6dd522d8ece1ee2915c5470ab51d763ae83aea453036407f52278caa1fea903c65b240d48960208035188d376e06c8313062a482c13785d11bb5488e036806f1a7a478c6bb5221806a0ce484780628e5715b439590a4a43f487c298852f19d5487e6c7853d1a05487639e86e4a437086c69e521986260c54072826ea42f04840779215a07e0502909c51d0bfd48460209145a28a07e2907c313062a366c8fc8d5aa41b01f410c51fd80da023a8fac71d03ed47a6031855b018a16c412751e386260c5c8eac57b010e08628bcc7850f5d2d8e5b1855ca23f44d42ad4d338dee0402695c56d075d349639d91789a4311fc60a47c18a5a09f43e04d1d8efa1d7a68bc531226e1ea2688c473184d337e29d827b03f126ae23c847f134d24e64d5893908e626ca659d07703ed320627180b30341312e06b827923d11f062e28b328da714ec70540af8da61c6a055d11f1a2e337c057803919020f54699853723ea47f405590350f8248342c440aba23e345c66f80af007232041ea8d3323ea312c1e48d1d000234ac0558d21196502be88f8d1706260c5c8ea8d3307aa0f1c6408d1d015e483c2b1856d04263442057cc81015e447c68b80ab1966337c692827103f614ec8f1520f80de447c68b8c4b1a5602ac6598713206a34861d88487087a3482057ccdf015e087468851d5a23e345c66f8d2504e2475464083c91a3a47f4903920d815e087c68852078a6e07ec8369036a3fb312c32d8d2aa3ab47d466f8537189634ac69282710456418c38b90590cb6162288fccdf008214f4692904984e234de88f905e9897337c692827123fa34dc68b853d008207ec38d8757189534de0558443196534be389871b0e2e40d4376905920920eba625c3390716312a689c06f0e361bb404943518a8e0d42055d20d23aa1c643d88d2504e2337c01e871b0dee040490780ab1a2634da055c0ab1a4a09c490382fb0bd1344e66f803d241a34941388d2f1a56475438d86f702021c4c39a80ab0512344c17082610b9210dc690520f99be34bc695853d0a76345c2208d36a3ab47f466f803d1a4a09c40fd853d241e345a697d20d19be00f4692827123aa345c907871b0dee34ba907ccdf007a3494138920f238e337c29b8d33015e344410e83d51901483e66f8d2523af09c40fc51d599be00f469282710a7a475438d81f8a3ab337c29e803d233f1d5c82f4d2f82fa040261cc38906712cce30f85e6815747f4189831115b6337c69785311a4a09c48fe91d5007a07ec38d86f7241a04045998d3719be34bc2988d2504e247f48ea803d03f61c6c17780aa9667337c69785311a4a09c48fe91d5007a07ec38c87b10e361bdc07a83130622177c903828f2416348482985e911af0bbc56d41518e321ec42f240af99be47fc8fd91d681571bdc692827119be00f4906810101fe07040f38c3906260c2418a8317062217dc2fd8bd111ae2e4c5be8b33233e054408f873f034202bc05586d2a40f17149038d12a41b036406b8d211a26482e1898315241303c42ed826ea40f0c4c18a85c10b8609bc0788d20a3ab47546595205a40a07e28eacd2523aa0a1c68952058da21c628ead1fd23a947d62b591f51a21480e0f99201a3a2023a8feccdf0452086c8fe51d5a3aa312c189831119022b6c66f8033058e344490080c5240647ec699520399be3494138853720c647d438d87170dda416404a82ef0b11480618880c912ad4756189831115b647548ffc313062e47aa8fecd331a2247ee1898317225947e62e882689a4b349466f51f780da024a8fac313062e158c2b48219010e34728f7c2c70ad643028e8c6e90e2d34968e88d1304e634928e7c38f067134966978531239e345c02087a90e361d5c19c838d1a49473e69791ef1966473c01e87a90e361bdc07f8d25027a312a8f9c18d02f247c652c8a5705c6))) (q (q (ReplayFast.packedGroup 6 0x30044e181ab036603d40c851dd89ca139c8ee52a189d2139c948529f89d2139c275836906d6145400d83c2a39346dc6384c1d8046007407290991ad6145438683c3090e36f2600cdfd066e1a2c34184e5035606cc27386690cd630746008193079e36f421f8dd50be6121c6f58a2b21cb11c45164c01983a300434586830cd227a419b8deb087e111c6ea8d9308ae36a487280e51ad609cc68250e589d613a4698811b00220dac6388373236d3076600868b0d0619a44f48cd504fe3412600c68b0d062f4e2fd8668945f43942f449ed946a27ac2f08a329387270c4f68a2b094e28ba4f6c4a3094a28d24f4cdfd066e139427389eb13d212844f785f313da11c46f549a988ae36a24d3d29108a1267627484e70942129c54d478b8f161d4219bc337224e139427584e9239226445f083ff17a50cde12683368dbf1ba436f4337837a13a40d584eb066e269c4ce8c0107fe033c4d4499d837a13a40d584eb07fa1024067899c934f06f427284e9035613ac5ff8c1d0802033c4d3433789ca13a4275833717fe30741fc912717c10cde94e8dfd07ae0f4c7048d930a6a4a7c2048403066d4a7e27484eb18020fdc1ff833798e234c40268336a53b13bc6f5529b8372139427481ab253211d423d8481144a0534086811105762a745b382f317854a666f5928d872e319a60fc61b09ca13a423f8c1ea5173284297928b19324a3494c83390eb21d4436586e31882328427284e909d6320c2a4804d0ab60194031847f08f210045ff5299806a3102946cca106424a343de87570fd6310294bc5570b62165a94ac47916cd4a4e13a8100a5230cbc848528f850a07e2946c52f190615242ae928b872231028d2c60302421aa418d87470dfa1e0c3f0814508c20e1431451a38c9a05ac16c5199a34a468c54249c3938646644e2510394ce156a4d5c1a3220524e64d58938966714b459952898dee1dfc07f8479083d4a1e0288204a50b090c10a5283843a397a940c3b10a0e108293fcd2f045614dc0fb47278dda1c9a697c06f0ad234ba937c22724dd49f628e8216a4f71a2424a47398efe1ce293cc6b90c621a3c2df52778502089c0fd52758c3e120a939c28302f2414a938c53103ed49be13f8179209a07ea919c52b246649b689a81f6a4d7032404a526980de023a933c32701ba01ac36252658ad2498e2da8584a4c315240268204a4bb01bc92e525f8a8e0e140278352a4bb15a41d74d1d884234743db50c18ad60894860525b8c86199a92cc54922e1495e1cb87218b6a156a364c7210d91495637c80fea337185c8cd525187460da290dc04103f533c601c80331c3d339e06f827304c2339c0fd4c87990e09cc64a853d008207e438d875706720e3c61f4cb98e6e01c46788cb904e614f402081f90e361d5c19c8d37870e0e246f34cb98a7a010465c827f1a6d467e2408aa6a0570bbc2f44d838a7a01040fc4cffa43607ea67ac53d249d33c639b80711912356c65e8279007a33c40fc85371b2a490c69e821b238d33c66ad8cbd01ae09e401e871b0dee03fc6c1813d18a9339e39a87128e1b037c3864ba98a7a01040fb4ba58a7a01045c6c6d520bd1c362e4842083ff02ac0f48313062e07fc0fe870d0d8a158c033821896fb0c4c1888abb157a0b8451e4b3d827a0192592c00904c129c61718abc8fab1d2c3f4473780e2339c6758c7d0e6e1f54657827501ae33ac19080ab06260c5418b831123fe338c1638b25167a07fc90f8d03188e0e443f590a90ea204e436582c30fcf186c2ae47d580e233ac63e873719ce1a34342831506221f5413b8d0b0fce0ba4163825305ba338c5be9243088a19aa3f3c2771a1633e434683130d0a06a40d88311087e111467a849919fe13e4678810d17522e9433587e7171a0bcc5384ba986260c4417a830114d52e965d28ba9094629da678cceb01560c5418882c30c36487c6818549071a46ec61ec7bd0eae0cca3eac31300e2339c6758c7d0e6e47fc67182c71a06311c1c883a316851cde673902b195e1cdc61e47c58f621f1239bc28d1a16171429c82710e6e000c06f8cf50faa196421c8cfe8e6f0b1c2e282610e6e1cd439487d30bd2194432b86591a0e33fc0c5919f214a0f3c678502b84e2339c07a828f205605b401f80d719f2040437886f50e6a1d548ff8ce3058e09842808387067148663f4874b06354836354831aa05747fc67182c7205617ec8cfc3130622467c53b82f914d5467e189831105ee0c0c5c9502b86260c4451f8adb0bf634ce17d8ae68fcf198c1e78cff090e33c23eac5e9233e1f62248c50504bd01c6189831500e212446758c7d1a6609c43ea8d0b05161744657826f1bb60054011902b014a02ac06287e7188d46fe0269220a05740ac0d481b107ae0642815ccaf23fe338c683856b044600fc189831120be1d643a986f920b204042c4817d05f60bbc8df8cfe8fab01c463e87d5187b47fc67147d580e233ac2488c7d1a661f5490c8caf06260c5413780d1241633d42e18271187a40ac9248d068fab482c67a85c30a3a483467187d51a0e4944815c3d7079e33fc67880750ada121c210902b076149463ea8d07241633d42e182710006417c3aa87b10bd219641eb8cfe8fab14749068ce30ad6482c67a85c304e2195c11185e90faa416484d4d33a4160c4c18a826722d609a406885d11a16) (ReplayFast.packedGroup 6 0x9666fe8e0f0b8a002c23c847f066e139427485e916ce129408b8a9c820b171437c853904fa1e7c06b85e905de0982058c00b0d061394274869109ce37ac31880b11a223062058c4e509d2139c23c8d20801b04840e684730d4243d4278400b84b236f400685690f96364c0058dfd020a375424383770162383c2e184210012000c1d88763067502c60828dd5001637f412c8dbd090e1f2c6c9800d06ee1c346b589e919aa02c480d43778ad21dec3be87670eaa0ec4000833a81630aa40584105801a1f2c6c984e909ce0cbc8488d6b020a335401f80d725460cea082c4e909ce0cbc8488d6b001637f400687cb1b2614d40588105087e10cc7078deb0b82195487283330eaa1ec42f4833784f63412005c00b1baa10e43758cd4801709646de8377001627b43a7800d0f96364c29a8569064a0cdc4f48cd5088a383c2e1870f0a8a26a21bbc9ed0e9e40d400682591b7a15a41d8837719aa1bac5308dd48dd71f2c6c9803f13da1d6437c84e909ce0cbc84884371ad61bac707437784b236f400685690f96364c4f6874f206a0ec419b84391baa105c1bb9055806a31c24f6c00d0f96364c29a89ec94c30cdc20b8a6118e127b64f6833294c300343e58d930a6a09646de8325006a0e2c3eb874f1a6207a402686c493af1be407d47cb8f96375492a8e0f001a15fc12c8dbd066e1a2c34184e50d22139c6f5863113ae110c6fe8665090e1954617847118511f2e05881b9035610f40a6400d816206e40d5800d0f9648fc6c947cb8f9627b68728dea8f974724698400d801a328470487cb07ae37f23e5c49f1c1e00346508e0907aa364c29c87cb1a0a010482f87550f6227b413d8d6b254211224f6c0b10222043412c8dbd09ca139c4f68d6b254237542e184870bd229842538b6a93db171432c85e88f97364c70784e909ce3354228803f20aa0cbc84887591ad61be4375c0d704fa03fa006c00d24aa364c01d87cb1bfa13a427389ed1baa0cbc848843f1ad633546f580d702f61bac07d49ed81621f2c04481b321f249546c9803b04b236f46fe8337090e45646f590e5066a1d3c3bc870d1ad6406c156817f13d9495605881b9035648fe223814c8f9711144eb46eb8dea43943aa8334801b00346fe89d71c1e09646de806f01620cdc341869109ce044422184391b2637546f58631007614e482f874f21ca0ddc20b86eb0f960e8c5f647cb89ca139c2f0847109a630a2375c4e509ce25fc2388b6a86ef34c40f482591b7a0c94362804d18e1003670782591b7a01bc952925506ee33540bd80930dd61bb437a871b01f600343e54377a4aa127c707923f06ee1122952c0370076335491f8d92a4ab089c682523f84b236f419b843d1baa121c34184e50d22139c6f5863109de309c84cc33d08ea2fa24f6c4e509ce2a7c2388aa28f971f2c682437789d2139c19790911ad610f46c98d05007614e413d8cfe84b3139427484e709d64a746a789ed1baa096466a843d01ce10e46c984331bd637f428b851d0786006c03f9099194236a41bb8a21073613bc57d434f844a48fa12cd2a5194213a4273832d13da37548488d6b09d609647048573078e0f2c1e18d931bfa008c3e784330b9e383a12cd2a5194200dc94e8d4f00da13a4273832d13da37548488d6b01ae089412c8d93078a37f40bd80930dd61bd407d4259a54a328401b84e909ce0cb44f68dd5212235ac06b84eb064209641e180230866173c70790b304fa49543ac42598a6a0c8494e8d4f0ad64a94650803700da13a4273832d13da37548488d6b01ae07ac19b85150a3a10cc00e90b30d8e42643a787591b521b1437c834f01fe096438752a589d2139c19689ed1baa42446b580d7079e38241e48d930a6a00fc82f92a38eb21be407f82791a0927b619b84e709d627b4650807f07920f0c28a89a989d213ac6f59251135127b605889e919aa27b46828e0904561a2c3418111021a4a8c2228dfd0cd6196c0bf8a50a547382434586831c1e199c140865715994a7627384eb010e15ec1e1507d8ba209b24f6c4e709d615cc1e383c31b26021c01d8d4f13da0cd43ac871d1442341429e81f69443087468249ed878e364c1b98375253e36a24f4c0f513af02c40dc81ab029902c60588dea9393006c05240b193ae0cdc27484eb01620ca42218441086a0f4c1e883c5067a33547078a211baa32847048dbd253a0c9c20b8457006e01bc2b485331b520da41b58d310a8a012c0f4907c8163275c26a89e9066e1a0c3488d930162383c51086310a7227b4238846f1392212c19987550f624a7418085e6a53b13a427384150b8a37548488d6a93db364c0588e0f0a721a44341863113ae13544f48651066e13944f689c5146611d419987590e3a47761388d050606486a058cd9313ae13544f4833709ca111421b8cd51baa00fc06c80b121ca1d343ac86f9060203fa872c38f18e102c601f89c501f611bc37a87550e9902b605680b10d8930063d885e2944313942738a2b066e1a0c3488deb0c6243924f4c9d709a613942758a21146a0ffc1fe893b049a28da4ebc9d7180237f4272929d1469275e6fe89d723ba37f427284e71802270c0d581b303220bfc14689e893af13944eb84a113b1275e27389d6a3bb37f460092a323ba383c1408d04a5474a8c66a8dfd09ca139c600811713854a8e6fe84e509ce)) (q (ReplayFast.packedGroup 6 0x2c41a9844300162c1c5c68a21194314bc6774b8d807600bc62c4a2181620d4c5838b8d14421d543d8800b088a10e46748d0f19ee172467e861f04ee179a5c6cb070886002c61c8cee960f10e42228039001614c42218b07171a367a583c039001614c45c680390016079c51084431af636046ae832500de037c13d879f0e261b1468c804d18b12b162b6870e958315246704a2194421114221800b0d06139434884eb0c6233bc6878cf319fa14bc01d806f20be187c3ac8b0716361bbc1ff808e94431114221800b0a6200e40fb871b0eae4a841438a211b5e35ec62f83270fd52886298803903ee1c6c3ab871303ce4a8427384eb064a417c6cf8d8114c2170c3878281158a0e9c560441983a61abc18d908721bd0d4e058800b198a0d4c20c8cbf0a5e00ec1bc83390e9e1d6c1f3925f188907b60f6870f0b921714663843719b9106600586830d2210642208cdd199a18c430f84351442115c6634419870633321a9ccc50162002c1a98ca1197e10641e88cd8883332d4622804d005e10d466381e900de0c94638852b0ad210643da925688331b1420c870e96c731c42208cdd199a170c30f8b629943002c60e8cc5007614bc0588c7120be1d443658ca10ca2341466c866319ba1574688c61f199934163a990590a5e15a466ac5b50b053286662803b001614bc82f8c1d066202241ee87510d961d6438e86ef0e9e40d40378c710ab616c465083af0ac6165c29f8cdd1962330614087a89943139420083fd011a023c17b830305fa2f341578b72983b0e446224353801606e434184e509d206ac34884e7199a0d4c65f814d08823374318861f184e30642398a2c86a7002c66684eb09d233040378c71066214bc01d838d06721d3c3a890350ef21b2c1d885070ac615a466c835319ba14fc3318437198e108406f92511976145c14485ff0c364a5a1a9c06f0076002c2978ccd071a0ce43a79035075a1d443658c710d06139434884e70bbe187c318855707fa309a058c089035606cc1a980b1199e063c60e845298e3152465a4c1d99ba002c34184e50d223334318861f180f2c445f2833d16cd2f961cc8c4496cf2a3c2518bf29623139427484e7184e3064237833d17d927b627384eb06fe0f9c5ea40b186a627b40588b1116ce10f400586830d2218c45f2843d180e121c60e8a17867a285a60ec39918c1301e27284e909ce309c60c833d08de285a5f2c4e509ce13ac6e58487184e301c19e83f717d92d9e4f6835301622c4421e800b16ce187c6e58487011206f40d584e7067a4a6c63380cf0192264a5b3c4e509d2139c6fb8ddf090e2d9c84c8c1496cf13a4273847108f60cf45ef4b11801637145b38b110c3e36d25b3c6830d2218c2588c00b162236d250bc4e509d2139c5f68bf317ca285c251810d151d2c46272839309de0cf45f944178a92347a1a6c417069a1b12530c5491a310e7e1cf8be893db0d4c0058db91c0a01bc29689e913da29846c6905f0ea21b2c6f2861f237529860058e050a5a1a0c348843d1b9e18c46f2861f14c20e646354a6193d20c9427284e7144234b463581e9009a15743da87bd0d8a1b8420b8d1100c92886274833d17c927b60178c6a93d3152469649a98aea165a3b3c76b0dde02321a9c00b06a6333c662806f0ece26a421d8cbf0a5e00ec82f87590dde24e24d4cccf011206ac0d9818f198e121c273817f149124e60bf80928f97331c3758cba8f3f14c401c81fa8ecf0d4c1138cb08dd7121c38646d5858e4292258c5d101ca0a2c1364335864242cc115833486a7111c05843378a62417c19ac0390a621b52058c08907b5002e0588353066a3284258800b19aa1114682821d1a9e4a741ed400b866e002a258c3531b26341429e8deb21ca472a19bc3371bd50dde29e921a866b0cd46f5433b8fc21eb219ac0b1066a37f42228376866b0d4c6c980b1001604e427384eb066a1d3c3ac87790e3a1bac19d84b1087e010c6ea8d0508ae01043b38da9183a046a258c3350eb21be424f83531b2613a42738cd5089600fc19790911ad6035c0be92928677002c3758473066a1d543ce816d095612c419d80b1087e3754243865b1b7a0f3c70446eb866a1d3c3bc903501620ddc21f8dd51a0a1bac1e78dbd090e107420d80090a0e0ec23b3c3531b2614f48eb46eb9c12127c345868309d219ac32d822916210cd61a98d9321ca415419a437799aa0cdc00543538162002c2238deb0677335419bc13d18e10966028854d06a502c60588dea820b468461440b1820a02c46c98e0f0d161a0c27284e9066e0f541e98258866f1a4434186310162364c00584e5067a42ea12ccdfd1c12199427786551841041634186911bd618c46388ca1001604e40de84e509d206ac06780c9127102c682a8e0f020a170c058853920be1d543d887590e3a1bbc00584e509d20cdc19d85e904b237f46f5847908fe2d9c26a91dd15390cee19b810508260cc42248e0f0bc2002c27284e91bd611e423f84d318410cde70781050b8602c429c905f0eaa1ec43ac86ef0bc6179c12c83370cae382219bcdfd06020f5c1e58ca11b7a01bc17f809284b3139c2758487094a19546de8e09253a0f3c2b983c31a9e32840338a21012504160588e0f0a72417c3aa87b10e9e1cd43ac84e909ce375419790911ad617140828cd5087237ac12c83370bcd) (ReplayFast.packedGroup 6 0xd3c05886950d1606f434184e7047a4a743e98c831a46347c021811b031634b43348487050219645b647d3845e002c20b853108220a1c1a786830d221f4c30f86310aba1ed48138203052208fc16147d3882e10441a780b10016326414380e525421a2c34180430236062c33487d30b86372a3e9c5310fa619646f247d39b6a079c14083a7864a139c27585e916da2d943e983a70e1d105e1a780b1001631fc6878ac1082e46141178ce1158214b467e8c490c3e1bae026855d0e3e081220bc3cf19e633942b681eb0a5a4a8467b85c3064e1c3c3a78c490fd60f54677434f882202c4005843f069e33dc63f83cf088e11146798cef1a0214bc199874f204e1de43758ce9096233842a484170d1606cc8c282d88e4301f410a4417a036338414889ec869f1044005834f082e12bc22384451b1a010429883390e9e409c22289e90d1606cc1398d690962406c16c82910aea01f410a89ed1a5912be20880b10ff6327220bc34f001614c420880b1095e14241e78a610e42105c6bd804106721d3c3ac90270e3a347c13981f71ac2086c80d8d43052215d403e89ed042929860058531087e360402083390e9e409c005843f0d1606cc1398d630962406c16c82910aea01f469182150a9227b611782028fcf00cc02690ce8e43121c257800b0a62139427484e709d60e8c5f48bd50e420dac02584ef1b0e319c1ff92208e43121c27789ed1b4d0d3e20880b100161f9c390834f0c3610fc22384451b0236341e78d7b090e2984298855d0f6a1efc81a87790e3a07e4000800325011f9e39084110016111c2988d19051a25fc6c387e7027231644f3c033009a46e23f3c4e509d21f2e3e5929513d51f2e238847f13cd1c860058531242114269458c8c895f111c208c0b1001631ec658853108223364390850907aa32fc02083390eb21c743e584af03f11f2e0058c71196202c463d841119b21c8429883d5197e010419c87510d961f9a257c3cf198a0f5465f85310e42010419c874f0ef20f5c66787cb0eaa1e743ac871d095e07da3e5c5cf0ba21f2a257c2710a7e17fc328827305fa32ec25792a1090e331a390cc1d0e41142666e80b118f6104466c800b19621424390c3d5197d1426298804106721d6438e828103f110460058cb10a6202c463d8b8d082233742848cc5253a0f2465b83cd197e087c66783890082489a284c00b0e4232c40f38411001614c45c68c7119ba2d8c19285090d9616d468885568823002c390841097cb139c275807f07852e362b4856b198a4a7465b472197ca3332208c00b196214c40588c7b09d2139c3908cc70b9e10dc21d8433199e32fc00a8023199a0ccc3a8876f171a03142da84ef08212e360d581b303220292390c57f196202c463d800b0d2a1a0c27284e70e4232fc2208ccf0792331424385bf0b6a30942778ccc8e4314c4638804106721d44365872096c713a427385c30b8a2c26663929119752c1e642929d19211fee945844319191f1670a865b1c091f0e6e084871bb11b1e6168aaa869f111c64641ed8486165a058c0b11a9e07b41e38b8d069e31222f1c3ff16110d3e06483c700162c1c677838918721d643718063009a33820f6c34f199a0d3c6c980b10112002c34184e5035606cc34885e319ba18c430f81ed199e063c603845283db4a7465b856b03d631c4295832d03da10d45f28cc7064e2d8a0f6c4e909ce32fc2278321216642443a781ed1975178e058834f0016364c2f18437198e0c9c94e8cb70ad608942958441197e1f0c85945e3869e364c058929d196e002c2f18cc7087632fc60e8e088bc7364c1a78ccf00161a5434184e50826112c5f285bf0b6a13bc19e8bf0869f364c6a780b1253a002c6728dfd1a021b1c677843d19ee33f41a784471a1d0d3e295861f0b860d3c3e285e28d8f33f46d58d0f007615ac112806d0a560e343fd83390d8e1d3c3ac82c50ef21bbc258809319d21294386843f19ed37f694e8ce50ad60894295844319de00ec67e838d1bf9299e53390c28bc719542f14e098ad6089401d852b1bfb1f0c19c4dab86420d3c82d90b29b27353c6844d538b86179a6a7c0b10016353c6a98d931b56152469a4dab89d614c494e8d6b1b5600e427281f70e361c5437687570d9647f419c855b018a36642d8833d239937ae011811a9b570dcc94f8dab070637c26eac04d0fed36f60c9811a9b2702c46a78d931aa530b661684a31865364e005856b253a35ac2989263007214c46f54d538162353c94e80391ad6354c0058dbd1a96364c29886950d0616fc2da8dd50b0e37ae3e4871d2481375627284e7094a129c6124dbd801614c494e83c51a820e248e54d93807214c427384eb1b261c6c38b86ed20b2024c03383c30ac6498a6d4c23d049d364e01c8531248135ae115821d1aa5353e1138039001614c46b587591872353a6b5c039001614c48fa4d4f89ce02c427585730786019c1e38039001614c43938a61007214c40478d4f1ad6447c0fb4d6b89ca13ac1fd84051605353e27284eb080210245814d21844e0a043cf4d0581ca046a650c0df04c109661f3825894430b9c815435387221f5a058c3530162110c5108b8d1941141628285e699433284113843919ee002c2218b07088a417c68787550b861ec468285e705fe178a682c61f19f93286221822719dd2c1e2988ca09443)))) (q (q (q (ReplayFast.packedGroup 6 0x10ac1da8494a4d7010c08d52658ade165a131c15f04c60b5a931c0a124bf13540ca525789a619a292ac03320f23512928c357244d30b62d48c2ca493293417d8b20a4830c04520523f88d2119409a836ca4770cbc1958464911707c419785db0a4d209641188250a4d2216444888b0a4d220e44188850a4d2c6e1418f78961f48ec58d846f161d48ee23d847516153dae7b5837b1ec919c6099846a8c57109c85a46278c5619c43135227884e119290dc1c71285485e260849aa3eb04b48b9495b92b60fdc4ac51ef810208528f6c2fb149503ae2fc80eaa3cb131488251dda42a18920f1c1e309ed475e340868f0c61473e20483fd12b543e687c8bf1090230c237dc6fb0289473626384f2a393047c67f44618c0611827afc391070a3d7a82fc04120bd46ee1fc8bbca37311f423f8bb496f32de40a051a587f2100c58151a18dc2018a81fc145207e18928bac40312c11d0e3a18712a2d31534943515d834a11aa8acc40707f2256a861d0c3217d453e79a82791f951c9e01c872723f9066601c87270001051e01e81f68287051c0cc8142a28b1cf467f43e189aa0f82891c49f07c5447e214802ca21b130433250419c920e5c7ba405d8c0a410402e471f8a92498438f855aa1fb2efc1ff8bc881d71a2434080ea8daf1b5c36650f988fa11fc5fb50f58976109422450e58dfa1cf43f08cff028209f4312507b8c0a047c83d49c980222722867c9d908e22752861c47f08f22c2a85fc9dd163611cc58750bb8062391285cc47b13a503ae2648664812b03ac21940918c0a18a2000c09500020242859c3ff1609426684787d686770cec3145091858e3f52843d08705ea0b74573508795b60ba457950498e76412282ac75706a54146074826aa09b075c0c6504ba2060ce2824c7df0c4940ae041821480bf00cc02f50218a6e48ea673c5c919cd1cae192872a9e3b11e490b4e7f89c245d263dc07118f539b629592569c1f11d48d24e09850649226fec02f24d5312e01e8c4a80bb072402e4de5834a4142638c0ed18e120ee0e3883a9b8300e49204dbd806e49ca6d5c52b24c932061878c809b27088c8f74d5989aa448a6a7c4d321713516019927099e301046784d43898e13d2261c4c321f934d619090b29a63139c8104d29840634c21a9c52f06a5307629e8c1c9a3f14e48e74d1b8082412268cc1d722b9344630b9168981712fc6054cff8c0a0a5a605c4251815267e4cf8be9132633661ff8bd4934326848e64c0b82c212624cfc99f080a0fec602499f935a0fdc4cf49b180aa0daa4d1d0bf1cfa0dd473849a1934626841fd8407181526864d189a107f226c24d1c40508060fdc4d14ccd80a606fa662cbbd07f62ec2660ccc11e3a09cc77e4cc184fe09d47ab4c8583ae02dc0df4c83990a3304641837f1ce933066608c8587163212660cc831cd932de1c08f6a9923035c3f34c878a920812642c39707023f72641c38906ea39fa02fccb300bd31ee6438c8898e306cc0d88c538baa09b2626c1cb028120ee25184f0907320e441d8526987307140e781cb12552d8e2388b628ef71e6c3bd4c2d8b4a149a25ac4b5229d30760208cfe980f01f410b4b8d8d021a243324b6d8d6218c25b1c6a701dd097e2e2825e958b13942738be91512129c5f74ac3850a09f46744ac188ae477a530c28904d5285e1fe8af493db036406b8d6293d3173c21949cd8a6203648f347eb8ba217fa3f3c03d209a07e23e9c27918a51dfe3c087de8e17008c00a80a48a8f0d24886420399c214c427484e70a8e10443858d23065e424421f843d1a2a34ec6948d1904f6080a385c77f1a760c9c2a380b11906313438587e70e361d5c3e947e7989a00cc66047d38fd60f5468c470b8efe34ec2e183270a8e02c4641853103ce07b469a87d30e1e1ed438547d38ac615a45f28d1e8eff0c9c2a384110efe111c68c477f8a8e31341c887eb069e1d44365870b989a14c40f692571a69151e6948c4d006614c409e8c4b1a2a4a8469180d904fe47921d3d04b074d12be01e926e884300f494744178dba1bca1d3c03d01fd080e020838d22890036005800d03db15242a3854509d213ac68d912706d1003600584170a62104414380e525420d3c058868b0d0600346568ddf00860f3c6e28d3b074e046c0c58e050cd2121c2108575230a08bc0f6901d0522080c39190270eae1ed42ad85b10b2e15041998d9e83db143c0f64421a542377c19381e70d1606cc6ac82d90ada086c13685c10e1e1c2c389877f03ee000c21043a7879e37149508ddf064e14c40f3813918f200cc02680650db6409c1029259045e0a4480e91850b822b146ac400d882e1044143834f0162002c3418691001a04e431887d30fce461411784af074e00cc0268065040a1fee81386da874f0e9c63347e785520a1c34581b305b245aa3e9c53119063264620861f0fcd12be69483a7850247b2006c41708220a1c3e992a108220394257800b0a620d3c05887fb001a0e9a257c34f082202c400586830d224a2c64684af0c62326430f8a16801b039434586830086046c0c5866909ca13a4140821b13d227345618ac70cb200324f4c28104362b321d3c1e70d161a0c6428d450086170c08d818b1a9619a41408659079e0e9c6a147fb8822039405881ab036615d48c282150ff6004c6de47d3882e104414380e52542) (ReplayFast.packedGroup 6 0x48ac0648be917d647144c9470d895a367421e8ddd1aae384c1e48cab0e1a3434937d22b18ed343627184dd081a032463b470d8eda1ddc3bc871d0e1a09c48318d0c9ae31af48224d57895a0f1c6ce470d89be138420e841b0e1a03442e0826d1ae112b66868c771a7248ac29e926f018a032465591cb2456484429e803509be137419c87550f3a0bf410d82ff1aae12b486a818b1c0549be29e91bf24570e546fa4155a05e01cc10681550d891b96017806281a7035406980d70dc90176240805ca387470c27a503383be13d27b5c68107e53d7e8198f5f1ed540ce7268e4506f2391a68ec61308d5175e2eb85d30d311d4e30786990bae11b237fc7710ea518a62e685cb0d31171e0e780ef8d5203bc18d45b38c8a49ba244c6af03a60c6c3a387e10c0618a409086ff0aaa180c35781d309ba0c2c1fe85b308320c6c3a387450dfa1e0c3888c4d08c246a42e3848901b2013c68e460b8e8e1e0c23083ff245640cc3db46098c161824293532da2ae0502995c575180d4ca630184790c514c9e1ab9043264b06d41f946ffa32e1bfc8424461824211e4230532386ae0e828c3d187049d45be0e4916ea6431bfc97352198d4e48645b1445f8b3a0c3c26f87470e921d143c18c810e22123422f531f8aa21a6298ed0b1031d4c6e35d84f8a633101c2008b5093d3114c4f4844a80a7014c1b55317865a0ca428f85110b2e0f6243ec87d157e2ba417a8b0090fb21f45a382f916b521f617882ff176d21ee43d887d00594c5628585150b2d29c655d8a7115994c4e2b88596a623135c336530f8d1219f42df530d8bf64c2e269866ca61317ec33641038be62db207ec103000603f297ec1e7009a02be05781f2a5870cac984528b984a30cc2528aa49c1314cc70452898a7a4bf2913c1c925854796307928aa2cb183c9134d1f806a347a867c0330f51370629b8dc08c5719048f2434d8c1e18aa191c3230699430e06c9288877b45941de442da2ca10b285fd0bf2186433a984c54f0a4d4c1e82d8332a40700e49014eb5845a088c1148eb491d70ff447552ef89462eba908c53d242102360bd8101001202322dcc5b925cd285e57e8a1715f52e3e977822504563902539cef102f23cfa3e8ca73171d16e63e885b8a60b07740675303941a2852707c1cb1c1d34ae03a8d2aa60329d45774e1b8436386a88ec2211c810dde1bb911d23c14bfe2989012a5fb14d42978f80a5f714c429b853d1fdd4be62e285e8a5ef170c2f452f58ec60eba979c1110299017e026805ea5e33cac1c58e3a977f2efc72983891cb92efe1cb8bbea5df386c10f8e18a50738a49418e4ea0f3013483c5111843e4442976d009072e3a3a975c5370a563dd283cc03320f207e27d6cf6704363eb2901c06d043a480a974c03d1c614b4629b81f8971f2e3c53e52938bf64a4a959d2b314f22ba41758b8895c74b445714b8f971e0bac57652b3a5660bdc1708adca567290c16f8a6ca55b072c9734ae3a5664ab2313c6a90c4e0c6a53acae3149a0b7c53a49178946238a432c8650946245a973c6ad063546ee29e91ca977f0e2c7d54baba3762efc20183fd17552efe5d983f7177d46ee5e491bb17614b962a083a2a5c7028468cc4d91a312b8623f8481176129ce5708a7305be292a2dcc6ad0b7127764ee847d15fd4b861da83ee95c70bdc1708ae295c30bdc1708ae0a4af17ec92b4727843a1c9a96fc3d508a5451686b9145219538de79a83971c6d4b7677383971c452f4e2698bd2a5b708747b952d9834a06d40674bd38d121a045e952d7951611fc4df50b9a32a11fc85c52d58aaa16e2969c32b06520e72968d2b3039607144e24c0d97b630c460683f917e525d64ba83f712e54b3e1ff8baa8c4f1f5431352cd931a0c044b852cb80a2081a964c11703294b1e08b925ea05b1a7423f902ca58b0b9c1748a82899319c485e40eb899203ac88790dc81df1f5407752c3839607044a1515da2ba162a960d2c105ea0bec4a052c1929a0bcc4c052bf86c6015a659ccb300c926961fb89a4998b33144c452518d1e494461640e781ce1122650c5c51941443e3448681221d283695f8a0d14254afe20183f914354af61738b88a57711fc24088e6909323bc490847d10910dc62a78370a573174413552b781720fba5e3c4a3178d4ad605b80569fe710a42344e7d9fe60e5c1bf8e7c9fe73a341c08ff2a567074c0e381cd1379453e8a78f74979f2f3c1808a7e9a23344485e52b18a9e0da2008c01f0036004409780569e3b1aa40e58f1ca3271a2434085ef0ccd42f68c990bc96ff048408f8b7e8ce348ec33852af85ba0bcc17a8a76a55b28140e08a7c921f243c95692af08e22382487c90f12454abe23d92ac921f243c23788f0a55b242c23a88e8a55711ec2388bac971b17e45c648cd919a217c179889ea55301ec03c81bea54f011405252a58aee0852951c083037d4a6e19783290891447e197911ea3bb12ec24a45e181ee070434e85e123b91b6636c87da8f0b1e143a45215a42a18a2506c3fd14194766344868123b1439608f860521c94a5e0f8829ea52b10144ad45af8a2e14742d751dd823e18148ee4a3f947e28f41708aba947f0bcc16e8a3ea0570b5481582d6a28b059c10a46e5a28a1b92949c4d30cc94a3e17d8966a517109c23452878b261992940c1ad207949ce19e8452a4df)) (q (ReplayFast.packedGroup 6 0x109e21386450ed20d5c27184df0eda1334604476d89c6109c322876906ae137c87f8a95212e0bec5dd47698ed213d421a839c8ed3069423587658cfe47323b1c4e309be13840d281a721b22ff41ac85a907e5109e32285290dfe131c27984f50cfe1a040d284270ebf0d443bb4427865e138c26f84e117be2f54471842708d61c941b085828dff069c6a14645865e14a427184df09b6138426e8c15180a244c37f8be90c8a0d8c1b084630ebe06bc0d381bb017202f44d68407184a1d943b185270fc635646148a9f06062c4a3b2c4dd09be244c270911f18291d7e27184df09ba30143af872509c23054322836112260cbc29483b7084e149a3b1c4df09ba13842138c148ebf137c26e84e1182a244c2718c05065e14a43af464589ba137c48984e3180a138460a832f0a5219141f9875f884e30b2322c4dd09be244c2718c0509c2305429481b51a3a191423546ff89ba137c48984e3180a138460a832f0a52315c92883f3036a347482186458d1e183c1f68583876e149a2b9c3ed07de1a3c236c1b508d912b61f683ef0d122dc2255c495092e1a2489044a99a5e418a241c16b2235108e32286490a4d106e2d18724881b14ec32c828125ed0ece3599286875b19dc0cd819f0ce648521d5c0b907e50d462118351075616d427184e109ba0eb420d83b3081a1dec6e483930c3e102c69384828837138426e8d851afe0e4c30f879909050ece3b783510b6a1d941d983c51b650ece211861f07660d42206cde3072634821d6c35108460eb430f8393076716d42968cfb0f1e1eec2b043ad88460d441d58d850766325c1d6842306a20eac6c285b50a5a19542c183c91b650ece632842306a20eac6c28c8f0ee61e744c983ad886a378a1d5c52d07121bfa1a8c42307560d442968d9707121e2c6f743518756108c29684e309be13741a883d7079e114c02183b31b0a36cc6f18389066632ac3a78755018a40d43ce83ad0956019c92543b38a5a138c26e83930f1633ec6bc8d8b0f121e3481a87710f360ecc206876d1a7e031464d43518756108c29684a908360d441c9875e89530eac211852d0952361464b83891956032463244a9879615cc1d584230a5a14a427184df09ba0e4c3c58cfb1b161e343b8879b081612a42d886510b2d0d4629684df09ba0f6c25d84c708360e4c3c5835117d2315c6ba441b9b0a325c6d983890ec50eae21184df09ba0eac65283d507a20f1c64b8de31b6612b43b4877d0f3a12ac20d817b1b9210f46654c8f89c613746474ca5875637ba647c39719d90eae1d583930846138c26f84dd19f61e243c690350ef21dc43cd841b081a375c0628c8f194a01141e483d31b7e37fc1d984ab1aa2326e0b6903a991f137c26e84ad1b7e0f146ff843d095605ec66b43ab872614a421184e309be13741ea83d1078e33ec3c4878d206a1de43b8879b0836102c2d883ab095a36dc6d684ab087a05ec66143ab89c6137c26e8c9b191e12a41d586510ac6165a3afc75f19f5349e3b8878c9a43378c6e68cfb0f331e6420d4d0d8ae6149a676c0c908191d8e01d84ad0ec60ce2645c5bb0d310ece27184df00ea15b41d94c5789c6137c27084dd182a0d5c60247779bd20e5463745838ad21ddc81485828edf0e4c1cb8c648ecb138c26e877708161dbc3b247918d7216fa3b6c4df09ba12aa294c3450a511d362218cd28a531d3429484230eda315c6768d9118ee348438d87911a19315e1eb8c8a8edb1d342948c7709c613746cb8c571a4e1db420585b51b2134e6114909a9a4f40d43bb83cd1af1315e2948c8b0a52108c63b84dd09c6315c20687730f1e3644686cd8519f7138426e927498af14a462b474d8a521d346c84c578192315a66dc35707391d3629484231b1631dc26f84e109ba361430f84830f1a1e6c66d4529884631dc294874d19f61e2c68646ff8dfe138c26e85b5081533ee63b852909c6137c199874f204e40d467d83ad000a019c03a85290f1614346a48215045e321c6934cfb8a5231dc3c58cfb1a720f3c64b4d398a521e2c6d94cfb8a5231dc3c5803b06721d6438e8d2119f51e2e27084dd0c3e0ccc3c584829a1b138c26e83330ea21dbc20585b51bdd12b627184df09591d362118c770a52137c26e8c6f0e9a37ec3eb87550f3a336e32c84a88e9b14a463b803519b6374c27084dd0872334c19c87550f1e1d346f44cdb867241fc20d4cab89c6137420686ff8dfe0cca20dc5c309be138420d477b89be13842e189930ef6106a4c9c4df09ba264a63bcc771b0a0e5462b4c7787160e1c63249938caa12a2242c0c90dc9107627084dd027a121420e87998ef21e223afc78f0ebd1c3603c807f0e49108e211870c8eef138c26f856907551d3609e84848e1b383463b870d1b3a49bc27184dd081610342da8992884734e493787770dc6108c66d8c7700620134032813d1be90d4627184e106a11c36937842319b6138426e8df50e9a1d543c78485027a31da256c06f0759107626f84e101b21072211d26f095a36743868dc308461db427184dd081a31dc2568d9d0f32264e70980c907aa32aa3ccc4ad1b3a1c346e184df08461e6426e84431c06196c254442389c6137c27090350ef20eac1d685070012108c21e8ddc8e1b12b46ce84431aae384c38685b51c191c362568d9d087a1c348da833d079232ac63b84df09ba) (ReplayFast.packedGroup 6 0x30221bec169073e0eb40d183bb06fa0dd21ddc4b302d10eb62328168873f066c2718169073e31dc1d18a8486fb10940b4837d212e066c27184e117720bec601439f8972456a1bec6b5096e13ca1bac4990cfa13ca0b4c3750336138c26f84dd180a23f447d84e117fe0df41cf835d08460d7c1a88425074611041a1849902cb05a40b2439f89ba138c0cd8bd718ee13740cd84e306ea23f447d84e117fe137c6028351088210941a383bb077a184c0d6917286fb138c26e819b073e0df45eb439f89ba066c271837511fa23ec2708bff09be30141ce834307810dd61a8842706a2150c0cd84e309ba31dc5eb4263954a101c4a4419b83360dd425d915e833f131c819419b86ea137c27084dd033630540cf849d17d1067e0cd83eb06ea137c26e839f033e30a435b86b3178a12ac612419f873e0fac1d687df0e76066c1ba867d09be067c26e846d04c62f12236c37509be137435f8c250b022c4a1cfc3eb075a1f943d9819b06ea19e426f819f0ce613741cf92d518490e7e35986bf18520e7c5e243ad86a2177c33b86730c4a0e4c311439f8cfa1f7c39d826385ea0bec1718b6b153e2e8480a826304a233fc5c3419b87d60dd433c84df0336138435e86c1073e2f0460b84ab075a2f7c2aa85b8875b0e7c1a883ad084f150c1d143ad89c2137c482890706ea0eb43408d43098e1d8c2c191c2873f0dd435e84df073e109c24e8bea884f0dd433f835118ee10ec22084b508d10e7e1ba86c106a2137c24e839f175e11b421344ab86a2177c33b819b0ce616d4294446d8bfa131c5aa915b05e62a22213c375093a137c1cf88e30cfe48ec1d68681098e470c27a83b7034e10bc293439f86ea19fc91d83ad0d02137c1cf8407098e470c27a83b7034e078421788150a4d0fae1ba83eb09be138426e8c150d7630621f5c3eb06ea0d4426f84dd0c5e309a1f5c37509be1aec35e8c2b093a2fb420389af077f131c89843ad86ea0eb436086b5077e0d442e884df09c20fac60d8bc109be138417d82e3153640545cd43eb86ea0eb41a885cf0cfe19121d6c3bf06a2173c292852306ea1a0433f84df09c2137460a83ad06ae2fa4234904f216a06b40d281b5170e28ac39283b9026617c42f785ed1ab22dac6148c27153e12042f043bf86a2173c1ba86810cfa0ed41f683eb0e490eb623683f286eb0eb425d8374875b0dd41df91cd06a2137c26e84370882109c1ab8c7717d10dd61df91cd06a2137c26d84dd09562454489857306ea0d5c1b083e917d20eb42c1839f86a2150c63b4375877e0d441ba85cf084d0dd68e683bf0956137c26e83750ae6244c48a8c2d07e606d41db876e86eb0d4426f84dd0a860dd41cf4573a39a137426f84ab122624541df83510ebe17342b983ed0b9e30b22e6d1cd0956173426f84dd077e0d442ef867709b6066c0cf867306ae2fa430785f10bde17b42e785cb069a2dac6148c271456120417a8bc5207e0c441cb876d0d31183e8e684ab0ebe137426f8913122a30b4307475f86a2150c29f83d88c1f137425591cd09be0efc1ab8be906c2244c48a83510e4a02e44d68407184a183c293858d208917368e684dd09be12ac4898915077e0d4434386890b9a429c39283ed17d206d405c8361135a101c612860f0a4e15c41ec843b08d112ae1df83b5084a12aa256c3b522950efe3af91cd09ba1384484890b09be30541a884ad0b660ed4255843b07b214fc6169121077d12b626f84dd09c230541da84df09ba138460a8351095612b421d835918ee2f821dfc4230a4e0efc24d4771a38e00f406b90ac8ebf473427084dd09be12ec60a474d876a0f62307c53f0b7d14a618d87d50c4510be2d4836107e51076196853f1a190eb631485cf0b9606dc2344351875a0d4420e842f06a20eb433f84b322e612d60d284f4893b1a0433f932688cb12cc27a442f86a2425c1d684e309c210bc5dc84b3099a456c60182fb152510be1a884b50759107625984f286a310741d6842f083a11941ce832f06a211941d6852909c213741ab83591212108c2158c2d0a4e0efc39281af0976126a20ec33d08c90d4623283ad06a214a427184e109ba2ffc47d88fd093a183c1b9842506860f041ae84231bd231bc6e98495083a1d32307c49d09c6137447e88fb09c22ffc2328373075a0d44294842506860f041af835d084637a46378dd3083a334c2218499010a05960b2802c893b0eb426e84e309c243d45ff442f897611221e0c42522ca464423386870c2606b40998527078212721ddc423085e149c1dd849486fb183c1be839518b5183e6d2838118c910be217860e88cb137427184650ebe2f5a307c60f247d1d961dd91dc88cb0eb423284250ec91dbe68e852686eb1dbc6c283751b491dbe1be83871ae91d961a88de909c213745f0839506a231ba232c3ad076a0eb425d84aa87d706bc1f5849c884f119c23281b50d1e0fca1d6c4dd09be0eb448984e3180a138460a8915084e14a43b28c5724a24c94233476d89be13746138be909c2305434790b5145612046f4476589ba0eb426f875f17d10eb626f84e10eca0eb460c87698d7647321d6c4e109be1d942138351098e40cc224844d14460cf407a83ad17bd1d963b284270c8b11a40d28d42875b12041d6442789be138432284270ed2133460d47698c8a425c27084df084e2f0487f82fb1535))) (q (q (ReplayFast.packedGroup 6 0x2d3c16382e11a8e29a48ff819283d3080422380ae82b307fc6a3415584e205546b2920b1b8e05646f081e919920a2c67c8df3081a14ec3ed871d04be07d20f4ccf902aa35949058dc702b237840be80d904e200f408086f50e32097c8e3416f8b8605ba0acc15904020f4c057415982b237cc0aa8d652416371c10080af192a110c66480371b7a1bd438c857319f105be29d803d240905560aa8cf882b3080422080ae82ab09c410080af06260c5c12f81551a8e47ec8ea821323fe37b46d88563192a14dc01c90fb240e195c6f084411be5055612f8271015607a461d831306120c5418b8311058e21d456d8ab3159e08c41198293052a07f415a82b718c6273c6f38ae50066072c3d486a90e260c6c3a387490e8a1bf40d08711028201cc0aa816f01aa18e40ac425f8452086c2a58dec84030ec467c825f1aca08046f6848b008214f41988317192a32e48c28d47058e086c19143b199f2097c6b282730761122e2458df28a9747ec6a3448b99f2097c6b2841f84f633d212fc313062a097c6f9841f04e20a148b58cc8883f0cc403883b1844e307212fc33100e214f418985df096233246ed84ae84030cc41898315040237cc12f8d6500e2174467c8269045609c460e425f99f2097c6a3853500820ec40448331197208046f9821f058e0c8a1d8c25f1a8e325467c8d9304e640bc389906284bf097c01d91ff1929097e18b831323aa36c41008df30a6a097c8ff8c9519f201bc116856904e6418c87d871b0dda024c1778323887e339c6e3425f862e0c4c8ea8db11992035c8ff8321015607a464a822d00de05e404986e70d8a013463142018a6a0c8418983170b9e351c8ea8db10ad247fc64a803b1a6a01bc3a787590eaa40d437c87b1076249742e68cc905061de42b480ab03d230ec18482011aca482c6e385c301b2107c97b848b06461c3c2f380ff0c061184329854b22f1080639a81e90b8a035c38786c50402097a2e6c71d19f20c4c18a906304e209ec2e645cf99f20c4c18a821f183a09c4142827b199217368b58d648b7313a489d45898baa09ba2c1c1370c2e0a7a2b9c53b24ed14a60d481b70299137632190a0898b058431584c521120f3c0c944b98422020495142558a6e095225bc4cb0fb9050e0a184b58396455a254c53103e90c9663d8c7c84bb3afc10d8ed084b700e40fd91d10115095601c822b0951048e0f7823c815f33ac09184b504aa0974911803904b632f40578d5b241e0a1425b40af81560c5413c8325015e2ae212dcceb04ba00e491184b504aa048c05581e906260c548b58d5b064a02bc4388ab904ae363c62a804d0d924962057c1e904b6094c0fe886d015d0c9618a8317155e094c558425d8246322403891ff064a356a12ac12304aa356c12e8c8923fe0c961638d3c84bb0c4418a825d15a20c5c138812319d60c4c1928d3d23f6084c6ca85630a6e0b8c87d432584aa356c163812284bb09546ad82710246097412d8ceb06260c5c18882c71a7a43148fd91ff042635dc6ca8c890ac60c9429b9063007243ec389871d05c607fc55a425584aa0a1c65e4255862a0c4c9048d7d064e33ac0388039244609c412a80aa896f0c5418992091afa0c9c67580ab00e200e4911825581b24bf462a412399d602ac0f48313062a0c5c25b8123197a32e401e922309722acc43a81fd04aa09c40f987130d8a035c06c8d5b241235f212ac123197212e465e8ceb06262aec13c924c824712dc67580ab03d20c4c18a8317096a2acc43a81fd09ba488c01c812322d62aec6ad82550d8a1c4c90f81f6824712dc0558317062612d455981fd09ba488c0f48ceb007221d413881f30e261b14091831115b603d415a82b7051a363c4e78ae51b36072c354861f2659137618984b519d61a3434280711ab6487c62a803304e6339c55d8d7d051a10e46cd8d890cd2196457344b999d60224115922f23f6365225bc31506262b3c25acceb0452086c6ca91fb1a7912ae29b92391b8111b62a4855a88cb072c0e78934809f11fc20287470fc21e0c37e84090d4e1184090932916c6465c296804f0c15109e2b5858886fb0df468043bd83d601b4362439f867a42f21bec00b073e0ef46c68c6b1a8a1c5c82c837d079236e46d583d51c010ef61de8c6a87771004581437d98d632741be8e050a760eec6dc929d1a960fae064872687832b2c3eb43bb86fa381429d8c9d00de00e41cf86ce86fb0eec1be43bd873e14f41f591ca87770134696437d993a0ef46dc929d1a9601b41dd8d8d0876373c193837c877b3274192806f077636341bec3c106fa0ef21e0c039073e079c36686e920cd0eee01c839f0a7a0fac3eb87590dde419a1cfc1e70776363419080410a7a0e7c63584271b720f0464e80b100de0df43eb846d21550f0623283c088db0134694446588ca46141178c6b073e0eec6c6853d1a5a1f5c3a7902724c2002a232c21b1a95109e94e8d4b043e087470083cf19390e7e1dd839f1b190fae1c8800a87770eec1e0c2291c010ef62238cce87770f541138c9c875b4bd48f0439f871631aa1bec0d901ae35a49508dce86eb14f41c791ca86a31d0c0fb419b8bea17b4293416982d20d441be819b073e13d40d1843b06e90e7e0b484b303370d441be844103350df60b4837d098e066e271819b09be05a484b8bbb22b613cc54a86b505f6) (ReplayFast.packedGroup 6 0x46c453917b11860b9444142ad82a60cbc19482470656119c0d2923b0cfe13e436784492336112c80d8687035a1944366886305ae1bba123c15308b2166412386450d7e218c1568677114e0c04492424789da1dec329846f0b321dcc22c839d057e091c17986770572116233bc1530cf1194e2cc845902a60ca419788610892112c08888a10c8a17cc18089108c8b11643bd832f02a60ca422581110892148c28881df263613dc2ff459988b2054c194832f021a112a22cc1530b321164485865309a21912329c15300560ca400c832f0892112c31ac28d023511660a984590df618d423c847725a623c231ac84b08ea1c2222cc1530c6a116426886cc8c6b054c846876e8b3318d496985988c6b148c288851f0a3211bc23e88388b332384239883488b3211423c8922869723f439d8836855b0ca4197875e82a70ca4195839b0eee054c23784d311ea135442f84c708aa243c239839d1069054e0a984c70eee0ca419592d311d2194c47e834b070e0e4c7ee4153898e1ddc194832b055a054c1cd845511d2243c23b884509a613544928863073b0bec33b41538eee11bc194832b065a0ff4204839b11ba4adc0a942ad898e1ddc194832b123e11bc1ce88ec82a71aac2398471093e0cac19687fd103a0ab426984d50976201c41087ff102e0c3409281c70c6a054c1fe881307de0fb4053859908b11dde3bb86c10d9e131c3be870925a623a423f88f08efb1b3c3be847d0902248a3bec6c10d9e211423d884a8eef1ddc263877ba5a6243a3bbc4d510c20af412382fb09a624423b9d2d310bd1d7e2fb875e8edf211423b92d311d11c26969883485730ae4457445989be068438487af0f2a11623b6c53d1a351d8e0d986988ebf0444227474382be0b4a364c28104fe3ce233bc2bf048d120e155826a804f00cc29b923680430ca419589a300420a8c01092d311660adc15782b511e2091c41a860503961aa408f831b0e8e1bf43f08c4d0c4a03d43644021a5a600ac01080270652006444f86771ec2120c43d82a70ec5120e19783291fc60cb47ef889f0a4600ac459826b1f7e09ec13c82531fda3ca42418487088a3f9a33bd2d3113e148c015832d065e19dc7b68f710e8622cc1358f5704a6120c2438f731eae09dc66084451ef11d0e969832f06521d0c2ef875f08911d0e3a1832f065203d4225875f893e1d7c15382468ebf227c18c82f50832233447a84d111d119de96991bb0cee092c3b1889e8cef4b4c476875f0cee090446e8401101d1d7e969889f23761d7c40782490ec70bc4123475fa5a623b4062824f0812425c474474386560cbc8cd82ab054e0aa447088f1048e3c7441a454da1320192267c54d2595091e3a188d1099e091c46c8329065a1d7c467876307c11d7e195832d256d1d0e12388d9213a133e122824f048e23642c9874288b311642474247848e234c26788d10eda2174194832d0ca6233c1ff880d014213541ed46c98bbe436a123c4cf11a21b24195832d07fa091a364c4091019133e3b6885d0ca2133c322465386560cb43294247a56e233a122c6c9048e1d7c12288d910ba1db618188788ebf1b2412287430ebe234433b88cf0ec7164c1fe88d28ebf4274364474386520cb41f0c4d307b1091e36482470d921d0c28f85110b2e0ca419680a107c11d0e3648329065a028426c83da8e7711fc23989030d9e23e2241c32d065e22f424188e48d9b148c2888329065e112c36684488d9308fc36446fb80560ca400c832f089611242fb811a8deb386c70c46ef85de230a367c60d24751b2612186c88d9b045c2ff46c9901a19dc467840111a51b06195832f025a119a35fc1df263519e62f9929a8cef16b4195832d01860fd2339c1ad034a0642337c6730cde3df2339c21b04523ee2329c5a307d9191689593168c730a047ab415b82b6041c0c8460f8c0646a43bf86248403183c14082008c1f183c78182771df1183e13a82831eb9182e305848108f627aa305cb5708fe278a042c0850785181e1fb8b6e8bfb15bc2b886988beb0bdc4a645ed8796114a2f0c3cb0891173e0c5915a8b9b258c8598b188a1b1434909457b8c0e048437d91148ae718347f9454ba5f64a247b3852b1ec9122e35b925a881b085410883b18af20b5a1b8c03b06710d76983858686473bfc13a8f5a86130cac1ae834d0a4d0a562978549209508361638b2504190a4e23c81210df61182145c5a306e1097e26c83e284670e44533835284630d5c1d54087810e15ec10a420184fe09cc79141ff823e48748e441e98b460d8c1f941598d6e45fa0aac201015e06a40d881e9199205640fe815502fa11046f041fd888206420aac1fd02aa0c4c1888a5714b20b7c5be41fd83d2332413f8cf882df47c495792c514d505660f48cc902aa0c4c18a83171be60a0c67c803d0a7605bc0fc87130e321c743d881fd1bda195c7048b45115a2cfc5948dc72416359406b85c5058e05620fec1e9199237cc1418cf9007a14ec0b781fd03f21c6c37b8155040202bc18983112486351c10d81ff0cb2378421a8dc720a60bec1778b4083ff0554566416f99f207a46648df305060804057868d0d0a1944334816f086a371a0fec1e91992055418981a903620c448f98c9483d3080405784430626055418a916b1aca07a46f982770d1a1a140d481b1062237843348659168a)) (q (ReplayFast.packedGroup 6 0x1cae30f838d06661d543a887b10d961fe22b0cd4500661c4c38d8715204e1b84148c6cb24b20a442b04709857a093a2b0c55d23b6019228fc6790299015602a8ccc88570cf432085f30d62147c3cb84491a9e163c2158526813b0304016409783aa06b40c68097013a19e225ec42522e612f4940455f8132033a27ec56109fa157a37dc0311679153e2a7931e833713540b0842d076a028c1ed40198032066a211c0190845059600c816482bb00640ae460980321822075c01901d5004600c80108ddf006461646cf803246ca366c01921e5043e00c810e8d8300648b645a78032169a35fc0191bc91ad600c90dc8c7b006431e412f803204ba33cc019204504ce00c8132805b006401645278032149a33bc6550b0d194e1da82da8c8b32dc726463b87120dc223ac47511de239c23888de88eb11d423d846f121911d64908475121118d646d88eb11cd180626a90e68b8f06c43b145b38c3642e2291c1cf0635147e320910c83d303040f445138c82485a232c1d308c902ee25d85b2811b00641178123017500de01b808c885b12ec21645118afe4442271c373252907ae0f5872a89bf0c3473f4495838240b2233c6a9012100ae8de80a11355005e015851f014200ac28f8d19002d0b6e05c8724805700ac16d846705be0b7424a84df02ae073c09180a9061e07c443582b5056e208c44486a906361d240d0811f024221bc2c1887e892b00ac23382dd05be005c24a86b30a3e220487085fb10d5119e233802b092a21dc172889d0a3e005c262c59309b24c2216dc46700560b6c405402b892a092c0f881ef002e435c01588c7117621cc17882b7113500ae0f881ef002e435c015882f08ce22ec15a860088cf092c24a402b8a3e07c40f7801721ae00ac35384c4805707c40f7801721ae202424a8467116207c40f7801721ae160c45f86030242144428f802b11360a8445d85c70bbe138a015c511039207c40f7801721ae00ac3a3831b049622ea233c51103e207bc00b90d71012072424a824b11760c6c3a390e508ce226a288c51f03e207bc00b90d708fe131626888c0892b147c0f881ef002e435c29186b7092a202446290810812230224ac523055e147c00b852303b21adc262849505ca048c18785250a26148428d82bd05760a9c400888711022214412886f0152166c26f8510892b147c00b85230d6e07642628123061e201445488a30152166c26f81570c760af415d82a712fe20a424a88988c03226c17888728b33119c3d2451f83e207bc00b90d70c0207c40f7801721ae147c157859910b518ce2fd82c28a3f18cc28f82e105d621da28fc1f103de005c86b851f0c67005c0f881ef21ae0abc300459d84e63c12291c123045e093a28fc5991175082e22383da802f147c105801703e207bc17c83030a461d0c42d451f8416005c0f881ef11aa0b7c17b88cb0e86219a105c01704162232129c4cb0321082e43b81f103de082c17d82d302be2142105c59d10ed05ae35e91cc802f0924157801702d6082c42b830310d5082e0f881ef0415005e15d82af057a144c29285ff03e200a40f780170402046c105c7430a3d05ae153881f11720aec0b5824b124d05ae42681c9057a24a409180a902d6232c105888c82d71a94091859b061e07c40f7816b05aa0b4c48d8633029e137c83d420b909a0af449481230416427c397873d2392094c15788aa8c03180431a887305fa216231ac2e505ce2142300c86b11360bac42b451f8a3e21ac44d82ed1155147e28f82e905fe21ca28fc88d05ca232a16dc2df1001048e16d851f0482180409183ff0486206a091c123048623fa28fc51f05b6090c48e82410c011896359917c8c03147c16d81230c4a180440c46258a3e0b6c0918409080223ea300c3fd1021167617188728b33166442882e110e5166616f82f710b115360e792e68a4721dc46a82ed1175147e8e681ef05b61a0437f823c8a33069c2c54123818616b409145118c76055c24ac1c90d4a41ea16dc86905b6224c16f82f91122125444b42db85b62244157888f05ca21a2271c117051d0b6e15781f103de1d0c42a888f21ae0c0444b416b82d60b6a24ac1f103de435a233c605023e1bf439e87e10282472431280f5234d116616b82d30af21c821fad3290efe1182010c47300410e765fa8a8b094a2fa21a5c5490a621572197c91711cd0cb642b88a50946228a0e3c1c7038a070c4c442db83e207bc32682da8657072c9908c4c86532e3c94142bf8d1219a215cc6a109e10ab601a854c852f181431242478d0e19a202ec6a50aaa0172122c77923bd054e35a90a2823b1a9c41d402b8dfa1f840a082830c4900860908c4c80330084015832900320cbc0a982470d8211242258635065e054c194824708961b3c08b86cd048e0cac197919b0a4600ac135917b055a0cac197824708ce06940a9923b0cfe13e4360868f065a06d41fa834b0d0e125408e86010d9e466c15c884b116e24644bf88c9039a055c12982970e7e320444a82dd04890ae6156832b065e091c23381a502a648ec33f84f90d821a3c19681b507ea0d2c2718687092a0474300919b08fe1a9c416883d105620c4186863b04a633fc39e87ad0b3a0b741228826855b0cac197824708ce06940a9923b0cfe13e4360919b0a4600ac288851f0652146400c84490896406c15689250bf6) (ReplayFast.packedGroup 6 0x3ee140828301f632c2101c20319ee0a046ef4203800e0df42098437087211420f5c023042d06f613b827504e6343c0bac00706fa11142084061809a032403040fb800e110c1be40b384fa43aa058c0b1007e00d462240b1997e00c462c4051843e109a00fccf7245232c2003c01f19c2449c00381b909ca13a40d584e71892013467e805119de111c21d8cb1029a33dc06c8031027a42f42f989c3001605b41cc8065082e03ea028c01f19fa3124670912700160e3c0f68233183e46da00fc00b003e0e4c946401f800e02cc05880f5224e127c27281ab0366139c275801f051201440ba8b5501ee2a240c780a1133d05d609c843b007a03d424f86950d06139427481ab036613ac0de8175217a17cc284818f07aa02842df89a0837b4a7c3c7813d037901460039127016202cc00f85d1051210ec07a81b909ca13a40d584eb03d601441b5929f029a00743c78483217907ae0dc81ab09ce05345084051800e449c05880b3003e094421d803d02ea01446d18207078e0f2426d8225246505d66d3878f253a0f1c1e48df10a2248ca028c487064e001c89380b10166007c2e8834503e21a5434885530a4e158c21d803d01ea14c40f681e700a2115c20a8da10e1e0f1c1e48713044a07da028c49f09ca13a40d581b317c2128c0c88a86803f10ec01e80f50406139427484e713da007c6258d671ac601443ca8d5f17be2f841aa84a313ae1d82028c1b90356139c94f814d1ac2121c508401f88760d141a3820303da007c94f8051183e04f43e9879680a314c427284e709d61e2c633878f20f233645f4401f93da00f4298820303da079c34a86910aa605d43c58dcb1ace01443d487e7064e172400f871302da1c3c28485630f1905d60f68c1f06961e5c3da82790eb6358c2f58d5e80a327b40dc81b301ea03cc01e853103ce1394273878b1b96369c3d487e7064e0144389832f0d8a019c01640b3816203d41019127093e13a427384eb03d61cac22589e92542034400e836b0166361c60f86d0816700f4298833324221d3c3ac82790f161d6c81386f91abe307c07d8051099e45a43db835502e205d405984de83d702c407a8531093e112c08292a1249e0e343c540b1800e104422381eb000e1044223828d093e1a2c341834f0162186c891866b0a1a1e62058c411088e02c4101472b86961ef43ab91e103da127c07a8797089609e43b140b1801607b4298834b0f7a1ee43ab905923c202c46cc834f04fe1e5a058c2290cb640dc21380b08ac314c402685608da333bc6258d5c8bd7115c1aa450989ca139c1ce8ac509461284548445189ce13a43bf92910f12331a103c4e509d2081c1f38db51b5e13bc22b8be0840f139427384eb17ae2f54277878e837b31842438c5e81ab14ec13d92f8816335ec94e8d40806f170c2e287ad19ed001e00587730162035407a803d000e06f4103833d006d081e01e828503f21c6438b87b120b2114410385070b86136c32a8cd489b713a42738d6d25223762103cb33040d114601e828503f21c643d885c50f82081e3f78df0837b127c22892a10efe493c0fc8d9f1b32357438c86550b8a1b42003c0b101aa03d40058d29000e1dcc0f6849f07aa0f3c22892a10efe493c6cf81bd1af503560058d290162001c3b980d483d70e24082c39718b10356208800b03da127c345868309ca13ac33480d507aa0f3c08286590502493c6bd81bd050e00345b983f716c906f634581b31aba0b5c2e2932b1a82086c16381ea820b002c6cf924f071209cc0068d7281ab127c3cd868b0d06127c334800b0d2a139427380d5067a0f2421e85bf037a034c3e1810481a70a0406941bd89ce38546e28ddf1bee16d4243839317d5035606a8d9f1c2a417c11487590e3a2ea206ac281249e3664069c22903ea1c6438b87b120b217a4283909a8163002c6948007016233bc68787730cb21cac67e40b19a1e002c24f86950d161a0c27284e709d60cf41ea86650b7e34244d086550b6a0284363400780161dcc24f81ab036614240038c7f016205ec07a818f067a127c34581bd0d0613940d584e709d6034c5448a8b09422a443328593019e2682069c3971891001e19e8007195a02c407a803783721a0c27284e903561a443188df7029a42f2003c00b067a06e434184e509d21a440038631193242f430f905d16222d9c1cc8c40800f002c0f6849f09ca13a40d581b309b602c40bd803901ea0a140c787e703f2001c06b80d50e261c6c38c90270dee1bb43d88c87040e03f401b830f0152072426f80d3153a26742f5450980161dcc24f87af0a12367c64680b102f603d414284510fce4a843bb45098f5e002c3b9849f09d2139c82f87590e3a360c2848cad016203d44d3877c8a130a1405885088f5f127c6878cef18fe02c407a87cf08a21eb69508ce88f3b035c6b9479b8cb21f123cccbe507b11e5e01e8d168f2b358c22b8d5e844b1e5c3ca929d1ad634241128ce48f2b1f0c11587948f2f329c63f8c93043e121c583479599e6121c67b478f9b6a121c6e5478d8bde149a3c5cd6704f233f23c4cddf050a33da3bfc77d19ba32c413d8cba8efb2b0c6b982791a1d1dee02682028eef035c6ae47738a5a14c4687476f8b8617146c08763a54235720cdc161085a0d1c0cd475f8b7a322a39fc58d0b22149a39dc58f0b2a1822397c33d17e9))))) (q (q (q (ReplayFast.packedGroup 6 0xe241c58e4c89bf142426f8a788a130be4280c2f7152113ae17c85f489d3250c181898c89cf4bbc53c44e5951a0bdc5d944e38cc203ea26fc303176d0dc6297910306e1136e02685492461133e2028b488973057403b448f81ca00b2243c0cd019601da22dc7a50f421e0c3c9845b08ba19d40ce848e890742dc8fe4451835e06d407943a7874e471a21cc43908a1115e305897e8873115c21c8af488af138c1fd8b0288a3256c4b0443987fe2bea210c53b084110568368676882300e493443bd813200b21d4c22b0ad212aa1bed1fd077a1b9a1bbc97512f50d56070826a869f0fe41fb8c3286630fe454b426184c20cc41fc8606866309845b0840316bd0cbe32d858685af4b3c4c242c7858e0b461688c0f07f626d2168c40513490b1e4cd8bdd07fe1cba10cc2d1043109f61148275844e3ba2130cb5916a20ff45ab425b961e2bfc57b847115f5091625384a11511059e0b38163005904ae18a812b00ed08ce2128764811b023411e42258a5a4092103c6430cd107b6041807680ab14dc0fa4007800e01520dfc0070a9d06e6003875e8367001c2fe41ab800e12e20bac0070b11055e0038752820b001c62940ff800e4aa207dc0070c51038e0038c8481c3001c2ea40df800e463a059c007207102c600380e0815b001c0714095800e1a6203bc007037d018600385d7012900de1f8915480070024001808e803f48043cf400d82f2089c12d400b80724802003c00b003e361c67e800706fa00dc64c800d078a36d2006c00d000e0df412a83d11be100de00f8d87000e0f4c1be401fa53208cc67e400b803e312400680370bbe0184005921118b1002e624800d000e0df42218c45007a002a030c00706fa06e434184e509d206ac348837300c23164221814d0c6242f2030c331020900de003837d18f2110462c81050466312200fc39502ea00dc06f800d000e0df4059801f051a110c68792111b3d007e1ca817501be07b4006800706fa1a2c27481b3003e289c09e8cb119ba17ec144844118460b5c65f8245173d007e1ca817501be07b4006800706fa1a2c27281b309ce13ac07f80b101f6343c6588cef086e17ec144813d13da0c84670801f14720b5c6748a1f145a28cc42390a9009a1bc437986a1174627f416385350d8a02b436e81570cba0ea403080770fe103ee006868b09ca06cc07d813d08e6337465f85fb05120ddc61a82d705da2e9a07fc00d000e0df421a84411bbe343c66e80d9006604f407f40b3872a09d40ba803701be0034003837d040e11e40598225086a11046ef8d0f19ba036401980ff81fe34ec37986dd040508961ca803704ea05d406f820708f202cc27281ed08e220fc2738a2b09d6286c4218603001a001c1be868b036602c407d8d0f196233bc21b85fb051227b4670801f146a0b5c67490a9009a1bc4379869d13f20b1c29786c5015a1b740ab86230752018403b87e88167001c1be828d0165081e1ca817501be07b4006800706fa1a2c27284e903660894512813d04c20a1c1468443022e0b5c6878d9f153a081c5ce4261801a001c1be868b09ca13a40d98cb119ba17ec144844118420b5c65f8b9d048b0bb41bb422588fe0cf41ca817501be07b4006800706fa089405882611a1e10dc1448cf7003e33a412286f084c31a2c27284e9036609842fd828914520b5c4fb82ed217d09860068d9f19ba113c29e90a925421e72112c00d0d1613a40d98287051a045c16b8d0f1b3e27044fb820785d60dda0f6c1b903564bca06fc00d000e0df40dc84e509d206ac4bf87cb0272053422280b38886081c687403782ea003401b822512fd00de059811101660a1c07a8037072a0034003837d09ca110c08b81ed04fa33a467780df006a347c83285390e9e1d5430f861d0e6a1de43d882611582477c51083f508e227120f6c395001a00cc005c00b03da187c68b40b3816600dc006832f006614ec0fc87190f6208942f3432f801a32c4018813d003e1bdc3ec8b33001502ce1ca800706fa10e49508435065e0d3c0598ce8869f003429d89e7242204f465f432f800e0df421c8435072a0cbc1a780b3996233bc09e80b2869f0cbc003837d08720d3c09e8cb4869f32d429d800d0667035c8f3432fa542345201bc395001a001c1be84e909ce14042e080370b8a170c1978333027a279c6918433086a0344854876e866713a42738b08865f001c1be8439050e358a13ec00706fa33dc21c8cb082eb0e5434186910c6205d409e827c864f00cc68b427d800e0df421b800b001a03ec2208cef19ee05d429790f084eb0e54006800706fa06e434181ab0d2209d431884450bee053413e89e285072eb42398a0084fb003427284e916a611cc5ab4275801a06e427284e9035642f40a6811116a62d5c238897e8467003490840fb801a002c69480fb219d02ce29c80b2844b187c00542079b3e31e469d81bd806606f4608410580160e3408241bda11e080a07dd07704050036006800706fa03ec624827f088a311207dc00d000e0df407d844519fa09fc20840fb80160e64006877b000e0df4222844108221bec371875906a609fc677400d81f6343c13f8df7037a35cc66e800706fa110c6cf8c79071e00348dd82291c29080e01991e881f7080c2e181bd05020a0c67480fb19de14e40058cfd071a187c624800d1a3e34243aa86571801) (q (ReplayFast.packedGroup 6 0x175442689bc8bab0bdc2ea41fb83f6313a267c4cf12e11ed642587c50c9210143da416f82de1eb242acbdd13360ffc5fa484d85f2272a327c2cd0c9d1d86525893d07fe29123aec75d0ec104d609a884c8573074415c41fb8ad607ea426c0c1257d212e96092cd1285202640487b490930b5c5d84339a0b60ce2423c243010d21160848183000e00b23dcc4a5184d0a0e14187b908fa11bc501482b9056282c17689f4908717bc2fc852690830e448dd41fb8a6e48e40fd483f8f6e2a2a20ac537082a07da41ec56b004d20e622184f8906f11043ee464f8af2193a41ac0e904d520ce2b584aa877b027c1de4831a4c24154391482f84563b6a2d6c5ad105d207e40f8e8d071239c240fc39707163fa23a9c81f04521d4a40fc81f1eed0e1672483851ed120be061823c8e571cac1ee482da4121132415c2f905be27fa137c0e904dd105e20b80fc905312ec2564677823219da413c33d228d209606580ac904701f4410c2392549207e1118f4e903b1bbc16d481b887e413a40cc4470745205e1268972902b03b416c481381d209b2350c6990d41204637783ec901f3afc0bc8f00901320245db830114f1036606b80d91f8d20367e48f3304f23dca405c2271de11c3e773870f2011143e28e850e90130bd41798a90900f2edc5d884a1175d09f65f08be709422f7a13ac275045a09f2402c53b2025097675a825c85170a2c2df41ad8512114a0d2c1ad0349200658c83f716091e6e26f879a8c631a4c34286308f87142c87740e981d21f0a2e0ca750b824c023ffc65b1efd1ff626485a10aa51fee29f81b30cbe165a3fcc531226e07da3b1c0ed01d21d8c13445af8b5e03ea3f8d303141a28741fb8a3086970d2c298926c8fdf0c0c17b8b4e8fd3198c31147e59dca05e479947e38d0e19f431847df8cae41ba2eec68f0d12177437747dba3aa0f72198d19915160cc455246098d621822287c50f0b2d107620e83da8f2f2a644a583ff15491b1613f82731e3d06960d2818c8d0713b4341437187120dc2006c27f001910b600b842c86ab0d5451f46498d8a1e5a1aac2f106a9172612685c880a314dc02842978d520a5a04bc017012d183e354860e84671924119473f8ba229822b9c6b7040d132600b873e826304c42b943c1806a0f0223dc47b099107fe18681fe8c1f11e430744ab845612aa244c47909111f560e992188fa7075498e47cb8f662bc212ccfa91fbe3e3c12c8fda8e731ce47a747c58f8a1f2c17a82fb14c51f3e14082771eb103de50080f714f11f2e5a4830114f91f165548bcd05e62dca23dc8492576210423d88328f8703b403b47c1802e1b3a3ddcb37164e0ba459546118c222fd23dcca0508ee2f0a3dbc9c508ee2a72099c13308d11a668dc869914011ed652d8b4705f62d6a2dcc5b9012916ce3cb85b28f5b421c538479d8f3a27423cbc79724822bca3cdca4316020bec57447998f362bb21bccf5f04fe0de2304c6090cba197c04a47958f322742314c1610c511e3e3c787950f5a27623d9ca4f05f62c8a3d7c2e11a651b7632186dc8f5b1e5423b8b0a8f3f1a24335479d93be0b8c4e7479ba3da2c723ccc9df05f626e2314c1b10b8e057c314479785ea0bcc52847958f1e11bc23e89d48f1f274c57d847315ed16ce55e8acd05f628f2087c59f0b42006200fc039003d02de2d989dd232902d605a80b7021d0e7629684da848b0e741228a9109462fba3c6c1e1019d1e2e75d82211ea11e26113821b1d991dfe3628a5905f229a23bec2eb14b11dee284821b177d0d5616f82f714ad058e16c816306aa0b523bbc315025e00b403b80ed053d1a2e3458ecb04363ae2345c221044e3d3a071c0a103ae422c96c89ab019e038c3454773874234422abc52f0aad1dbe30985528ecb3ec496d8ee48ec70c4c03b475b84521d6a3b0c7611c9d1cbe3978f4a87cf08a41f347618436397a3afc229072e1d6a3aec229044639023adc2231ea5097612e8221044e3d5213ec27d1d71155e61e85568eab1d547fa83971d011d561bf83811d3114f61c5853d237d1d4e10d8fb48e733d1c7b482591ed90d7e1af802c84b315b412c43e784463d1212cc07507ce1d7412c472f84363e22395c44307bd1bc62bc82128dcf1b9c3788a6b05da2a0a13ac2751eed1c3e1158f748df30da44d891ac8de739241158e2282df1b9c0b746f185be0be453b46e785ee0c0c1758b928da31b445db82ed17111b7635986668da30be416f8b988d8f03ec070828e8d8b0bc417e82ff15051a865028ae117951a6623d8a088d2b15c4327469189360a7a10bc083042d1a2e05a86c08d071b1c25384a1154119de085802c886310c4293467599421ce48ef465d8c1218c2314c1b30c9d188e29f850d0b2d18762ca858f093518561dc87248c232e541748b568c173a3c7f583912011181e8a691a88bfb15c432385268b7316e430985268bef1fec03245f5839a24c21bdc1bf06d90de61bc8f2b1c760dec79743798bea0e441bc8e328beb38c41c28f2489371854308852682cb059424d45eb8d4a1a9c5f845e78c5a18bc04a45d781c24072141c283176117561818a0a8b932f4c93245c194fe0bac5c84101945e0402108c07d08b20842275c07b014913a627584e88b131ac4333454f9c9e0e5c7c04539998a0fdc4c34511835e069c0c845098a1239141cb8f648a13) (ReplayFast.packedGroup 6 0x1dde2848cf509cd199e2da84da8c9f324471e4619912209120d2c1a50356069406f45d3853602d403b43f7a4922bba1aac13d1e010b86170835514de0b7c53d435585d60bdc5c542e786aa0fdc173877c85d32afc58082e915b90386070864f0129171e46b8af2824b2dfc507812513e1118e23185510ba618620c2c7c1030915e634086890ccd0ec68f783b103550da67ba85b51eed086610e8fb281070da495885510105033e44080cf05e621c2041c0830b8e15e410c47218e42084428e87628cfb0f3c8ec87248c23087c72e455fa56a157a2fec0170bf90b865758a4505c22b7a05ac083059649f44094097816a043404b905c8abf4a5c3bb40cfa57a29e205ac0cf074602d2299c85f04e60a0473540b5819e062415d80b5022213de27b853314860bcc57441dd89de184205ac0b5002e07742af814c8cf34acc865879a8abf026404f86788a670bc417e8a788a4b149473383891cc114961cb838b1f8113de5a38abf05ee296a273cfef072e39da257c89d13510c8e3628322894b035c25742e795b60b9c52040b5802e02d2224c23d0b5a4ac20d8c1b1035e112223ac6870cfa1fea224c0e90e7d0fde3bf877c870b2b245638403157d04a63d982f905ee2ab2067c0cf0142033c0868128825704ac7c085331f0504ae298852d0a563e12067c12b002e02d4067844307aa19b408882bb067104ae09481dd002e04aa1c1c22d1d790cb61c283990706391a094d1092609049e0fc92d11009033e16080ce81b32c5c25240cf856a0364223854303ba17fc2929109019d0366220844701b202843e940d9824e077427b85ef0bf617cc19e84410876111c09c80d9055244248e0886102520cb479990031ee6401440689cc825344240ee91c102520cb623a80cf819e0774095c0450132147a094c24d198225fc5b78a6316ae15542244127888210ec22390b1207903660ee84f70bde17ec2f9833d088210ec22383470576077409c910921620534095812704d6157c094832d101a3ccc7b9900701b214dc8f3432d83ba4704884847507ed04a60ee824d09ce04a4196851f01324254130455f87aa033a273d10903ba093443283f78abe147a094d10903ba42c4095814d2382177c12683f709ce42143a38783025242545ed412982520f2404c888f0cf2240447788b522322432273cbc715010fde0ee814d2382442427387d5019e04a41e48099111e19e447b83f711bd139e955914f0aaa139a2a9c4650aa5216e232885b03922622436d10b010e097242dc4650aa628123dccad108322b523b7c023085204ca2f1cb1d0bc6259a2fac639203a1b222d9c87521fa1024439455383a217d219cc6490b6503ce00b802d01e602920aec31102b906ce0d9833888a7134c2294529987226f2238c97f12f611c44bb4451812a154c211408d847a1144046415d8a520b0a079c15d01e5034e32b80d28337005c0cd4577914a421a260c5a90edd08ee2bb823a891f07c424740d38a66034a215c4c10855129658e8b13094a292a3c5c82102e915ce8968573135117363dc8aa7155a128455143bb8b9a473c1dd89608f131e243c542bf857e49923cbc79710b610243cb886d10b51fbe0ae81928eff0bf41aa82e514d516ce2d987ef0efd22a62d6824e914f004c6f548a585e20b9417f8b9282130454084802c902b1c2c93547b98f72129c2518c2e84d309ac40a82689147163c8a247ef8fde16ca450c3f1049d227e04e8724913b15d48a2912c82eb05d404a48358aea44b48f78835228903b6135826901da43223bec35516821df455e423b847647ba42cc67f10b1226e0e8921a8bfb17f416c426781d2099a364c6c916363bf244cc1bb0d2e1c922b8c3590b520fb20b1c5710626192c0b18315053a06ca447c72507de16a41b7483f911e0e1e1c38b5888df11bc41f8a8708e626fa44bc09d0dde1c9244ac2c3209e42f2449c09d07e522462018682911f223c4be840516dd223e203840312f51856016809d0c2921d643a898a82a305440fa444982fa3cd2073c44901ce10ca43cc87907120e2c74d4845830e211243ac87513112236033809281cf039c2294417815e46ec39b4065882e0192444ca631282102453247b98f7230d213bcf5b04ee3e0a443c4c708a5221601a803f1c59220e30f85e491032d0c5a382e114b521fe28686910585207e0d781a7031906260c4881e82df0c44189816e90f70bec54648799cf20e5c7f84877979e2d2a43ac3fd0812261a3dbcbf917ea0ff45ee446f8f6e11f423789c090e710045de409d817a0272438c2dd14d902d696c81dd019e02d40a642bf8d020afa123c67f048d21be0bc8efe90db0ff44a3476f86c21dba1c3c97308122d5a0c4c395070e0e4c73a41858312061403b400d80da0314006486b8192311a1a8c54906a121a631e8668859f01dc167881290cf04bc14f48638f0a118224bc161092d218680e826b024e053242fce5104ee390a42ec44f032e08023e7c7cf1efe09cc7e9463990ba09dc31c485d9f9e09cc7bc485b8f2e25242008a9690b31a1c34786930b711e6669b80ae8ec71d8c1354339837e149a0f5c3390b0905d62bc82cd03d605d2310c6210f31215e893879a8c4318845e6830314f9188617c82f7155107ee353862083db07ec6394081810207b2426c2430e41212e2c3906d00a903fe07f8b748bab))) (q (q (ReplayFast.packedGroup 6 0x3514114844e84033f5c7358f5d1f1a15241cb85310402156c38f87bf045e1c7422c8d4504523f62100cfd71cd608047918f5d1f1a0e5c019804d003e14c42da8fd9079e116411783f1190e0d44391902704361b843898fa500c6433c99590d50802102417f917b202a420460744599fae39ac22c813904023c8c7ae8397003e35bc12791851f4a0abc10d912701a60d0c0c587dc88b33d747eb8f8d0a9239ac1cb804d0a62080c1fc86db0dc6409c3df92611cda08bc227cfd9230a086c7d242019eba3f5c7c68e6b01ea08041cb85310a92433c4f383270e261c5409e90270d9645c42ad91c90c0a16dc824401f9fae007c1c98fce803f03147c68fd70a923d742988d6f1cd600cc02680630dc61efc2ae861b003d109e064853c81a7034c40a442381921f3436f86e485df0324333406d80da1ca437490592182024c177842686bb14d41c485b506b90d7e35985be86b719c43b7835e8637119418d4359809a0fe21a0c6430cd5004600882c2867f0b7c5a142c98072344c22a42318576093a0f5cac9157e101c4a841a18d1604020a2c2f305e20162080c19508a60162077c5b5071207aa06ec44f0939016602c89b901ba067c52540dd89da01644dc80970a41016602c8a4b08b201641268a4b08b621441ac84230ec20d04118835b0c2a1c2c19f4073806214b42e280d70201016e0e5847901dd01661df893d08ee28ec2398a470242072402c915109f6425c26684b3034e29045288a490d460ce415b8a4f08f2180c291874708be1e0c5228461069241aa02cc51908ee293451d8473148e214c42785890d4a180c23c859b01520724187812109c24ab439687470e921d1437e878303421c440a291a900e6123406e82c900b2016c36b447788e6291c11f8a4108ee14641218a4d255a1d1c3c1854708c114663b48a4e88ef11cc5238a4308ee090449e823f148204848b786fd0e8e15341218a4c88e711cc2e4449d86ae127428c83f288e7170452191cd077e1274239893c8b8317042e4c16b1499170620383bf1279116e22d8681239911ce2008a4488b7292c22d84731499116e204845b1279113e1ab844e8b13425c5204473849a168c3b0445b849a116689385da889f1a04347915c86b3290c2ed840508b108c65258589076a29241db8851067a108c52686ab081224f404b83ab046226e41a48359148e0734239812109e21e9422d86fd0f06104c2308a4f0032113c07a81408b13292c16d8521927a10142048a43149a0cf4211ca4b049a24f420283a31485013e0279084867f127c2d188510a420ed41ed914b0ae20cfc2114521962e164c4134459849a24f21c2c24d0709054629d815088af1a043cf4455807207da1fcc03319650f8e8f78724878713640ca434395fa25642048afa86170d84235406580620192170c30d06162dea15fd2611ce10a7e37a8227223906ae02e8ad8830b4b5c547411986860122041c01701c6007c15b83d70105034e04b8824815b005c071408384920ce2012c6a7057d007e00b80e30492025c041801f048202b401288a72302449c4d5824d077e0ce486487d1100a033a041c01f022e007c1438241049202b401280d31356093419e8345078e172416d84af05a64acc4d582d3049a020c2e040ad804a007c04b80a107aa092412080cb015a0a1c069c189224e1e6c45192b2804b0924012408387f20b82012c083003e025c069912509aa045c16192d91356038c1f183df0a4200940f8843d0786459c14f40d3803e020c12080d326160ce2069c10b0232005c98586cf0f1a034c19e886d0355034e00b811902161b3c3c6930b0e56021c12e818481070924050801f012e032c05682712616020c069885683571fec1d1879a81070934050801f012e032c056930b04e202641df86c3050e090419e843d030a1e6c31086e70baa11f416284590ea639f49769155010608a422a8f571ef219d47b841858ff61e6a069c8790a12034c3bb4113a032431c0d5410783ae064c08381130309114e75587e4857f1aac58f401f812e007c1248453213a0afc89383d708ae1a8417880b687af005c5b687e30e76162215fd12708a60f5c1208249003e1b243e989ab213a093498584d30b2a0afc13082db010e43243be45db8bb6290a229c01f07ae114a2edc4031499114e12487d306710f5e05083d684cf099c3b1815f0c8e1c8416c43d787ae114a289c3d507a619b2229c249003e0ce2219d12704c1007e93185fd051e0abc15b82a310be0904985912708a616542c789ab17a60f1c1e882db0a2611341238097213a2b8c4d592d904a2093490485db01e210cc4458643219211ac0df91810d36019c00f86a106361d1c39e87c10fe2303424091c91701007e138824d018a2eac1988eab05ee40147b9801f1dc9217e2fe83d787ae4c2a406cbb105ee2a2a2fed263051e0abc15b82a3077e20344d5885f049a449c2fe886583121e6a42fd1270c42025c3cd885f04ea1fea2fec54107a217f4416480d85460adc157828f077e188404c8097224e1e6c0c483d507a61134406885f8d4202dc17b919c901b09343618e7d08c61e2c3a987fa87af0f5c96f45fda62a26a42fe47fb8c4209343fd4805880617023fdc40307ed1f4e0eb87d2825304a45e8830315011f4e4d5818c8f83025c1268bdb08fe1fc23d9ce4d027a3bfa3bfc3951c99) (ReplayFast.packedGroup 6 0x9f61968644844313344d492e5212e350c0ed854110c908668fd80b3010507be8fd84e30ba208e444e40b3848215d4871853f135217cc330865f0cc642748fd809703de46142578215225a021c2e882cb0512004c01190af108602cc13581bf10221dcc1d084530661074639b822119c5066e75e82211ea5063e2ca863d0b7105c68d28800814f4a4c161408b8f6e0d3c6098403181d01be71d83891c6100262d4800907da0d841b282db07e201bc145870880eb284c4998409142901be03785a90e4a069c00491ab036a05341f6836105b615c444c851b0a2a142c304808b00ea3fdc74380a71e61022e28a85a90e4a0fb42b882db06c200240d391ab00de142c44c851b0c1206d40a683e502e2022c0c7819b0c36151428a850b0b2e16c42ab419b9fbe3c9c0538e6e831f16a41f688990ae20d8439281af034e06d40a6800900de142c28d85150c1246ac87183d50b2e0f440c781a10f1e0d1c3c4842d048905c628a81a72356438c0da814d0a16165c30d85450b6213f43de87750aae102c207819b019205c478883d51d45066e72c8e5309de0f4472d41718192029c76583d51f51022e30d85150a16165c2d88d2b245a13f203ac5a90a160fb444c851b0a2a0024304806f0e4a069c0da814d06c20b6c2b883e5011605c477f90e31e2601d42b683ad1e560f5475680c908b505c60d391ab0a2a00c40538f951eea01348718fb300ea15b469583ad0ed63fa437183d500c6032477340a7827a284c4998a19081228543c782f904960a0a045c06f0b521c940d38009235606d40a680bd035e0fb41b083650ae20fc428d83e51d1a393471d808b1cea47843a7903507c634ac72e408b87aa389c1e886c1014d01be2d48725034e00248d581b5029a06bc1f683610ae2062403783950726393471d808b07aa389c1e8818f014f3a4c0bd846e811716a41f6839507260d842b88725034e46ac1f88e9907c618443c7406fa082062400483e51c6e00f4053808b09fe14ec975853120164bb4746844107aa401496e817b00de03243b383ae811716a40539041007a062430d872507e20f940b883e30ea60f5496e808b07a205ec3b241718a8a14540fb87130e361c5c38a90350dda4164365817125ba0f549768d2b1b56438c7d941718822101c06485591d19029e74183971fed022e0b892dc801316a41f683610ae2029c0c483f105b61c940d381b5029a12cc05e83e3208238dc045800902da4a9c0bc92dc80130fc41f185a907da0d842b88725034e12cc13f800882e305c41cb8e831cb2087416441719d1a0fac7d9408b8a764bac298900b25da11041ea81a0801300f40c4851b0a2e142c1f281f90fce1c4c38d800901a240d43768897008a4b740458e831a563962045c0c9072e086404540a787e215c42d482db07da0d241b08725034e06d40a684b302d2145c0cd84db014e05c424f831b055e0a9c12583e304fa07442f586ab17ed09f657d8b570ea61fa42fa41d183a213c43d28783081209f218dc5190636074420c84f1229a13ea28cc5190d4e1aa45d8451997e61abc5da41718b521c940d381af032205c227dcbb508c2280218dcbf314262ec42308785063505c62d483f10ae20b6c26d8171049e18943cd44e1976210245d9417187e215c42d482db07da0d8439281a7036a05342598517055e0a9c12583e30a220684385826b198220fa053c0a7133224cc4ca896b024211840e686a7061e1e1c3c087010e061e840a084f1093e05c4288894489b716a437f872484fb28542308bf6833726446a18be109b62eb4204841917c618945f3827d094e066c54344db849610245f144b39a8642f2145c6b90515127626a851087c716a428a808707c50f061c8852f0781116e695904708b508161028e3e891b0e5c23b42059e82081478143c1a44200141e044778a6216d481884aa840b0e5c787804d040a3ac4064822724a908167878549040a3d0c73687bf0e3a08a46a242059e1e08141ea8f2c840b00cc1cb8549009a11dc21382051d6208bc8dd82950b6a3d0c8c2821b1e2d11de29883970e461d5c3eb444981920e543fb43fb8b260abc26a879b07a206221cec0c907390dde1bb83fb080a2d7a222c1af034e063a029c5ad00a6112220fc7d1100a4aca20bc68325150a46415879c82df102458e40cf8e9e1d643a890270dc60a42038c08902de1cdc044816f00e202bc0678417003e09cc9229210882f02240b78071015e105c14092110716314220bc16f083e02ba0b7c33d0d0a06a441c83d5082e033c0aa81b70d1a1a14349843d088611a433290bd056a04340b744178c62033e40c81550112111c39b80af036e1a140d4869306221e641468417087e1114908846909f2033c1788282819f06dc189831120ba033a20bc089082d11ce6dd8e06882f111c20b4217980e085c0c644658aee11945a78acd05be2d12232c6510f5a0bb417c8b4084770fb411d83ee88bf08a41138ec888b700e410e91fc88b307040e289d0889f00e411592011b81059e0b390c884b7479412d435182f2016207ec17d01f9080629f931324ca179c311401f9eba3e347eb8531003e39ac0198397009a080476c80c90dca109c92a84db0db63f0c10e822b0b62409c7d28fd924c20f442a0822f0ae6093a100cf5d1fae3e342a48e6b072e14c410085b10ab61c7c3df822f0e3a)) (q (ReplayFast.packedGroup 6 0x197c26881bf01e60f1c1f9806081e7198c02b8195088e198c02b83da810b198c02b81950686172c34780170cbe075c0c9858f037e0eac042820a80af028402b8447079e164c2e5868f002e197c26881bf07da01861cd89a080af198c33985110686164c2e5868f002e14fc32f86610b1e18740df80a10136028c42c852700c212348b0826f00ae03ca246c0170c3a07540ec84218be618ca030d29100c245ec0ec8c0708410d0e331862b1a6210fc1e781948677043485e4123845e048c2d3416982d20cea17ac16916f107fe0b481fe85c705a4382429982d219ea0aac155068610142038b18819f01342a480ce8403164c4d04091925a0244276824b224e0552048c605023e1a9c23f81cd12ae080417186fd0e7a1f8487282550282472414c82970122013401885c50a5a17a43ec839723410b8e4ab87472109080623f82fb05ea01644a8811705c6257c25090df0f4a1cf43f0820085c711fc17d805902c212fc171849918161234209895d0c0e437a171c64d05c62552246c2fb00b212fc0b084991816104c4ae86590c1d121e21c824d142d11d617c8256837f14fc330858f037e149a239c13d01f911b68488fba81ab195406a4451a61e41c221ac00706d5109e22f8eb284f309e43b841278f52049a210c24f0b5608f202ecaf113a22bbc02e8ad08783168c256418f90de3af2006c00d031d09be006826e810300340404113801a044a0d2c00d0349041e0068106876300342e94267801a099a1d7c00d076102d600680b481c3003407041b3801a06ca1cec00d08a10dee006878a82eb00340ba4371801a20d21a3c00d068d0cde006881281d300340744335801a11d2192c00d0b5d0c5e00685b8862b00343634313801a0dea188c00d0bcd0a16006848680c300340304007801a001a0dfc00d037d06e600681b882af00340ab4105801a041207dc00d01f502c600680b0812b003404a4077801a01da12bc2570a72212212bc849080a331211dc6e7047509560e59142847701643d785c6843f02f4084421d847212ba109c6f31d1d08068e491a7052d07b600681d509710746006820081f3035c0bc80f8838708b484d41b793b2276c204892c83534624043823a82bb123489a8dc082ab0d0c8ba896281070034041414d808e3412057c0af044e08b47c240af9d8208a477a40ab86320ce2038c9ef05f626ea036c653076a49ea006c06d001a070c22381b70d0a06a43498441087613e42348155029a42f415b85f306260c44232406d86260c5c057806d00e231d40558e110456087c65491eb1aa901c663a80ab00e23842055c257001a47ec1ea8d5507d632a2038ce0b1a8a1c5436580ab0a9239b2036c0af04ae01b4636803300e2381c23981d102ba07da0e8c313062e08ac10f8c9f23d635320aec71720b2095c0ae87ed1bf105760068443086a3344109815480e300348fd83d500e235343938c9e80e300341ea80c9193d01b6057825700e2057461f806d18860a14210871b0dda07b40e88c7283db00e400691fb189e0f4410e91f702f631a2036c039248e314466f827b0e321ec403691d283a300e418983170afe16d4115825503da475462e41bb896a31320aec0af006602ac026854904ae0c5418881550c620e6430f83270aba09c43de82c30dc241ca038c0ab0a9202bc12b831500e206ec0e881550c62057430f8271064d0746038800d07aa02ac6218c7308421c5436585b508d906ee1c98154815f340c62380af072e01c46578d030156342c2718154815f31f46858d030156311c0578d07005e0742057cc7d188e00bc68181c3001a02ac34b81bb211621ac05783c7072e0e74392898f07fa265212bc5310da5084e1d78dd083a316d41ce4185830a46748cf89c483870cf400640ef8386489c29440af8d0a06a42c5406d8c3e055201dc48304ae0df2006c03b23f6003419280af0156109c03680c90782340a006c03b23f631b40579225188e313c10d92710e361d5c0068071042630fa006cc47007647ec6278c6d243e02bc65c8c43001a02ac2a492350b620dc2036c22703a100ee01d806d045a089c683406d8e6e32e40388229194500ee19280af007601b407783371a0d084e297863a81df01b40578313062e03bc2b1856b04260cd467140ef815e00ec036852f01dd01b60578313062e381c29a8d03008208a40fb8717064a022403687db1a990c961928071197113f606b80f88447088c114821b1e29088e78082231ded103e2078fac89f70cf44d043ef813a0fba099c8590265136e26d8eaf02fe3cf2271c04d09f6187c27144fb87321bea271d0cd04490cee186860506750a561c8829489b705f40bc8eee8967171482b445b832a10b670b8058873b0e5c1ce406fa5e20e5c037420da05e1cd4106441187161f5a106c5c50419069640f81a4881f08a41118f4c8817134c26e43e59c3208b472743e3816e18343c743af8e321ec438d803d050a170c8618d52875b491c2eb4167802e059a00ac0150edd0b3e34682ce8617184c18541b1834606c21b2c85b09da154a10cc24d0431034e03880d283a7074c2768ae3012e226a1b0c7eb10fd0d3e138885c82c715bc0b1434780862112196c0170fdd0c6e2968882859f176416740ff80e203fa164c5d50f2909865ab8b5104c20ffc40b428b8b260716125887c838707040e181c51261) (ReplayFast.packedGroup 6 0x52c24f812d05822c7a096c0970faa177c9398154804b0aec088810d028a2b22006c02513b60034096843d0886111c85a867f21062c641238160825b04b4006802513b646bc04b833d02a904b601289db02c20d0c58c400d804a276c0068b1921fe46bc09683f6830f03d4443412d801a425c58c400d82c2134c0b0800d030e04b42ca866c825b00944ed812d001a11ac0b084ed012e005c0d4858f0cd9061e01289db025a11ac0c3834d02c2005c2fc818b046208cc31f90a104cf052c577423382c217e401289db09da025c00b81a9861205520c5d0d3258500360b080170cfe1a3c309800d2279061e01289db02c2005c1a0805909462c548fa823321ea184c4214161804a276c5908187093e129c250805902c22c520c3c02513b6052c15d8aee804b061c012818b26460eea0c5c18b004b02b4012418b95fa258c0c384051631061e87f8025804a0fdc1578059004a2c841808ac8804b061c01282b71591009601284cd1631009658f818b030e2b2402c802503522b5c13387ab0e9642141508aee84cf11fc08e8b4d162906a623f81c1097a2c542cc811c83171a1c33f818724ae2b220c3c1450492133458c8963080a060a0a2c14515dd060e8938afc82971064276912715fa11f417189da829312ec3a640ff812e052c0a480fe82a3005c36641298be61142084c79b05921204094409b932e261419589328103187c1408150803342fc1ad80b68023449c02181870306062c2e781a9237a44fc08b8017021a004404d81088023005c00380811126027400c80108103095c04082f1087106a600b81a901360d1a0d4c2bd054e061c0c5913f022e173c00b810d00860e841b5889307de02742d291890d1e1a2403f847b1cfa0f3c0d48267205605643a982e886d7092412585cf13410cee2a4856082c3058419d435193362fd4167c40917f10a560438ee2816708b41a84035806a0a5202bc6ad059d0106015805680530104059401580520052192c3250a4d00362c7800c80ef0ebc03b4107820e41320b1c57502c5067624983d506d610d44e481d90ef61b420c0c641093e17ec1d984ed030217ec04141818c82005c4d0915f017620a46a786ee82831e943d186fd0e0e05040ce818087cb45ec12680570db901f603e92a681db03b411383e487db135c086851087cf2ecc2028bc88357259c4ef8b01164206ac591439b8292052c03b4019a3ae16942d48018871f2fd420c8bb6870b1aa43528aee84a7076c129419b8336086c1138ece8707105c12285550b9908460d38f6a8163005c86a807d0306061c247802d042208dc058437b862e202c7c0431784520e0a171c09702a908961cc8224846b0b8c39882348327462412781e3231206a4330865f0b2a163c00b8061057a17bc377881107420c5c1e790bd032508c632f823086ef177444f436784960ce21aec1d3038e29f2177c8a1134100be017852b072e0bba01fc041110900f601f803d21750d0e0ef91c08683075408691c0867704b4899433788122762167c6a90d4630da005c00b1b810a6618f86c2850b38f40be8e94840b09fc140820484f300f4114827f240d07c66e0913508ed06fe11581f081f70cd433080fb037d04a609487ca84df4c54287841c84db4a3c4ab426ba04e1cd4248917084c31ccc14c42318cc2025210ec1d922c1082e2f9844c83e3032429b84550fee1c6c00291e283af006c94241b3839e07244e8417189ae4c242fd92c9022e4b7a0b3c427045a3d2a074c0a3013603a20a9c153071e0e3474c41539fde0e6473b40ed9c5208a470c40e98aa20d9c00a802c819b270c24085cc81973aa48ef8ea4812325944a9809112c102d609e8278816700cc974408586724634232408186ee0982009c0130036008c040816720f9012e12482890be6025c161829b016602d4142807b01960334042804a80df0f9c397404ba13a025c144829b0ba20cdc06f80e924d60b3c14e80c503e2194404f84d302ce157c02581bf01da01640a9837300de142413f838482a7152c0a981712376393c1ae8e4c82e339cc0be8e3082a748843fb8f6302fa3bea076c54b081e1dec910875c8167025c14485f305860a74042824d0ba207c407686630cc214fc32f80b30366428c04a86ef0742320c3b9868b142d03b68a38085851217440a986b10c5a021413580ed00460dea0a9c289012e0934161843b0882111c14d8085209e054c3408661067a42f407983c9016a0b6c3a9812382e2285a079c275020102d606680cb016a0a12042c29b053a0a2404b833d088e17cc21d84410482413c85190bd010a025432186f118e20a140d04085849a115c1ea80b30341015e2fc80570ba207c435a835e80af135c042805722920652042c5d103b21374144913f04d9015e127805707920fc426884fa80af0f64127809b08ae13442e881f100ae45041a0823721a202141d189a0810b457c8c4842f25220d1c225405789624314288823c8057198c330865f0a7e015c04a81b9010a065401585d10962048c89c90af049d00ae3318085032a10fc0798663005503ce32f866100ae025429f81b9043a198c042819501e617cc80c84d108d20cec0c9c68b02a903ce331808510320652042c3d50746197c3308057012a06e429f80a1002e13444d085ef0ddd018604b823080af02143318057202e164c2e5868f002e)))) (q (q (q (ReplayFast.packedGroup 6 0xe145784115867a0912085c4430cd903ee2b580fa820b04f427e41038a920e642b0410189e6084427a40fb84360832078c5310a0a0c9a073c01124d5038611c8174818f102455b40bd8ea647ac13a40959c8a08a473b408f800a023a01ec03d1df5023601c927e804b1374003c0bd01c2045c00380e1011a0e8c1fd80070b7616f40708315004a02f40468243032a461404a80c70d2a06b43a140c7804a001c2dd80bd0b7a038418a80950d0e18a41218195230a19cc288908101ce02341d1824d002e468c1e784970836031c147853f073a44cc0ce8486812b001c12180bd032a461407081b90ce616f484080e705460adc138808d074607341e7844b08c6025485e873924220962073c08d031103860468189011a0e8c1458006817b001c2c980bc81a7092c3cd40c781e248241518104817b001c04683a30496219204ac0070b22163400b88590b7616f40ab87fc811b0cf400383c70b26073404683d50a82092c3cd8339056e0fec0848095049a45440808621080a13a204ac339049a005c21e8047088e042c143816b06ee060412b82f9058d02362a080070b7616f41258017067a0f540e690810b260f1c92f8443087a111c08b858d2032125c43e808d0cba093400b8895058603843458186811b001c1e383d5002e106c0d781a7018202f436040498182087c22240258b26001e8938095004a040c073824f000e460c4d04007820600941278007002e031c14682890092072c29f8663086e26a4932808c818f040c00380e703a2198c07d83da8137187c112409581ce040c4d08025078e2282003c0250206039c00383c705dd001e0738103000e2682015c01101fe034a003c0070556039c08180251152093c11c802b053a461c1668095053209942ba83f1002e178487b859525221304293402b85520aac1518583217a18e441f4007804a040c12783f1115204548c3802b041e4624073883f056a0adc147883f0312146403a82e101ea0d941a48017022e19dc0f28135000e049485e814f013606ec17a8b7b175a031c2bd41158206009412783f10056039c41f82870bd900ae138802b032e1782015c103004a039c1e5815500561f3c31c84ef05e22ec2015c5250a1209ec43c4025822a0f542a082bb055e0a9c15e80e7047e0c740158163016e068401285ef06e2064a0d0c9a903d1058e01581150a820abc153810302c6009428789a90bea07a40f5402b822a0abc153810301ce0e1c0158163004a143c2fa4163863a08fc08a83d5055e0a9c15e81d10fd2111c0d081ef06e100ae0738103057a0abc15d8387016e058c0e8802b0401058e0738103055e0e1c18f8541054e009428789a90b2e4c4c1e8816304d207743e7411585760abc15382bd0206039c18e818903c6009428783870bea42f41a782190022045426a89a1026a0cb210cc0b704030bf40c241e3857a0aec157810301ce07443f4802b0b1e078c07dc0fb0401078e00b83db01a6268400488428207078c05082190106040c1449127066a0b5412480e7083d040e0418249012e074400b8103046608c430e82c28207020c0f181d10492012c04b80170d1e027c04c886702060b0a0f1c0830a7e4b64124809703c6163c02580170d2210820f1c0830a7e4b644d58249043207442cb82890c96041c11d40e7898e44c484b84c709e613d434081a7044236a2012c267049216540f186b709a6009433485170c82039c260820084cf0f440f185930a821adc15d82af054e0af412480250a2e20fc2fa90bd09822682070c49b01c21a4212ac31d03c9091e5d5833105f6022a119c3350621081e1738643067107a63bd83d5032504a615e84d10be61ac409489a109b2081c8c3412989ae164c09441cd82a2164c15a836683270a7c1cb819a81f7005c0c983e901f5072e2fd826e8383047c17a41b5802243520d4c4a10571052619e8148831738947258e951066396a0b6c4d5227104de34e81c1092a11fc2cc40738396218c906406d826e266c124813713362fd41268bf9176e11fc1c78489093e2f9c0398245084a01b209bcbf502da10245fc813700e62a420b6cbf504960b3a09bcbf508fe1a9c09b8bef10761eac3a5908502d904de5fa824d13360ffc5ee901f035e06d409b816d84962eda09bcbf508fe1064027849f22662f9a036c24d00da022a039c073027223cc30d82c301c62fd45db88f313360d4402783ff17ce2f7409b904f0b4607a418591e5085213248c5861480e705b45fa847f176e42143a387e10e7a1bf4138818b05462e1412a829708ce01cc8e4418b989a047c1518b84830f0dcc21c4183a2b200320c0c0590c421e6c202826c82c3058420284071461058649b84031269051613a8c070ea504b629b92fe804b005c434400d828a00944ed812d163207340068b0d02c2449c57e839706fe0a4a0b0c12d16320514353800d161a00944ed81cd07ea1fd41c08182828b2c7c15e812d028a005c071912702a905160968b1915de005c02c82f31592099c25384a316422c542158180825b13340a28b1f236204b20a2c145212e2bba0a2c4cd16421a740068b0d004a276c23c814515fa048402d85df0376052e19e8186828b0034586802513b6051409681e315de383c3b48b1e828b00944ed800d161a46c458f8e0f096e2bba096d09707ed00960cf82bb004a2c640068b0d15de) (ReplayFast.packedGroup 6 0x6d20c3c00b030d00660058254802f005c00c4219802e0c920c1c00b030501f6005807c8357002c0d5421780160d720dbc00b036d03a600b80e88083002c020415580160552077c00b01dd084600584fa841b002c953420b801636a2103c00b08e107be00585b283db002c44441eb801620fa0f4c00b04c5079600587b4813b005c04e41e3802e21620f0c00b0e15077600584ce83b3005c42141d1801627220e6c00b0f2d072e00584ea838f005c28f41c58016071a0e0c0170ddd06b600589a08353002c5ba418f802e18f20c0c00b2075029600580a482c3002c1274159801625a20a2c00b100505060058980826f002c4b84135801625da099c00b12f504c60058950825f002c49641298016255a091c00b1305043e005892e820f005c29340f7801624fa078c00b129d03ae005896e81c7002c49d40b9801626ca056c00b130902ae005899a814f002c4ac40a18016263a04fc00b13290266005898a812f002c4b6408b80162502044c00b1295020e005892a80db002c4a4404b80162512024c00b136d00b600589308043002c4c4401d8016253200ac979001702b4124800b0106001c01683d3002a0adc3178339040e19aa00ac02d00160f4c1e48097002a0b0c19e80830a86005c1df8007049a4c242f8881d048d0056041802d0a86002c1e983c9002e026404f83bf000e025c151812f067a10ec1b08015209e115c025806d05b61be2005c02d0042002c124801d067a0052016c3a3005900761df801d08061f12016c189002900864d580830492012c865800b05cd005612680150091007612680ab10ed00561df8015003a0ff4126802101164b8c542824d04922eac17b8122804309341248bab0c6a038c17d8a84803b093400a8123003a0924971880c803b0054126824917560be40454015802a002c00a9093049213da00ac017014203c43558249003a29e45748015094600845d74015805a092404b8a0114f22b8c04484f10f4a1e840a087830f2603dc00a83ab256e03ac5e983a5175e44041c7401584922ba404c809f012e28041a480a7002a2eb2053c461222e2ed41528b7a802b092400a84de805b092404c809f012e1a640878282803b03c484287490f4e1aac003801d00b200b420c883b05f6127c57c8b0108ae194a016c099013e025c05b878f07c604c4083401d81e20074010841905ee04a2010c6530b4a001c24f84ef21da051200ec0f1000e093417b81290832127c30c801d07562e3488786ee803b03c40948099013e0d2420c849f012e26fc84287470f061bf400a8a8702420084244845d01ea2a3c209820a802b02e41248007012e10bc1b1802d003a005433f86870c2e029a094c099013e025c0c2846f021f183400a81078ce20d8c1de40f1849244944068afa81d702e497040d385121faa062c38d237502fe03080488167187c078408f80660324047844880ef134c8a9406d85561dcc73e406180c201dc18c800710fa13dc03683e505e20cfa036cabf0632001c43e84f705ba0f9456e406180ee01b417c807700da1a8c030824d12b22bfc29187490f4e0ad44e980b300b212540b58afa816701dc12689590d46018400385230e921e9c987912b12b22bec05b84870352130c57c406d80da02cc003835f002e03aa059c06d2256034a036c07700da02cc2808b0081671acc003930f252501b62628061056a2fec0368a1880ef092c57480770496137c05992c700ee092c05f824d22562ba41218007261e06042d180b30e1a045c26a866f093a455205fc24d049644ac12b40b3838a01de125824d0d6613340b08bb080c3001c087404980c22a3457e804905fa2d62024c061151a0124059807717e2001c15982b105424c245fb8a15170604dc5fc4061809207640598077002e2bf407180c517f204a4012800702b218fc0308a1521f2001c0a240618c7e043435f806107da497c10b80bf014607b2062cafd0092076405982ff16b2045c8b082ed172d01260838997176602cc03b8bf1035a01240628afd049e0ffc5ec80c305be2e5c8bd804f008219f2027d17b008219b2024cbb3031e02cc024810d0329012600b80b300ee041c0d6812913422ecc4cb8bf117ee28540278be3009210bc003918b04be0f7c09a8345076e0ee40168431026506b65fc8bb305f22bf20c7ca8d05ee0032083c0ad018b139457e40b389aa2a342698bf906062bf203bc077212e2ecc87f887a80ef13345fc40638452089c76f400b800e002c031824110d9018e1248007001603b496c89ab020e0dec1cb8083051219e2005d2d91356041c02c824d001a0a8c0038097018a09c4124824101060adc0d6828d0512070403b80630b6a063c71c853701663ab4785817f02e6002c02f87b900d206e2059c0b31dcd018e74f880f03e61c6c3708a7303963c340318e3c839705e48748e2900c701341cb806280ef26ac96c8076838326ac96c81c100ef078484e807705a608ea0e0c0970377449c05b41b9861a07020d6c45900b10676114819d1a710686115827c81631d6c41e4043808602c20b2c01702ca44144e4419da47a1f220c9c48123c1060624f82570782201a0bac30f04690586003904505ad055e0ab8475087101d60b08074803b0074098836e82c726044bd84a112f1055e1688854821f1e4493c8017021d04b629d812c81ef03dc5a341258d5a)) (q (ReplayFast.packedGroup 6 0x51c003811d00e2055a080c007200d037602d861b040e03740038147028a05240b1810109aa401a080c14102ae0c0c09840dd80b605042c0813080b7016c039d127028d01c626c81a32251016e02d80dd099a06dc87f819f098e04041a4807100e6297c17d8b6880b7131c06e840116ba4c643ee9033026e279423c805b02420cac2ef814a81bb133420080dd16ca425c09b90ff05f6297206ec0dd035e06de84b8136835f101c266818b21fe0bec52d41ada036475c1d641aba4c201342fb41a789b2013c86241a38346001c30041a387920e8a0d0d07504521f7a0cdc65b0cb23a720c8c045041a07540e3418f845e047a0c5c18b0132137c58040998132425c5fa418b813243fc5fa4187a5f21b646434099813202fa063c00d018e03c205cc407080602e20c1ce4d0b6a393a000c001030505ee00081cc80db00040364075800201d20bbc00104310036000800c807f000401f416b800206aa0b2c0010705015e000805682c300040db405d800201720aac00102a9057e000821082b700041054157800207b20a3c00103d502260008088828b00042194129800206b208fc00102c1045600089fa820f00044f040ff8002271a06fc00116710126000804881b3000459640d180022dda066c00114a903060008c3081630004503409d80022aaa046c001146d021e0008b3a810b02a40e481fe80fb1c948c981c080ef063c2be810680c3000419e807480bf09cc00f404388820a3a01dc75d07321d4a013c0ed073209d200dc0631d6d00061258001067a0e8c000c007048600042d880bf07120e5c013801b1c3e142427383a9095639bc2b58087177d006e013801b038a00042d880bf072e0e4c03b8007048600ec021805f1c46392474783a91d05017e00385b1078a021c1da80d90315010e01380010b6202fc1cb8393000e084a01dc027003601dc06f8007048600ec043841b07be110c40f403ba58e0212013c01b0b4601dc06f870d004e0f241e98045041a106c04e81af034e03040c8815b00860212013c0010b6202fc1c48393072e39c200dc01b0d7a01dc0ab401b800216c405f8397072601dc00381cf0b42009c0c390810076017c1b6801b10423a3c7248e590ad61924810405f80020dfc1cb8007048616c43aa827d1c4202342558e7b0ad6021c72a403b8b6202fc0e78027030e420406f81d10626320c1e99150804f00042d880bf072e001c01388230eb9009e2cf80010b6202fc1bf8397000e009c3aa81a11c41009e2d0800706da075c1944001800e16c40a3800100760f240138f6f1ff63ff4743805f00223cc4114865b04fe212a02fcf6f00fa02c47d74027828e00ec12580df079200040228165048601dc0138f7b1c9a017c008802b01fe05ac08a82b7019a3dd202fcf7b000e3e041e4804500ee196c02f81a3035e072c0af912f0836441c3ad821e80bf3bfc7bd817d000e3e0432d80df079201140b2807700be069c20d80d10eb601f4895806081a3087c129805880bf01dc8978191022a016403e875e804f00042d8805f0ad203447498229004d034602f85690076092c03b85b1045209e401390211c7600443244061867a055a02fc147067a07ba01dc001000e444c0308129033600e40008147000e16c401d8ffb1ffa10546e084ab1ffe1c6c2b1856b088e1bb47d782431e6208540bd888c807704a40308001000e16c41218087046a03240788145007614dc6e084ab089e0fac0cc87130a06159403580691f6e3e1c0bb902702ea017c08f9170807700e47dd8f9f0e4e480c02684ff025a09c401d837d09063f5406882c520f9066e003819b0456211c7fe412982523b8c1218217010e066a094c001000e444a030cebd1c9a00040038f8104860f7c0438f491ea60134094842280030004726806102530e547ba4061800e051c1e983c522160182000c1dd0a6e051c12583c507a616c418b823108aa023438d87171d0e1bb482c80c90002161c17d812883bb001c74c85b103ba001c0a383c507a6442a0a3c007028e08cc74c838b047108ce11d81470466001c2a582410f921c745d487c70eae104472642418b62494c8308585065e158c12083cd109a3eba120c84d1f6d08ee114850904730e8c0304147800e3fbc7b2822904663d940038fef0a9608e43e4871d00aa051c138802b1e5508e60038fef0a9616c492990611f56211c7f04233800e08cc1ee4235800e16c474c88331cb908ce1d18243010e066c11882330b6202fc5d285088467001c2d88fef1f5620cc7b242318486085a112c4431e7d085e00385b11de2389c75e80270ad615a414a8ece83df001c74c85b103bb02fc1ca9008830700340c18af50802029a046c537011904de0ee8b4b026e10245a490ff03ba2d2c09b8409169229642668b4f06062af20eec16b03ba449c5a341e98be60f5a0e6c1cd08660bcc0f741258b6204920edc00704b903fe08680fe83a7001c85041cf800e16fa027c007009d07160038d7081bf001c987405d80ba04a2044c1e90806022201ec1c503a600f410b40ab83b6037a010c4070806008204cc40901550226202808880db1384056403f87ce026201ec1cf00d900a601f8029007908861398f1881230b944fc400b80160242027c00b009d010e005804282c7002c0b14075801601d20abc00b02ad05960058164843f002c2f141b58016) (ReplayFast.packedGroup 6 0xf4c0e58079012208fc14382890546056c34482d910590166143925f000e0abc08f822f051209c41438e9f024e1c4c813805906f603b4930845e80b3014c15782a3056a0adc1288059067a029c0aa805d099a0bec0b54063899a0552029c097045e08fc00380630156014c0138373013e174480d873f20a201f4161862f0c5a0384037407d827241740f0809d06f501be207806f00fa06f43ae409f802a001c04f802b0409027e00d837b01da20c422f40538156018c00a8097047e014c06085d1203621840ef815506e646ec13f809e8183014c0558063002a001c04b823f040a45ac80e810d0a3a17648bb839b059608f42bc833880a702ac0318015012e08fc1618053203606b435d815506e646ec14080c080a7018c04b823f01560b0c0f48197002a08142e8862f0c5a414423480e10746005443e805306f102e611b83b08157025c11f806305560aa405c829b002a001c2a58097045e030c1b991bb050209fc04f802b018233c425881f70e26409c06380cd099a02ac32440cd903642fa063cf8f057e3fa2061c155099a062443e40ab8996405c0554063812e018c05cc3a3004d018e04b823f05120ad415182b700c609441d180a7801a04940538ad315d22bfc4e981b31a4a4722031c00706e6009c0aa84cd02d621e432b8062812f001c2a58091002a016c12881e7031202e41408097032e406c0158cf1015e07dc8dd87131dc23f947f88e791f26409c1a5925906b237540269267010903067f68ff11cf2040c7c940b98312024400a800700b6094404b811f063a0af415d827f040a06c48fc800b031a0e8c05c91bb15fe2b4c02c80a713a63a9c0b980848173089c1148eae813f3c1c795833b1c61025e153811e81230abc08f40899dba387c19d8ec2807f43fc01f408784fe0882041c5b5001901f63a9875d027a088a039c3a307420e7c1ab815e80e317ec060406d857601b484b816100e601f403889c480fb001c15784d9002a13740484071800e0bac20589f880db425c15d802d00c20af419b8061005a016c2048061005a28d451982a713e6181404f89f900160c0c0b689c480b7020c08f82bd00b601b403e405b812e2cc402d8ab7000e022452982fd0606005415e8071010d022604b8b3100b6002c0b6407d80fa2cd2043c087166d016e02d80890172425c59b40898172133455b8089055e0b9400a40b9857a01f202dc05b0ca2425c15787ba8113047c05c8089010e425c595408981722cbc2668089165502e60ac80d90ed2102459540b1800e111c08540978632047a03ec07d0812037c044c06d023d021e03e805b010d01b603e805b00da021e204808680db01b4044801480db01f42768097016201b417e80c6816311fc276800709ae13740e986f10ea6031a04bc2bb00fa1024083407d81e2025c02d80eb0162047c03e8007017203dc060c2fd002902e626b8025017a03c2058c05b01d60226003930c80b7047c157805b01e20bfc00a407d88fe0aec016405b823e102402d82ff001901b620480cc8093078c2354001807a000201fc155007b009c08f402186e600fc15d80070162177c2a18441056a44240a8903300420f24094807d03c90086010839308a60222010c03d00da0dcc0248021072a189a058c03f056a0054056c6c9040a0e4c3bf406d9c2e022201fc19f088e043415d81110886001c336837303c900860368021007d0286117809c806300c40d5409f8b360c3c34f863704c2458a01dc1bf1f2100de19e8027806e001c01d802706f500ee01b8007013e018c1e48045013e00dc00383f10a9e086c050803b1f7502860c090ff0251027e01b82290a1201141e4804f030243fc1f88128809f001c01d875a8097001c7908ef904563a9201bc23f006e012c17c818b05be027c26680bf08122e5426c804e813f0be40c584cd017202fa025c0b10f3643fc0364037815a00dc04f84cd05f2062a01bc0ad017e0ff405085ad01860bdc17c82df0096062c09181a7041e00da05cc409101902c6266806c813b001c0768e9f0356117c0b3408d800e3fac4178f6080c7054c305401b800e018c00d822d1ecd00761578015047e0c74003801d013a47ac04682230eb609fc7c0409d834a076a046c00723d600ea024c0b901821014024408b823e08bc2a486ea80e701cc0304083a12e047a03ac2af0055002e0058011003b135410e400ba12e0abc15382bb002a0af4041800b05fa01d417f801c80eb0bf417f8aa908120272005c08300b201d40054083800e102a03ac00d060205ba039c40900590186041800d00e603fc03a800709aa01840d183d880e7001c0398303011901ce17b80730161020e04190ff01fd020e266808d05f6425c058407385fa0bac00a811500e317ec245405b855e0052016c071005a016c04182f7025d01c6097805b0106001c03880e309a61374175810e80e3016c181808280b701c4071805b002a0bfc097407180b6005426b804f021e0b94097405b855e00b4097817105f2038a00ac073036e005403984cd01a20be40064015a24e00544bf8769028d005602d8015099a050484b813721fe0bec0454015828e051419e8cdb00b6001c0a381450292005419e813301ba0f8403884a30346055a038c007028e0374269805b026a180c30d8207028a052400a8133020216d403887a50fc207ec2ef930a80e3))) (q (q (ReplayFast.packedGroup 6 0x196c81b8f3100563f1200fc537000209c40028fcb1e6a00ac80240138046000413890cf0e321ec4389902f00060abc003800500260a340da83c9006e00bc1cc80b3003e3ef436a9000805f00bc7e64013800e000413890cf0e361b8401186f70e26409c15780350732004c09e80fd04063e6a01ac007000209c401180050a623f3479b802b200d00be7da86d51ff1008e00082af006e008a015c17d1921008e13890cf0e2a1b2c00740038002001c1388005000603b40158e671d3214dc02a87190f62008c14684b31d3500ae003800301da000415a82b7055e09c400284a90e321ec43a0802b1c5239a401780f5051a110c74e85c51d2a19b40bf819b060e0c1418d8057058a050c148402f800a000c003802b1cd238a429884a51c7900ae003800301da000413884a90e2e41640158023051a110c07680390b6a00d2011c001000a0a3c22080070006008a015c007000603b400080051c463874017802b051a00ec715402f800a387400380ed000209c425487190f62389406a8e2b051a00ba01ac1a1065e3a5a017c007004703b422d40038002001c13880050066008c1bd81f30e361bdc37680031faa3bc4804802f006a0892017cef1201e05fc6fe40098882110c14740038006110c01780038002008c0198271000e0dec0f9871b0dee1c643d880430a6e1c5c82c86ed0e26409c001828d011e3e54004900a8007008c019800104e2001c1bd81f30e361bdc38c87b1008614dc019800104e2001c1bd81f30e361bb40478002808709c40028ee71dda3b5406a8ef3051a11cc75640098a6e00cc00082710386068432b85030a0e15942b391710bca1a940b4400380020ad4157819501de00cc138800706f607cc38d86ed0e26032400490691bfa000c016806b00d205fc7638179037209aa01dc6570b8a020201ac13d01f1008e0118443004600be000802b800a010a011c023000209c486787150d961c6c37686e10a62001c017828d006a089c047802b1f2d00d67748ef501363b22017c00104e2433c38d86f70a6200cc00284db005e089c0648198805f3ba476b81051d5d00ae02683970909008e0008271219e1c543658229001d008638990270015004e0058f0c801f000413885b51cda140c810400b831e4982004c00502ba032478f87f31fa1000600a8005000e0024000823f00160084139802b088e39847328e67005e0312005c007002a0014009800b064600ac139837b1f820dd47e5400b800e152c019805b002a00140f3803b001600ac011801b08be09d412e8321009a08240178035055a48848f0859b027e04ec054875902ea053c06d840d00ce003a017c005044e08a476b40238a96005401191bb000a09cc7c54023806607dc38d86ed0e26409c02d800510820d641a58dd524b209cc769808500d605cc049400b800e005400280871082008c00591eb0095008e00a800504fe00ba009c015000a111c36282bb057a001c00a80230026110400587dd23d60114025c27f0445011600281bb1981004e009805b002a00140258cc1008a01b2029c8370401012e2a4804d0a6210ec0198015000a079c0fb925507f21fe438990270ef24964660813d08f209cc065808524ce3c6a009c015000a0e646604001802a0004009804b00560082025c015000a012c01583228097001c2a58015007600ac0198015000a021c0118053198100ee0028391073209cc7df40138002062401d8013237639d40038189237602240f88e768077000401d8013000e06240258375011206fc7f7403b8002004c01d4053823e08bc067808b032606aa01dc001000e33c42a581f70e361d5c1a980070002062419d803b0111012e003854b00961c3c8dd8fe8809733c4003804b011a0d4c3ac80cf0e3a3e5c6e08ec4809746ec19d8f8e808f063c0634037806e047a000c0470792047c1f8833d0001011e0048447002a001466086c500420e64011833b023e08bc04e8045827a00be139804a8047001413f859c8043001413f82731c5d0026004801480270e8c01e4009800a0a0402f4005800a002403a805300b2005400c82048013014c0028013088201642a185d107aa011422380210556034c266804108ae0f240c08077001205ea010c0530026016422380050882011495c802303220b0c08f80a5067a00dc84681548027014c002805900de039400880e70a260cf4160802110110016009805900a6001400cc0070a860af415380d323f2110426e4013800a016400a8053054e0aec102804701ca45ac08d84432271001602c802f00a6001c2238015000a0dec13f8e3b1e163cd47568f3f009a14dc2244005805e016400280530882111c0ca8338800b01e4029802f088e01642208195000e10ec26685f3227a001414d82a9112a006408c8013023e005c05c825c800b00bc2f9807900a601642208447058604e401080050142047a002c195085a3a7c938871b0dda14c400a810307f2001413f8ea112723c2203cc02f00a61104003844701e500be02c8053000e04b403c80af005e3a6c8058ef31f420134224402f80de110c058833d000e02bc017807d0732040c0c58fa30cb63e7203ece9d1d2e196c1c9818a805f001c775802f201901e6140801480df081400a402f9f3200bc748405da14a3ff202cc05300b20abc08f803721fe0cf40aa405980a6016402280a50302) (ReplayFast.packedGroup 5 0x415e82710a1a1f0c15d800d0a1211042a18019001617fc0bb83230176059200ac00f0026005400088370a1100560018013001e0aec00680ac8027449c00780150026133411f82bb02aa135c0f484cd21420094336863f0de202f412e90bd002217e40ec867301d20122009c003224e003c04c82ff0026055200ac01b09a6003c00d81e9002a004c89380250cda08fc0aa80bd00e2061200dc00f057a0004007912701320054009800300363ddc18081848037026405f858102a9005615d800e8027425c007c00f224e00fa007d127007a018c3248002801b00041388509088e053413b8639073214ca005c0011ee6392c1cc8f7a801300042a740058002195c3ff4003802a0abc0008015000a0a1c146812b023e08bc0018f751eee39247ab8f791e8e195c02681868007005415a82b7023e001489380270006133408b8108800b0054000811f224e009c0068369224e0014000811f045e0ad400583730012003c7a38f751c9200c477e400f856e0ad4039800b80c200b4013840713a5002626690ff0591001600087b3072602fc2da83550305000e15b80b6800300041388cf5000e000c0028e770066000415782710a963fbc7c8802103f1001600580010012003c1148003051a39e40028e610b8a195c73a80811ce1003e005801300060004138803325a21c543658009051a14dc157801b079a0e8c01e800f036a3fc47d3819c8037002400980110006001c1ec807f0351004e0008003003609c401992d10e2a1b2c38d86ed0a6e003c00d8edd011e3fa2004c00104e233d400480031cea16d40038003012a0032004c00900171db400040098012000413880030a6e0014005813d00260ccc7e040138452020a005c00104e2000c01492d10e26409c15780468013000c0008f2b04e200a49688713204e0abc0058f06800700040038271000a000c0048013003e0a340da812d0eba0f240fa87130e2e40bc82c802f0056008a017c0051cd23a2436a8e5e80570f246d580051d16398c07d8e56803f0f240158e991d2614dc00f402b800209c40028531005639a4142864e805714c400082710452015438b9059003e36ac742401f800209c411480550e2e4164002865b206e38d40158e6280270014000800300120abc00382710066004c00f828d036a04b409383c9006e1c4c38b902f20b2008c7dd846d00b9008e00280231fa2404407d8fb68047196c02890371f5d007e00280010006002400982af000e09c41e4801f1faa3e7c804900f1e7e035c026813d02fa0e9c03283730079007e019800104e2001496882290e2e416400f80231fa202d479d4023845214dc0008271000a)) (q (ReplayFast.packedGroup 2 0x3c15e800b0026003c18e912700060aec11f82a7096e001400082710a12150c2238019088217fc00e8cc10ce6096a002c009015a004426a80050226013c0b5400b8026003c8938003001613340f482bb001a02b4000800d04e2142400c8cc100a602da005c013001e0c7c8938003047e0aec0068015015a) (ReplayFast.packedGroup 1 0xe000c007831d0026002c00282bb00024c4402081e9099a142422383c309b2028c00e81fd198201ec89e8016800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27231 : (runProg 6 (evenMask 217) (s27231,get4 s27231 0) p27231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h40 h68 h84 h86 h88 h92 h102 h104 h106 h108
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27231 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3986 u86 86),Z7817,(R u1 Z4 1)⟩,⟨Z937,Z5002,Z937,Z937⟩,⟨(R u40 Z2040 40),Z5825,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3018,Z6696,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),(R Z4294 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1306 30),Z5146,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2262,(R Z6038 u83 83),Z2262,Z2262⟩,⟨(R u127 Z3250 127),(R Z6854 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4642,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u30 Z1519 30),(R Z5381 u86 86),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2511 49),(R Z6220 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3439,(R Z7051 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z693,Z4825,Z693,Z693⟩,⟨(R u40 Z1825 40),Z5613,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2768,Z6548,Z2768,Z2768⟩,⟨Z3716,(R (R Z7290 u82 82) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1084 30),Z5035,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2108 u42 42),Z5859,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3092,(R Z6722 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u102 Z288 102),Z4400,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u92 Z1421 92),Z5184,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2351,(R Z6092 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R Z6885 u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4714,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5416 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6270 u83 83),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,Z7105,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z741 15),Z4879,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5698,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),Z6572,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3758,(R (R Z7396 u83 83) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4106,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2179 106),(R Z5956 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3153 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4498,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5332 u86 86),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u102 Z2382 102),Z6136,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3300 127),(R Z6916 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z588 u28 28),Z4754,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u102 Z1751 102),Z5521,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2573 113),Z6312,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3602,(R Z7171 u116 116),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z759 15),Z4915,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,Z5738,Z1917,Z1917⟩,⟨Z2912,Z6624,Z2912,Z2912⟩,⟨Z3810,(R Z7594 u116 116),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z163,Z4168,Z163,Z163⟩,⟨Z1260,Z5110,Z1260,Z1260⟩,⟨Z2214,(R Z6008 u68 68),Z2214,Z2214⟩,⟨Z3214,(R Z6808 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z434 65),Z4568,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1503 30),(R Z5359 u86 86),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6172 u82 82) u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,Z7000,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z648 79),(R Z4795 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,Z5563,Z1808,Z1808⟩,⟨(R Z2673 u20 20),Z6420,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3651,(R (R Z7252 u82 82) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z793 79),Z4963,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1975 102),Z5775,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2978,(R Z6674 u108 108),Z2978,Z2978⟩,⟨Z3860,(R Z7745 u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4002,(R (R Z7846 u108 108) u116 116),(R u1 Z12 1)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨(R u40 Z2050 40),Z5831,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3045 127),(R Z6704 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,(R Z4306 u86 86),Z247,Z247⟩,⟨(R u92 Z1318 92),Z5152,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2301,Z6062,Z2301,Z2301⟩,⟨(R u127 Z3254 127),(R Z6861 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4678,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1553,(R Z5396 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6228 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3462,(R Z7064 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z710,Z4855,Z710,Z710⟩,⟨(R u40 Z1830 40),Z5653,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2778 u38 38),Z6554,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3725,(R Z7305 u83 83),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1094 30),Z5046,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R u106 Z2113 106),Z5865,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3096 u28 28),(R Z6729 u68 68),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z308 15),Z4410,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5189,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6098,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3271 63),Z6895,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4730,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5430,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R (R Z6276 u83 83) u108 108),Z2541,Z2541⟩,⟨Z3521,(R Z7132 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z745 79),Z4891,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,Z5704,Z1886,Z1886⟩,⟨(R u127 Z2849 127),(R Z6592 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3763,(R Z7448 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4114,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5083 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5964 u68 68) u82 82),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4508,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1467,(R Z5337 u86 86),Z1467,Z1467⟩,⟨(R u106 Z2386 106),(R Z6150 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3319,(R Z6930 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u92 Z594 92),Z4764,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1765,Z5538,Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z6331 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z763 15),Z4919,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1957 102),Z5747,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2932 49),(R Z6655 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3817,(R Z7623 u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4254 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1283,Z5114,Z1283,Z1283⟩,⟨(R Z2238 u108 108),(R Z6014 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3226 u94 94),(R Z6816 u68 68),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z446 65),Z4576,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1507 30),(R Z5363 u86 86),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3375,(R Z7029 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z659 79),Z4801,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,Z5576,Z1812,Z1812⟩,⟨(R u49 Z2706 49),Z6436,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,(R (R Z7260 u82 82) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4974,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,Z5779,Z2015,Z2015⟩,⟨(R Z2990 u42 42),(R (R Z6679 u108 108) u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3864,(R (R Z7760 u108 108) u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R Z7850 u116 116),(R u65 Z19 65)⟩,⟨(R Z1070 u86 86),Z5016,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R Z2056 u38 38) 40),Z5835,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u127 Z3057 127),Z6710,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4322,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1341,Z5156,Z1341,Z1341⟩,⟨Z2319,Z6072,Z2319,Z2319⟩,⟨(R u127 Z3258 127),(R (R Z6877 u68 68) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4692,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5407 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6234 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,Z7072,Z3467,Z3467⟩⟩,⟨⟨(R Z720 u94 94),Z4862,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1834,Z5660,Z1834,Z1834⟩,⟨(R u102 Z2791 102),(R Z6559 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3730,(R Z7360 u83 83),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,Z5051,Z1141,Z1141⟩,⟨Z2125,Z5869,Z2125,Z2125⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6738 u68 68),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z318 15),Z4422,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 Z1432 92),(R Z5314 u86 86),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6104 u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3291 127),Z6900,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4740,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R (R Z6284 u83 83) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3540,(R Z7149 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z749 79),Z4898,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),Z5713,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,(R Z6610 u108 108),Z2859,Z2859⟩,⟨Z3773,(R Z7479 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4126 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R Z5087 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2187 106),(R Z5978 u68 68),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3177,(R (R Z6763 u68 68) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z406,Z4540,Z406,Z406⟩,⟨Z1493,(R Z5341 u86 86),Z1493,Z1493⟩,⟨Z2390,(R Z6158 u116 116),Z2390,Z2390⟩,⟨Z3324,Z6944,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),(R Z4785 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1786,Z5543,Z1786,Z1786⟩,⟨(R u113 Z2634 113),Z6343,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3633,(R Z7198 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z767 15),(R Z4941 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1967 102),Z5752,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2947 113),(R Z6662 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3832,(R Z7627 u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4263 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1288,Z5133,Z1288,Z1288⟩,⟨Z2248,(R (R Z6020 u68 68) u116 116),Z2248,Z2248⟩,⟨(R u63 Z3233 63),(R (R Z6843 u68 68) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4584,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1511 30),(R Z5371 u86 86),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2477,(R Z6202 u82 82),Z2477,Z2477⟩,⟨Z3412,(R Z7034 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z678,Z4815,Z678,Z678⟩,⟨Z1817,Z5582,Z1817,Z1817⟩,⟨(R u113 Z2731 113),Z6447,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3691,(R (R Z7278 u82 82) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4981,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),Z5783,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3001 106),(R Z6684 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3879,(R Z7767 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1075,Z5020,Z1075,Z1075⟩,⟨Z2102,Z5855,Z2102,Z2102⟩,⟨Z3068,(R (R Z6714 u68 68) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u102 Z277 102),Z4370,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1366 u28 28),Z5169,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2344,(R Z6084 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3263 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4704,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1606,(R Z5412 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2532 113),(R Z6256 u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z7097,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z727 15),Z4866,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1838,Z5671,Z1838,Z1838⟩,⟨Z2806,Z6564,Z2806,Z2806⟩,⟨Z3742,(R (R Z7391 u83 83) u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4098,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1159 88),Z5056,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2169 106),(R Z5891 u83 83),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3138 63),(R Z6744 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4466,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 Z1436 92),(R Z5327 u86 86),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2378,Z6118,Z2378,Z2378⟩,⟨(R u127 Z3295 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z565,Z4749,Z565,Z565⟩,⟨(R Z1736 u42 42),Z5506,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2549 49),(R Z6291 u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3560,(R Z7166 u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z753 79),(R Z4905 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1901 102),Z5726,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2881 u24 24),Z6616,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3795,Z7484,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z146,Z4142,Z146,Z146⟩,⟨Z1242,Z5104,Z1242,Z1242⟩,⟨Z2192,(R Z5992 u68 68),Z2192,Z2192⟩,⟨(R u30 Z3196 30),(R (R Z6788 u68 68) u108 108),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u1 Z415 1),Z4552,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1497 u94 94),(R Z5351 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u102 Z2394 102),Z6164,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3328,Z6970,Z3328,Z3328⟩⟩,⟨⟨Z643,(R Z4789 u86 86),Z643,Z643⟩,⟨Z1797,Z5548,Z1797,Z1797⟩,⟨(R Z2669 u20 20),Z6348,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3641,(R Z7223 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z787 79),(R Z4948 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5765,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2956 113),Z6668,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3848,Z7632,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4272 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1296,Z5138,Z1296,Z1296⟩,⟨Z2252,(R Z6028 u68 68),Z2252,Z2252⟩,⟨(R u63 Z3244 63),(R Z6847 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z480,Z4628,Z480,Z480⟩,⟨(R u30 Z1515 30),(R Z5377 u86 86),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2504 u104 104),(R (R Z6214 u82 82) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3420,(R Z7040 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u30 Z688 30),Z4821,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1821,Z5586,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6539,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3697,(R (R Z7286 u82 82) u108 108),Z3697,Z3697⟩⟩,⟨⟨(R Z888 u20 20),Z4998,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z2036 40),Z5787,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u106 Z3008 106),(R Z6690 u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3885,(R Z7810 u108 108),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3987 u86 86),(R Z7833 u108 108),(R u1 Z5 1)⟩,⟨(R Z939 u20 20),Z5006,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u40 Z2047 40),Z5827,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 Z3024 63),Z6699,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4298 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1307 30),Z5147,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R Z2263 u42 42),(R Z6040 u83 83),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3251 127),(R (R Z6858 u68 68) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4644,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u30 Z1520 30),(R Z5393 u86 86),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u49 Z2514 49),(R (R Z6222 u82 82) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3441,(R Z7052 u82 82),Z3441,Z3441⟩⟩,⟨⟨Z702,Z4839,Z702,Z702⟩,⟨Z1826,Z5614,Z1826,Z1826⟩,⟨(R Z2774 u38 38),(R Z6550 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3719,(R (R Z7291 u82 82) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4058 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1085 30),Z5042,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2109,Z5862,Z2109,Z2109⟩,⟨(R Z3093 u28 28),(R (R Z6726 u68 68) u108 108),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u102 Z291 102),Z4402,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5185,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2352,Z6094,Z2352,Z2352⟩,⟨(R u63 Z3268 63),Z6886,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4716,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6272 u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,Z7106,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),Z4880,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5700,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3759,(R Z7397 u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4107,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5078 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2180 106),(R Z5958 u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3154 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4500,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 Z1443 92),(R Z5334 u86 86),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u102 Z2383 102),Z6139,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3316,(R Z6922 u83 83),Z3316,Z3316⟩⟩,⟨⟨(R Z589 u28 28),Z4757,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u106 Z1753 106),Z5522,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2575 113),Z6320,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3613,Z7172,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z760 15),Z4916,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5739,Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6627,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3813,Z7596,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4176,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1262,Z5111,Z1262,Z1262⟩,⟨Z2229,(R (R Z6010 u68 68) u108 108),Z2229,Z2229⟩,⟨Z3220,(R Z6810 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z437 65),Z4570,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1504 30),(R Z5360 u86 86),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,(R Z7013 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z656 79),(R Z4796 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,Z5564,Z1809,Z1809⟩,⟨Z2700,Z6428,Z2700,Z2700⟩,⟨Z3661,(R Z7253 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z794 79),Z4969,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5776,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2986 u42 42),(R Z6675 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3861,(R Z7754 u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4006,(R (R Z7847 u108 108) u116 116),(R u1 Z13 1)⟩,⟨Z1025,Z5011,Z1025,Z1025⟩,⟨(R u40 (R Z2051 u38 38) 40),Z5832,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨(R u127 Z3049 127),(R Z6706 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z268,(R Z4308 u86 86),Z268,Z268⟩,⟨Z1324,Z5153,Z1324,Z1324⟩,⟨Z2312,Z6063,Z2312,Z2312⟩,⟨(R u127 Z3255 127),(R Z6862 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4680,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5404 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6230 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R (R Z7065 u83 83) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z715,Z4856,Z715,Z715⟩,⟨(R u40 Z1831 40),Z5655,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2779 u38 38),Z6555,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3726,(R Z7322 u83 83),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5047,Z1095,Z1095⟩,⟨(R u106 Z2115 106),Z5866,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3097 u28 28),(R Z6730 u68 68),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z314 15),Z4418,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5191,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6099,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3272 63),(R Z6896 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4733,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5450,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6278 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3525,(R Z7134 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z746 79),Z4892,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),Z5709,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),Z6596,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3764,(R Z7450 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5084 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z5966 u68 68) u83 83),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4510,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1490,(R Z5338 u86 86),Z1490,Z1490⟩,⟨(R u106 Z2387 106),(R Z6151 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3320,(R Z6941 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u92 Z603 92),Z4765,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1770,Z5539,Z1770,Z1770⟩,⟨(R u49 Z2607 49),Z6336,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3619,(R (R Z7186 u82 82) u83 83),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z764 15),Z4920,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1958 102),Z5748,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2940 113),(R Z6656 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3823,(R (R Z7624 u108 108) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4258 u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1285,Z5127,Z1285,Z1285⟩,⟨(R Z2240 u108 108),(R Z6016 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3227 u94 94),(R Z6817 u68 68),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4578,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1508 30),(R Z5365 u86 86),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3376,(R Z7030 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z660 79),Z4803,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,Z5577,Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R Z6440 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3670,(R (R Z7262 u82 82) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4975,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,Z5780,Z2016,Z2016⟩,⟨(R Z2991 u42 42),(R (R Z6680 u108 108) u116 116),(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3866,(R Z7761 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4020,(R Z7852 u116 116),(R u65 Z20 65)⟩,⟨(R Z1071 u86 86),Z5017,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2083,Z5836,Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z6711,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4326,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1355,Z5166,Z1355,Z1355⟩,⟨Z2340,Z6080,Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z502,Z4694,Z502,Z502⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5408 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6242 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R Z7079 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z721 u94 94),Z4863,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u40 Z1835 40),Z5662,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u102 Z2793 102),(R Z6560 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3733,(R Z7361 u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,Z5052,Z1142,Z1142⟩,⟨Z2135,Z5870,Z2135,Z2135⟩,⟨Z3124,(R Z6739 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),Z4432,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 Z1433 92),(R Z5315 u86 86),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u106 Z2375 106),(R Z6106 u83 83),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3292 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4741,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5463,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2546 49),(R Z6286 u83 83),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3543,(R Z7163 u108 108),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z750 79),Z4899,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,Z5714,Z1897,Z1897⟩,⟨(R u40 Z2865 40),(R Z6611 u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3774,(R (R Z7480 u108 108) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4127 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,Z5098,Z1236,Z1236⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5980 u68 68),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3188,(R Z6783 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z408 1),Z4544,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1494 u94 94),(R Z5342 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6159 u116 116),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R Z4786 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1788,Z5545,Z1788,Z1788⟩,⟨(R (R Z2645 u83 83) u116 116),Z6344,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3635,(R (R Z7199 u82 82) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z768 15),(R Z4942 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1968 102),Z5762,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2952 113),(R Z6663 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3842,Z7629,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4266 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u30 Z1293 30),Z5134,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2249,(R Z6022 u68 68),Z2249,Z2249⟩,⟨(R u63 Z3235 63),(R Z6844 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z455,Z4586,Z455,Z455⟩,⟨(R u30 Z1512 30),(R Z5372 u86 86),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6204 u82 82),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3413,(R Z7035 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u30 Z679 30),Z4816,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1818,Z5583,Z1818,Z1818⟩,⟨(R u113 Z2732 113),Z6448,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3692,(R (R Z7283 u82 82) u108 108),Z3692,Z3692⟩⟩,⟨⟨(R Z885 u20 20),Z4987,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2028 u104 104),Z5784,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3003 106),(R Z6686 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3880,(R (R Z7788 u108 108) u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1081 30),Z5032,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2104 u42 42),Z5856,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,(R Z6716 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z282 102),Z4374,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u92 Z1370 92),Z5178,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨Z3264,(R (R Z6882 u68 68) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z506,Z4706,Z506,Z506⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5413 u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2533 113),(R Z6260 u83 83),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,Z7101,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z730 15),Z4867,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5693,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2815 63),Z6566,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3745,(R Z7393 u83 83),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1171,(R Z5073 u86 86),Z1171,Z1171⟩,⟨(R u106 Z2170 106),(R Z5935 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3140 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4470,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5328 u86 86),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6120,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3296 127),(R Z6913 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z574,Z4750,Z574,Z574⟩,⟨(R (R Z1737 u38 38) u42 42),Z5507,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2550 49),(R Z6292 u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,(R Z7167 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),Z4907,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1905 102),Z5727,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u88 Z2889 88),(R Z6618 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3797,(R Z7486 u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z152,Z4146,Z152,Z152⟩,⟨Z1247,Z5105,Z1247,Z1247⟩,⟨Z2210,(R Z5995 u68 68),Z2210,Z2210⟩,⟨(R u30 Z3197 30),(R Z6789 u68 68),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u1 Z423 1),Z4558,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1499,(R Z5352 u86 86),Z1499,Z1499⟩,⟨Z2401,Z6167,Z2401,Z2401⟩,⟨Z3351,(R Z6996 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z645 79),(R Z4791 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1798,Z5550,Z1798,Z1798⟩,⟨(R Z2670 u20 20),Z6410,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3642,(R (R Z7224 u82 82) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z788 79),(R Z4949 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5766,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2958 113),Z6670,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3849,(R Z7736 u108 108),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4274 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1297,Z5140,Z1297,Z1297⟩,⟨Z2259,Z6032,Z2259,Z2259⟩,⟨(R u63 Z3247 63),(R Z6848 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4634,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u30 Z1516 30),(R Z5378 u86 86),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6215 u82 82) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3432,(R Z7043 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z689,Z4822,Z689,Z689⟩,⟨Z1822,Z5598,Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6540,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3701,(R (R Z7287 u82 82) u116 116),Z3701,Z3701⟩⟩,⟨⟨Z889,Z4999,Z889,Z889⟩,⟨(R u40 Z2037 40),Z5788,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z3010 106),(R Z6691 u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3886,(R Z7812 u116 116),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3994,(R (R Z7843 u108 108) u116 116),(R u1 Z8 1)⟩,⟨(R Z940 u20 20),Z5008,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2048 40),Z5828,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u63 Z3025 63),Z6700,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4300 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1308,Z5149,Z1308,Z1308⟩,⟨(R Z2264 u42 42),Z6044,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3252 127),(R Z6859 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4674,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u30 Z1525 30),(R Z5394 u86 86),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2515 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3445,(R Z7055 u83 83),Z3445,Z3445⟩⟩,⟨⟨Z704,Z4849,Z704,Z704⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R Z2776 u38 38),(R Z6551 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3722,(R Z7292 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4060 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1086,Z5043,Z1086,Z1086⟩,⟨(R u106 Z2110 106),Z5863,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3094 u28 28),(R Z6727 u68 68),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z294 u86 86),Z4406,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 Z1424 92),Z5187,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2358,Z6095,Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z6888,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4720,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5419,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6274 u83 83) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,Z7128,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z743 79),Z4882,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R Z6583 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,Z7422,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1216 88),(R Z5080 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2181 106),(R Z5960 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3162 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,Z4502,Z353,Z353⟩,⟨Z1447,(R Z5335 u86 86),Z1447,Z1447⟩,⟨Z2384,Z6140,Z2384,Z2384⟩,⟨Z3317,(R (R Z6927 u83 83) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u28 28),Z4758,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5531,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2594,Z6328,Z2594,Z2594⟩,⟨Z3614,(R (R Z7173 u82 82) u83 83),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z761 15),Z4917,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1955 102),Z5743,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2921 49),Z6628,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3814,(R Z7609 u116 116),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4178,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1274,Z5112,Z1274,Z1274⟩,⟨(R Z2236 u108 108),(R (R Z6011 u68 68) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3224,(R (R Z6813 u68 68) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z440 65),Z4572,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1505 30),(R Z5361 u86 86),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3370,(R Z7027 u108 108),Z3370,Z3370⟩⟩,⟨⟨(R u79 Z657 79),(R Z4797 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1810,Z5565,Z1810,Z1810⟩,⟨(R u49 Z2701 49),(R Z6430 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3663,(R (R Z7254 u82 82) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z810,Z4971,Z810,Z810⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨Z2987,(R Z6676 u108 108),Z2987,Z2987⟩,⟨Z3862,Z7758,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4008,(R Z7848 u108 108),(R u1 Z15 1)⟩,⟨Z1048,Z5013,Z1048,Z1048⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5833,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u127 Z3050 127),(R Z6707 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4310 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u92 Z1330 92),Z5154,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2314,Z6064,Z2314,Z2314⟩,⟨(R u127 Z3256 127),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4686,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5405 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6231 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R Z7066 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R Z718 u94 94),Z4858,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1832,Z5658,Z1832,Z1832⟩,⟨(R u102 Z2782 102),Z6556,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3727,(R Z7331 u83 83),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1096 30),Z5049,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R u106 Z2116 106),Z5867,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u92 Z3101 92),(R (R Z6731 u68 68) u82 82),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u15 Z315 15),Z4419,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 Z1430 92),Z5192,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2372 u38 38),Z6100,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3273 63),(R Z6898 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4735 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5451,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6280 u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,Z7136,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z747 79),Z4894,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),Z5711,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),Z6607,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3765,Z7451,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4118,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5085 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5968 u68 68) u83 83),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3166 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4516,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1491,(R Z5339 u86 86),Z1491,Z1491⟩,⟨(R u102 Z2388 102),(R Z6152 u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3321,Z6942,Z3321,Z3321⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4767,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1783,Z5540,Z1783,Z1783⟩,⟨(R u49 Z2610 49),(R Z6338 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,(R Z7192 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z765 15),(R Z4938 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1959 102),Z5749,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2943 113),Z6659,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3829,(R Z7625 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4259 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,Z5128,Z1286,Z1286⟩,⟨Z2241,(R (R Z6018 u68 68) u116 116),Z2241,Z2241⟩,⟨(R Z3228 u94 94),(R Z6839 u68 68),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4580,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1509 30),(R Z5369 u86 86),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2454,(R Z6195 u82 82),Z2454,Z2454⟩,⟨Z3378,(R Z7031 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z671,Z4811,Z671,Z671⟩,⟨Z1814,Z5580,Z1814,Z1814⟩,⟨(R u49 Z2719 49),Z6444,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3689,(R (R Z7267 u82 82) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4977,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2024 u104 104),Z5781,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u106 Z2994 106),(R Z6682 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3868,(R Z7762 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u86 86),Z5018,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2095,Z5853,Z2095,Z2095⟩,⟨(R u127 Z3062 127),Z6712,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4364,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1356,Z5167,Z1356,Z1356⟩,⟨Z2342,(R Z6082 u108 108),Z2342,Z2342⟩,⟨(R u127 Z3260 127),(R Z6879 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4696,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5409 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6244 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,Z7080,Z3489,Z3489⟩⟩,⟨⟨(R Z722 u94 94),Z4864,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u40 Z1836 40),Z5668,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u102 Z2796 102),Z6562,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3735,(R (R (R Z7389 u83 83) u108 108) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),Z5053,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2167 106),Z5871,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3127 63),(R Z6740 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4462,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5316 u86 86),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u102 Z2376 102),(R Z6108 u83 83),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3293 127),(R Z6902 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4747,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5504,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2547 49),(R Z6288 u83 83),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,(R (R Z7164 u108 108) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),Z4900,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),Z5715,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u40 Z2871 40),(R Z6612 u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3793,(R Z7481 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1238,Z5099,Z1238,Z1238⟩,⟨Z2189,(R Z5990 u68 68),Z2189,Z2189⟩,⟨Z3194,(R Z6784 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z411 1),Z4550,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1495 u94 94),(R Z5348 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6160 u116 116),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3326,(R Z6968 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z630 15),(R Z4787 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1789,Z5546,Z1789,Z1789⟩,⟨Z2664,Z6346,Z2664,Z2664⟩,⟨Z3637,(R Z7200 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z785 79),(R Z4946 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1969 102),Z5763,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2953 113),(R Z6664 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3845,(R Z7630 u116 116),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4267 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1294 30),Z5135,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2250,(R Z6026 u68 68),Z2250,Z2250⟩,⟨(R u63 Z3237 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z459,Z4588,Z459,Z459⟩,⟨(R u30 Z1513 30),(R Z5374 u86 86),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6210 u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3417,Z7036,Z3417,Z3417⟩⟩,⟨⟨Z684,Z4818,Z684,Z684⟩,⟨(R u40 Z1819 40),Z5584,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2733 113),Z6535,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3694,(R (R (R Z7284 u82 82) u108 108) u116 116),Z3694,Z3694⟩⟩,⟨⟨(R Z886 u20 20),Z4991,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2029,Z5785,Z2029,Z2029⟩,⟨(R u106 Z3005 106),(R Z6687 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3881,(R Z7794 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z5033,Z1082,Z1082⟩,⟨(R Z2105 u42 42),Z5857,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3083,(R Z6718 u68 68),Z3083,Z3083⟩⟩,⟨⟨Z284,Z4378,Z284,Z284⟩,⟨(R u92 Z1371 92),Z5179,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2347,Z6088,Z2347,Z2347⟩,⟨(R u63 Z3265 63),(R Z6883 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z512,Z4710,Z512,Z512⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5414 u86 86),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2534 113),(R Z6262 u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z7102 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z731 15),Z4877,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5694,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),Z6567,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3746,(R Z7394 u83 83),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1181 u83 83),(R Z5074 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u106 Z2171 106),(R Z5943 u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3151 127),(R Z6746 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4476,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5329 u86 86),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u106 Z2380 106),Z6130,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3298 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z580,(R Z4752 u86 86),Z580,Z580⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5509,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2551 49),Z6310,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,Z7168,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z755 79),Z4910,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1906 102),Z5728,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u88 Z2900 88),(R Z6620 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3799,Z7488,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z159,Z4148,Z159,Z159⟩,⟨Z1248,Z5107,Z1248,Z1248⟩,⟨Z2211,(R Z5998 u68 68),Z2211,Z2211⟩,⟨Z3198,(R (R Z6790 u68 68) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z424 1),Z4560,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u30 Z1501 30),(R Z5353 u86 86),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6168,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,(R Z6998 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),(R Z4793 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1799,Z5560,Z1799,Z1799⟩,⟨(R Z2671 u20 20),Z6412,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3644,(R Z7226 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z789 79),(R Z4950 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5767,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2961,Z6671,Z2961,Z2961⟩,⟨Z3854,(R Z7738 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4276 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1298,Z5144,Z1298,Z1298⟩,⟨Z2260,(R Z6034 u82 82),Z2260,Z2260⟩,⟨(R u127 Z3248 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4636,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u30 Z1517 30),(R Z5379 u86 86),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u49 Z2509 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,(R (R Z7048 u82 82) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u30 Z690 30),Z4823,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u40 Z1823 40),Z5607,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2750,Z6546,Z2750,Z2750⟩,⟨Z3703,(R Z7288 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z934,Z5000,Z934,Z934⟩,⟨(R u40 Z2038 40),Z5823,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u106 Z3011 106),(R Z6692 u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3976,(R Z7815 u116 116),Z3976,Z3976⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4000,(R Z7844 u108 108),(R u1 Z9 1)⟩,⟨(R Z941 u20 20),Z5009,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2049 40),Z5830,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3037 63),(R Z6702 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4302 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1317 92),Z5151,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2300,Z6050,Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z491,Z4676,Z491,Z491⟩,⟨(R u30 Z1526 30),(R Z5395 u86 86),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u49 Z2518 49),(R Z6226 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,(R Z7058 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z708,Z4851,Z708,Z708⟩,⟨(R u40 Z1829 40),Z5643,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2777 u38 38),(R Z6552 u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3724,(R (R Z7304 u83 83) u116 116),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1093 30),Z5045,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u106 Z2112 106),Z5864,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3095 u28 28),(R (R Z6728 u68 68) u116 116),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z300,Z4408,Z300,Z300⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5188,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2364,Z6096,Z2364,Z2364⟩,⟨(R u63 Z3270 63),Z6891,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4726,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5427,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6275 u83 83) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,Z7129,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),Z4890,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,Z5703,Z1885,Z1885⟩,⟨(R u127 Z2847 127),(R Z6584 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3762,Z7445,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1218 88),(R Z5082 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2182 106),(R (R Z5962 u68 68) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3163 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4506,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u30 Z1452 30),(R Z5336 u86 86),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6148,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3318,(R Z6928 u83 83),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u28 28),Z4760,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5532,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2597 49),(R Z6330 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,(R (R (R Z7183 u82 82) u83 83) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z762 15),Z4918,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1956 102),Z5745,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2929 49),(R Z6654 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3816,(R Z7618 u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z194,Z4186,Z194,Z194⟩,⟨Z1282,Z5113,Z1282,Z1282⟩,⟨(R Z2237 u108 108),(R (R Z6012 u68 68) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3225 u94 94),(R (R Z6815 u68 68) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z441 65),Z4574,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1506 30),(R Z5362 u86 86),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,(R (R Z7028 u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z658 79),(R Z4798 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1811,Z5573,Z1811,Z1811⟩,⟨(R u49 Z2705 49),(R Z6432 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3665,(R Z7255 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4973,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1978 40),Z5778,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2989 u42 42),(R (R Z6678 u108 108) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3863,(R Z7759 u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R Z7849 u116 116),(R u1 Z18 1)⟩,⟨Z1063,Z5015,Z1063,Z1063⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5834,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u127 Z3056 127),(R Z6708 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4314,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5155,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2318,Z6071,Z2318,Z2318⟩,⟨(R u127 Z3257 127),(R (R Z6876 u68 68) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4688,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5406 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6232 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R Z7067 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z719,Z4860,Z719,Z719⟩,⟨Z1833,Z5659,Z1833,Z1833⟩,⟨(R u102 Z2787 102),(R Z6558 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3729,(R (R Z7357 u83 83) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4074,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z5050,Z1129,Z1129⟩,⟨Z2121,Z5868,Z2121,Z2121⟩,⟨(R u92 Z3110 92),(R Z6735 u68 68),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z317 15),Z4420,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5313 u86 86),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6102 u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3274 63),Z6899,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4739,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5452,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z6282 u83 83) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3539,(R Z7142 u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z748 79),Z4896,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),Z5712,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,Z6608,Z2855,Z2855⟩,⟨Z3767,(R Z7465 u116 116),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4125 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5086 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5970 u68 68),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3175,(R (R Z6762 u68 68) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4524,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1492,(R Z5340 u86 86),Z1492,Z1492⟩,⟨(R u102 Z2389 102),Z6156,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3322,(R Z6943 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z618,(R Z4784 u86 86),Z618,Z618⟩,⟨Z1785,Z5541,Z1785,Z1785⟩,⟨(R u113 Z2632 113),(R Z6340 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3632,(R (R Z7197 u82 82) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z766 15),(R Z4940 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1960 102),Z5751,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2946 113),Z6660,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3830,(R Z7626 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4262 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1287,Z5130,Z1287,Z1287⟩,⟨Z2247,(R (R Z6019 u68 68) u116 116),Z2247,Z2247⟩,⟨(R Z3229 u94 94),(R Z6840 u68 68),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4582,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1510 30),(R Z5370 u86 86),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u40 Z2465 40),(R Z6196 u82 82),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3380,Z7032,Z3380,Z3380⟩⟩,⟨⟨(R u30 Z677 30),Z4812,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1815,Z5581,Z1815,Z1815⟩,⟨(R u113 Z2727 113),Z6446,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3690,(R (R Z7269 u82 82) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4978,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2025 u104 104),Z5782,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z2997 106),(R Z6683 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3875,(R Z7766 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u86 86),Z5019,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2096,Z5854,Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R Z6713 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z275,Z4366,Z275,Z275⟩,⟨(R Z1364 u28 28),Z5168,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2343,(R Z6083 u108 108),Z2343,Z2343⟩,⟨(R u127 Z3261 127),(R Z6880 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4698,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5411 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6254 u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,Z7081,Z3491,Z3491⟩⟩,⟨⟨(R Z723 u94 94),Z4865,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u40 Z1837 40),Z5669,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2801 u86 86),Z6563,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3739,(R (R Z7390 u83 83) u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4092,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1158 88),Z5055,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2168 106),Z5872,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3128 63),(R (R Z6743 u68 68) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4464,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5323 u86 86),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2377,Z6112,Z2377,Z2377⟩,⟨(R u127 Z3294 127),(R Z6907 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4748,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1735 u38 38),Z5505,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2548 49),(R Z6290 u83 83),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3557,(R Z7165 u108 108),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z752 79),Z4901,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1900 102),Z5716,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u40 Z2876 40),Z6615,(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3794,(R Z7483 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4134,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1241,Z5103,Z1241,Z1241⟩,⟨Z2191,(R Z5991 u68 68),Z2191,Z2191⟩,⟨(R u30 Z3195 30),(R Z6785 u68 68),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u1 Z414 1),Z4551,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1496 u94 94),(R Z5349 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u106 Z2393 106),Z6163,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3327,Z6969,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z634 15),(R Z4788 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,Z5547,Z1796,Z1796⟩,⟨Z2668,Z6347,Z2668,Z2668⟩,⟨Z3639,(R (R Z7222 u82 82) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z786 79),(R Z4947 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1970 102),Z5764,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2955 113),Z6667,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3847,(R Z7631 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z218,(R Z4270 u86 86),Z218,Z218⟩,⟨(R u30 Z1295 30),Z5137,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2251,(R Z6027 u68 68),Z2251,Z2251⟩,⟨(R u63 Z3242 63),(R Z6846 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z471,Z4626,Z471,Z471⟩,⟨(R u30 Z1514 30),(R Z5376 u86 86),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2503 u108 108),(R Z6212 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3418,(R Z7038 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z686,Z4820,Z686,Z686⟩,⟨Z1820,Z5585,Z1820,Z1820⟩,⟨(R u113 Z2739 113),Z6538,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3696,(R (R Z7285 u82 82) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z887 u20 20),Z4996,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z2035 40),Z5786,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u106 Z3007 106),(R Z6688 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3883,(R (R Z7809 u108 108) u116 116),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1083,Z5034,Z1083,Z1083⟩,⟨(R Z2107 u42 42),Z5858,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3085,(R Z6721 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u102 Z286 102),Z4384,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1393 u83 83),Z5183,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2348,(R Z6090 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R Z6884 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4712,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5415 u86 86),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2535 113),(R Z6264 u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z7104 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z737 15),Z4878,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5696,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),Z6568,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3756,(R (R Z7395 u83 83) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4105,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2172 106),(R Z5954 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3152 127),(R Z6747 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4490,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 Z1439 92),(R Z5330 u86 86),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u106 Z2381 106),Z6132,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3299 127),(R Z6915 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z583,Z4753,Z583,Z583⟩,⟨(R u102 Z1750 102),Z5520,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2572 113),Z6311,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3578,(R Z7170 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z757 79),Z4911,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z5729,Z1911,Z1911⟩,⟨(R (R Z2906 u104 104) u116 116),Z6623,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3800,(R Z7592 u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4152,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1259,Z5109,Z1259,Z1259⟩,⟨Z2212,(R Z6000 u68 68),Z2212,Z2212⟩,⟨Z3208,(R Z6791 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z426 1),Z4566,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1502 30),(R Z5355 u86 86),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6170 u82 82) u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3353,Z6999,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z647 79),(R Z4794 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1800,Z5562,Z1800,Z1800⟩,⟨(R Z2672 u20 20),Z6416,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3647,(R Z7248 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z791 79),(R Z4951 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5774,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2965,Z6672,Z2965,Z2965⟩,⟨Z3858,(R Z7743 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4290 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1305 30),Z5145,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2261,(R Z6036 u82 82),Z2261,Z2261⟩,⟨(R u127 Z3249 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4638,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u30 Z1518 30),(R Z5380 u86 86),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u49 Z2510 49),(R Z6218 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3437,(R (R Z7050 u82 82) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u30 Z691 30),Z4824,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u40 Z1824 40),Z5611,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2753,Z6547,Z2753,Z2753⟩,⟨Z3704,(R Z7289 u82 82),Z3704,Z3704⟩⟩,⟨⟨Z935,Z5001,Z935,Z935⟩,⟨(R u40 Z2039 40),Z5824,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3013,Z6695,Z3013,Z3013⟩,⟨Z3980,(R Z7816 u116 116),Z3980,Z3980⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27231 ok27231)
