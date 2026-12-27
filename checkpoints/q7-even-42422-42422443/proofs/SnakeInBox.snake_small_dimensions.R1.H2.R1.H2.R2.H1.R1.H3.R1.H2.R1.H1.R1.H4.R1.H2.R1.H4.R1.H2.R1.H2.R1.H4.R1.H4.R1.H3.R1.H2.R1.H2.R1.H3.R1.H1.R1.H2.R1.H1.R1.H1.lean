import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 7453331383668640809016) (lf 57349)) (node (lf 1564833) (lf 9150404808059149271080) (lf 1564833) (lf 1564833)) (node (lf 1468229559387799623) (lf 1099000914557960212) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16980484331) (lf 882780299124572168) (lf 16980484331) (lf 16980484331))) (node (node (lf 92919001325701) (lf 3391869) (lf 945863679793578052) (lf 92919001325701)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 62128917192721) (lf 105014769614890) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 76972793987084) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724190736521) (lf 8855301925681393827856) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369129474180055056) (lf 9150548944137946316878) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 51133398278219) (lf 107758515585092) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 945837291514511380) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88520954912905) (lf 7896134288639582126104) (lf 88520954912905) (lf 88520954912905)) (node (lf 1116998273120780456) (lf 1004392886252634124) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876069) (lf 1004423677276291154) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 1098968476817358884) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 945857082321141816) (lf 2483101701)) (node (lf 6509830173) (lf 123156980039726) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 122606553006116) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 666609716033650700) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 7895891089861657165840) (lf 115455700910160) (lf 10403029131)) (node (lf 7046766601) (lf 117659958689846) (lf 7046766601) (lf 7046766601)) (node (lf 133605361344659) (lf 891817741525762098) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306077753) (lf 6789149498030877360148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 9150593946049359642640) (lf 14161191059) (lf 14161191059)) (node (lf 133053122240658) (lf 9150593984532266614870) (lf 133053122240658) (lf 133053122240658)) (node (lf 6241869853) (lf 909835982755938374) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 747687704002871332) (lf 2105595) (lf 2105595))) (node (node (lf 10537361547) (lf 113260167282716) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 122604942393356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369543845) (lf 134148203995224) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 882796793409601574) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 8707746011679214305340) (lf 13221798021)) (node (lf 15101075617) (lf 117659958689846) (lf 15101075617) (lf 15101075617)) (node (lf 15906463941) (lf 860285396503117862) (lf 15906463941) (lf 15906463941)) (node (lf 140753663541484) (lf 7231871351402665394188) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720907) (lf 7895963147455695224848) (lf 1098999263142838360) (lf 86321394720907)) (node (lf 102816082649227) (lf 138552290541646) (lf 102816082649227) (lf 102816082649227)) (node (lf 6241853509) (lf 1004411580903374904) (lf 6241853509) (lf 6241853509)) (node (lf 8389615723) (lf 7305739396888977145876) (lf 8389615723) (lf 8389615723))) (node (node (lf 85772108734610) (lf 8855193843688383250456) (lf 85772108734610) (lf 85772108734610)) (node (lf 101717107859607) (lf 860277697908342792) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 1099000917913403462) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 7305757420083579682852) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280084) (lf 8043708243428550230044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551351550138) (lf 1004392886789505044) (lf 138551351550138) (lf 138551351550138)) (node (lf 66528037642341) (lf 5460866824533992112136) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 990883184466690086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 1062952873400926268) (lf 13356032135)) (node (lf 30239724199943) (lf 123159127523406) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523139655) (lf 1004423674323501094) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 7305757406889440149516) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 7084333429808762830864) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 9150566947541339553850) (lf 131403384971407) (lf 131403384971407)) (node (lf 999917328870719638) (lf 1004423675799896124) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366077) (lf 9002857866071852417044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 100065759117336) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 105012487979016) (lf 35737953443865) (lf 35737953443865)) (node (lf 140752589668572) (lf 1099000918181838922) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249018081) (lf 909817290051633188) (lf 17249018081) (lf 17249018081))) (node (node (lf 6936696433977169445004) (lf 117659019165736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 122605479264276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726091) (lf 738665111048454152) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 93465468338218) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 846777891995222072) (lf 155659)) (node (lf 1564827) (lf 9150449844055423057960) (lf 1564827) (lf 1564827)) (node (lf 15503843527) (lf 1004396186398179364) (lf 15503843527) (lf 15503843527)) (node (lf 1135039063399416036) (lf 74773770665992) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268844169) (lf 3359103) (lf 1062957271447437380) (lf 10268844169)) (node (lf 3825541159) (lf 138550143057966) (lf 3825541159) (lf 3825541159)) (node (lf 1513271053890756624) (lf 93464864423978) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16712130791) (lf 1062926485121990668) (lf 16712130791) (lf 16712130791))) (node (node (lf 79724123619464) (lf 8855364976076177129488) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466419) (lf 9150566958536455831630) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 1004423676336767044) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 81370840498196) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6789122479188201341064) (lf 8043744270026546003992) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1116998273120665752) (lf 860288693293219852) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 7047258149) (lf 1098993770618060882) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 828753596270444582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 1062950674377605176) (lf 4630618117)) (node (lf 4362346513) (lf 1490998) (lf 4362346513) (lf 4362346513)) (node (lf 1486246157188972619) (lf 90166329540644) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1974385) (lf 9002677717688710758412) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 85771570872336) (lf 129749620555856) (lf 13624270987)) (node (lf 101716168335497) (lf 105565599039546) (lf 101716168335497) (lf 101716168335497)) (node (lf 133055538421906) (lf 105015306551346) (lf 133055538421906) (lf 133055538421906)) (node (lf 113643749955258445950812216) (lf 747678908983590932) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 9298275985030361579536) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 9298167939321234718810) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 1004418178912763974) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 9002758795676143108132) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 138548935098396) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 122604942458892) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 1062970465587028060) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 891803991590617126) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 909830484728037436) (lf 2617319431)) (node (lf 160535408869413) (lf 105565599039546) (lf 160535408869413) (lf 160535408869413)) (node (lf 15906463885) (lf 860290894061338662) (lf 15906463885) (lf 15906463885)) (node (lf 8255348851) (lf 8707610877302113878028) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940485) (lf 95667175669776) (lf 1099008059235991656) (lf 9731940485)) (node (lf 128655344124075) (lf 123159932829786) (lf 128655344124075) (lf 128655344124075)) (node (lf 5973254165) (lf 105015709204536) (lf 5973254165) (lf 5973254165)) (node (lf 16980599027) (lf 8117396136133673811988) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 860280996443275272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 1004418179181199434) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 8117414159328276348964) (lf 8658067521) (lf 8658067521))) (node (node (lf 86322065875085) (lf 8043744272225569259548) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1004396185324437524) (lf 1564735) (lf 1564735)) (node (lf 13282196222757368004648) (lf 630578720528236552) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309867) (lf 1098969576328986662) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9003002003250161090620) (lf 9739988966106397196292)) (node (lf 10847144912192706764806) (lf 123159664394326) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 100949364644899552838074382) (lf 1062972118746890278) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 8707709956493916209164) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 102264245534736) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 8855365002464456196160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288983) (lf 1099000917242314812) (lf 6510288983) (lf 6510288983)) (node (lf 114852675792889672658288700) (lf 8117450179329202356244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759301653) (lf 123155503644696) (lf 31337759301653) (lf 31337759301653)) (node (lf 11511056563710617518104) (lf 1004423672310235144) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 843877) (lf 14965997648) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 990882084149657636) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414155484147122316) (lf 138549740404776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 81370236518420) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846250187) (lf 7231871349203642138632) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 93465468403754) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 7748515317645549535288) (lf 1204357)) (node (lf 1826967) (lf 9150548923247225389096) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442438) (lf 882795693293994020) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449960495) (lf 74773770731528) (lf 7449960495) (lf 7449960495))) (node (node (lf 1138699) (lf 3506559) (lf 108857557385286) (lf 1138699)) (node (lf 57727112241161) (lf 9150449847353957941294) (lf 57727112241161) (lf 57727112241161)) (node (lf 7718264915) (lf 105014769811498) (lf 7718264915) (lf 7718264915)) (node (lf 16577880247) (lf 6789140490831622602772) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 8265105194513416765456) (lf 1204243) (lf 1204243)) (node (lf 1378164161762451474) (lf 9298167932724164952142) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9224371956933029675162) (lf 122608700686404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9335178535360133824700) (lf 1098959680724336660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 828750302635278472) (lf 8265123213309972791320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 67623924949035) (lf 882782499154460684) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 120952655151192) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 9002839861568947552294) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 990893079266000952) (lf 9463472261)) (node (lf 10805813393) (lf 1753174) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 1004423674189283364) (lf 14698537163) (lf 14698537163)) (node (lf 7584194665) (lf 7453223273088327909388) (lf 7584194665) (lf 7584194665))) (node (node (lf 7453250302387237781643) (lf 8264843985735028801552) (lf 134148204068944) (lf 7453250302387237781643)) (node (lf 92919873962120) (lf 117660629778496) (lf 92919873962120) (lf 92919873962120)) (node (lf 7852466259) (lf 122607492726834) (lf 7852466259) (lf 7852466259)) (node (lf 141303956283577) (lf 6936741465019331723284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944596496403) (lf 7600761203478323494936) (lf 15944596496403) (lf 15944596496403)) (node (lf 30239992635415) (lf 122606687084582) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890977949) (lf 990900776048754758) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 765702102512386084) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 122604942589964) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 129755190755432) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 91266445082662) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 103361072988220) (lf 9597689991)) (node (lf 125905424130181) (lf 117660629778496) (lf 125905424130181) (lf 125905424130181)) (node (lf 15906611341) (lf 1004413778718703654) (lf 15906611341) (lf 15906611341)) (node (lf 8255332403) (lf 765688908372852748) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 105562780467216) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 7852498965) (lf 1062972119954849848) (lf 7852498965) (lf 7852498965)) (node (lf 16846315739) (lf 7231970434992514236436) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 117657945423896) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 1004410478170505224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 990902975072010314) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 7453367401470543560740) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 8855446047466539712540) (lf 88521223348365) (lf 88521223348365)) (node (lf 516143) (lf 882810540257738772) (lf 516143) (lf 516143)) (node (lf 7449976939) (lf 6789068426640514777096) (lf 7449976939) (lf 7449976939)) (node (lf 3309873) (lf 9002839863767970807850) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740061028098951421956) (lf 3375481) (lf 891820483728162884) (lf 9740061028098951421956)) (node (lf 100616656707719) (lf 136354072559706) (lf 100616656707719) (lf 100616656707719)) (node (lf 1071978770998051014) (lf 860288695306485802) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028069) (lf 882782499758440460) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 123154966773776) (lf 13892968591) (lf 13892968591)) (node (lf 7583686697) (lf 8855401031261475225664) (lf 7583686697) (lf 7583686697)) (node (lf 53332287348761) (lf 909834889686761540) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067245805) (lf 9002902902068126203924) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48932092846089) (lf 7600878297068635340824) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107875993) (lf 1062924286098661384) (lf 101717107875993) (lf 101717107875993)) (node (lf 1594336947366314084) (lf 14966128720) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3219847) (lf 945846087607533604) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 8855220874082240544808) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 1004423673115541524) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 9002758780282980319240) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 846774592386596914) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 80273610948740) (lf 3457359) (lf 9002893914660080746552) (lf 80273610948740)) (node (lf 1318945) (lf 9150666016837537234984) (lf 1318945) (lf 1318945)) (node (lf 13289160840) (lf 909832139095752740) (lf 13289160840) (lf 13289160840)) (node (lf 16175194319) (lf 6051198665889813790732) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 83572547584016) (lf 990902974870650954) (lf 5033271307)) (node (lf 57728185999397) (lf 8855446057362144362542) (lf 57728185999397) (lf 57728185999397)) (node (lf 12470512453668972421138) (lf 1098983323848310826) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 9150697582724241866934) (lf 7748371182666264117268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 8855419019271705673744) (lf 5570453523) (lf 5570453523)) (node (lf 133602945163411) (lf 8855419057754612645974) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510321755) (lf 1098986074036666436) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 7231871364596804927524) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 92369446043676) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 909832137485139980) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676933) (lf 129755190755416) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 846767996390572070) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 990893080071340088) (lf 10000375941)) (node (lf 12953329817) (lf 2031736) (lf 12953329817) (lf 12953329817)) (node (lf 14698504331) (lf 1062972118612672548) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991999184976) (lf 8117306059743079727116) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1206973497100812292) (lf 6420223621556246741008) (lf 9003002015344788996178) (lf 1206973497100812292)) (node (lf 1342104577880973322) (lf 138551351017536) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 6241804309) (lf 1098976173398679602) (lf 6241804309) (lf 6241804309)) (node (lf 136905708437688) (lf 8707628896098669903892) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86321931657363) (lf 6715371531134182948888) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 860264503768612872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 1062958376529264710) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 828752496758816804) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 138548935098396) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 1098983321835044876) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577781927) (lf 134148204068959) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 9002956955159259398182) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 8117513251714218213436) (lf 11208351879)) (node (lf 125355601207428) (lf 136352327729216) (lf 125355601207428) (lf 125355601207428)) (node (lf 129757137682572) (lf 1004418176765280294) (lf 129757137682572) (lf 129757137682572)) (node (lf 16443662547) (lf 828739303156154380) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239499) (lf 123154966773776) (lf 3154239499) (lf 3154239499)) (node (lf 61026049810471) (lf 9150449851752004452406) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 909832140706365500) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 846758099712180244) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 136349643374616) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023607) (lf 1004413776705437704) (lf 66524816023607) (lf 66524816023607)) (node (lf 106389051217826615441096736) (lf 1062960575552520266) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050865) (lf 882795693897973796) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914386137229) (lf 100066832859176) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 909832138022010900) (lf 1564847) (lf 1564847)) (node (lf 8255266891) (lf 8707529810309797806088) (lf 8255266891) (lf 8255266891)) (node (lf 3227955) (lf 882798991359115306) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10268778631) (lf 3506553) (lf 107758045757508) (lf 10268778631)) (node (lf 1035927981531660455) (lf 138553498501216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092016033906830) (lf 1004410480452206634) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136355885498596) (lf 76972793921548) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 44531361882121) (lf 8855256889685120040976) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362412049) (lf 9150666030031676768320) (lf 4362412049) (lf 4362412049)) (node (lf 8120901657) (lf 122608700489796) (lf 8120901657) (lf 8120901657)) (node (lf 141304224719085) (lf 990873288056635412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107194376) (lf 7896071238244798824472) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 136902151184553) (lf 1099000913752653832) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925351) (lf 115461539430482) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1062939679261392932) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 131952670539816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 1062954525352886292) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868458) (lf 828737104132898824) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195205) (lf 1062947375842721842) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 846777890384609336) (lf 90117)) (node (lf 1826977) (lf 7600923341861002149928) (lf 1826977) (lf 1826977)) (node (lf 1468229558850871302) (lf 860278799299035172) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16175177957) (lf 882780300735184904) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268778629) (lf 3416479) (lf 8117513256112264724548) (lf 10268778629)) (node (lf 2751782949) (lf 113261375242286) (lf 2751782949) (lf 2751782949)) (node (lf 1513271053890756686) (lf 122606955659306) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121147447) (lf 1062926485121859596) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 9150449830861283524624) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369155863667130408) (lf 9298122896727891165262) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 67626072629275) (lf 122608700555332) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104664527037) (lf 8117513229723985657876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715631349909) (lf 8043708241229526974488) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116998273120780440) (lf 860278797688422412) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315726437) (lf 115455701016658) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 7231889380094826070054) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 101160975990840) (lf 4630585349)) (node (lf 2214797329) (lf 131953073193006) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 945860936114782244) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 666609716570521612) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 8264825971336519286800) (lf 1098993765584617552) (lf 11476770955)) (node (lf 57728185999369) (lf 131953610063926) (lf 57728185999369) (lf 57728185999369)) (node (lf 133055538446547) (lf 1004411580500721714) (lf 133055538446547) (lf 133055538446547)) (node (lf 66528305946681) (lf 6936723450620822208532) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013723795) (lf 9298167898639304491024) (lf 12013723795) (lf 12013723795)) (node (lf 133053390676114) (lf 9298167937122211463254) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725718605853) (lf 1004413780866187334) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 8117315080136474017828) (lf 2105591) (lf 2105591))) (node (node (lf 12550643867) (lf 123155772080156) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 1004418175020449804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008066820014244) (lf 134155384815704) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490077) (lf 8707745999584586399782) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 891816085681651772) (lf 7231862348606289805445)) (node (lf 8265006124671490523280) (lf 123157516910646) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13624713357) (lf 1004400584578973734) (lf 13624713357) (lf 13624713357)) (node (lf 17181843694) (lf 747674509326467084) (lf 17181843694) (lf 17181843694))) (node (node (lf 9731940491) (lf 8264898028930557345808) (lf 129749620686936) (lf 9731940491)) (node (lf 129205167055019) (lf 119861129461846) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852499033) (lf 1004413779926663224) (lf 7852499033) (lf 7852499033)) (node (lf 8389615707) (lf 7453313349478921994260) (lf 8389615707) (lf 8389615707))) (node (node (lf 83572884127876) (lf 9150341748868272947224) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802102669479) (lf 1004392885984198664) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 111063492853834) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 7453331372673524531236) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 8265069172313467502620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 860278798225293332) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66528037642281) (lf 6051162634893771505672) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 8707854085975643488294) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 1098981670956761148) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 131955220676686) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465414) (lf 105014501376038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315699) (lf 846753701128798220) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 8855220860888101011472) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 7896134310629814681664) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951382) (lf 105015977771068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329235005) (lf 882786896194338836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 105563317338136) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 74773166751752) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709958095008) (lf 115461539381328) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249018049) (lf 909817290588504100) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117288054694580748428) (lf 123156577386536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171361) (lf 945860935041040404) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726059) (lf 738665111585325064) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 1062942977796210730) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1161938600137375748) (lf 3162443) (lf 8707709980683172020280) (lf 1161938600137375748)) (node (lf 1826971) (lf 8265069178910537269288) (lf 1826971) (lf 1826971)) (node (lf 13893165191) (lf 860285396368900132) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 1062924286098538504) (lf 1957999) (lf 1957999))) (node (node (lf 11342585993) (lf 3383707) (lf 1098986069003272260) (lf 11342585993)) (node (lf 2751782921) (lf 7600923345159537033262) (lf 2751782921) (lf 2751782921)) (node (lf 1728595) (lf 122606955724842) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 9003074034455920082956) (lf 16712130775) (lf 16712130775))) (node (node (lf 87970662170764) (lf 9150512881256066826256) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439284424723) (lf 9298140911126400680014) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 107759119401023) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131196) (lf 1062930883168370708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 720660063086346376) (lf 8265105198911463276568) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1531963) (lf 1004403881369075724) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 1098993765584724050) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 828753596807315494) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 1098979471933440056) (lf 2483200005)) (node (lf 6509830161) (lf 1523770) (lf 6509830161) (lf 6509830161)) (node (lf 1486237360290619402) (lf 122606553071652) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129856946281) (lf 6125057699778824273932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 85771570872336) (lf 134148203937872) (lf 11476885643)) (node (lf 101716168319113) (lf 117660227125306) (lf 101716168319113) (lf 101716168319113)) (node (lf 1089990970954113170) (lf 990896933328093234) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 113643749955258445145505848) (lf 8707610881700160389140) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 85772107743256) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796951) (lf 9150666047623862812768) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369885) (lf 108858027212870) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 6936741473815424745508) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 100066027552796) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026781) (lf 990868890211549196) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 1062972122370768988) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 945847186716491814) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 8707773033276978577468) (lf 4764803079)) (node (lf 1315106069458231300) (lf 123157785346106) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 15906611397) (lf 882810541465698342) (lf 15906611397) (lf 15906611397)) (node (lf 7852679251) (lf 9002758782482003574796) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 1179664) (lf 10537279629) (lf 10537279629)) (node (lf 128654538793098) (lf 131956025983066) (lf 128654538793098) (lf 128654538793098)) (node (lf 7852466197) (lf 122607895248952) (lf 7852466197) (lf 7852466197)) (node (lf 16980599019) (lf 828743702276407316) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 102264782405656) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 860288693024784392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 111063492919370) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 846766896878944292) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186389) (lf 8265105201110486532124) (lf 103914386186389) (lf 103914386186389)) (node (lf 532543) (lf 860285395295158292) (lf 532543) (lf 532543)) (node (lf 13282196226605860044840) (lf 8117197971152999383048) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359023) (lf 9003074048749571244070) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 1062952873401057340) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 131955757547606) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 1098983323579875366) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131123) (lf 9002857861673805905932) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892706443) (lf 105562780467216) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664227982) (lf 9150512907644345892928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120901719) (lf 891820491177246788) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 882786897804951572) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759285257) (lf 131951596797976) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719529) (lf 105012488110088) (lf 106115288719529) (lf 106115288719529)) (node (lf 876645) (lf 120959097602128) (lf 876645) (lf 876645)) (node (lf 9482761497348356702400) (lf 90166933454884) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8117414157133615890572) (lf 95668786282536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 122605479329812) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250155) (lf 747672310840082440) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 1098971775352111146) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 882806687940509752) (lf 1138823)) (node (lf 1564815) (lf 8265123222106065813544) (lf 1564815) (lf 1564815)) (node (lf 13356277897) (lf 1004410480049553444) (lf 13356277897) (lf 13356277897)) (node (lf 7449731119) (lf 1098953083654438920) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 3539327) (lf 108858631127110) (lf 1006739467)) (node (lf 3825541157) (lf 8855364992568851546158) (lf 3825541157) (lf 3825541157)) (node (lf 7718199315) (lf 122606955855914) (lf 7718199315) (lf 7718199315)) (node (lf 16577781975) (lf 6936714443421567451156) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 8855401004873196158992) (lf 1812111379) (lf 1812111379)) (node (lf 1378164162030886930) (lf 9150666037728258162766) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 9224371956933029609626) (lf 1062957277017636932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872510601273245884) (lf 9003074038853966594068) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 828750302635262088) (lf 9150593950447406153752) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 67623924949019) (lf 1004410478438940684) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852564517) (lf 122610311200856) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 7231970444888118886438) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 101162049798200) (lf 10000343173)) (node (lf 12953329821) (lf 1785946) (lf 12953329821) (lf 12953329821)) (node (lf 15772278987) (lf 105014367158308) (lf 15772278987) (lf 15772278987)) (node (lf 8657969261) (lf 738667310071709708) (lf 8657969261) (lf 8657969261))) (node (node (lf 1155085) (lf 8855139796094808195088) (lf 1099008059235991632) (lf 1155085)) (node (lf 828755251310133384) (lf 119859653066816) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5973368853) (lf 1062954527366152242) (lf 5973368853) (lf 5973368853)) (node (lf 140754200477940) (lf 765693305882492948) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1677893651) (lf 9150287705672744402968) (lf 1677893651) (lf 1677893651)) (node (lf 93694038668630720082395158) (lf 107764958093380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980353243) (lf 1004423676470984774) (lf 16980353243) (lf 16980353243)) (node (lf 2023663) (lf 8117333094534983532580) (lf 2023663) (lf 2023663))) (node (node (lf 18143888187405) (lf 119857237147676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1423205656265465914) (lf 1062954524816015372) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040911047) (lf 129749620686943) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 1062940778772955174) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 1062952873400860732) (lf 10134560903)) (node (lf 11275640964) (lf 119859653066816) (lf 11275640964) (lf 11275640964)) (node (lf 129757137682628) (lf 105014501179430) (lf 129757137682628) (lf 129757137682628)) (node (lf 7718199347) (lf 765688909446594572) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973575) (lf 113259361976336) (lf 1140973575) (lf 1140973575)) (node (lf 3154468903) (lf 138554572243056) (lf 3154468903) (lf 3154468903)) (node (lf 7852302357) (lf 1099000916973879352) (lf 7852302357) (lf 7852302357)) (node (lf 16846315707) (lf 7305757411287486660628) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 119856968712216) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 891817738707189768) (lf 1515577) (lf 1515577)) (node (lf 53332555800657) (lf 1004423676739420234) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657969217) (lf 882795692287361060) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638229) (lf 9298167905236374257692) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581247) (lf 882786897200971796) (lf 1581247) (lf 1581247)) (node (lf 8255283307) (lf 6936642379230459625480) (lf 8255283307) (lf 8255283307)) (node (lf 3326257) (lf 7453331375972059414570) (lf 3326257) (lf 3326257)))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 909834882237677636) (lf 92918464454791)) (node (lf 100617059360903) (lf 138553095848026) (lf 100617059360903) (lf 100617059360903)) (node (lf 999912930287337614) (lf 860290894329774122) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982863588) (lf 8707745985290935238668) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7600842263877932630150) (lf 131951059927056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362461201) (lf 8855419045659984740416) (lf 4362461201) (lf 4362461201)) (node (lf 66526426882073) (lf 909834883244310596) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245789) (lf 9002920916466635718676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84628054144109948558278664) (lf 8264961083723387158552) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 136901614297257) (lf 1062972116733624328) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892581) (lf 129755190755408) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 945846088681275428) (lf 3227907) (lf 3227907))) (node (node (lf 221199) (lf 100066832859176) (lf 221199) (lf 221199)) (node (lf 178127595151364) (lf 105013293416468) (lf 178127595151364) (lf 178127595151364)) (node (lf 13429788193594314408036) (lf 765686708812726280) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 882803388868755506) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1089541) (lf 3490127) (lf 891813886658396216) (lf 1089541)) (node (lf 2214830105) (lf 9298239969427482083368) (lf 2214830105) (lf 2214830105)) (node (lf 13289160840) (lf 909817291058266148) (lf 13289160840) (lf 13289160840)) (node (lf 16175194287) (lf 6789068428839538032652) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 6715299469142098378768) (lf 111057654448202) (lf 2885902347)) (node (lf 57727112224777) (lf 9150666020136072118318) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361377491) (lf 1099000916034355242) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 738671708655091732) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 9150566924451595370512) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 9150566962934502342742) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 1098986069003329604) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 7305658340891777351716) (lf 1007711) (lf 1007711))) (node (node (lf 6107144219) (lf 8855193845887406506012) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393259) (lf 909804096918732812) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906676901) (lf 129749620613208) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 7453367402570055188518) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 1062950674377801784) (lf 11074117765)) (node (lf 15100813465) (lf 2064508) (lf 15100813465) (lf 15100813465)) (node (lf 129207314768011) (lf 1098968476817285156) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541484) (lf 738667311682322444) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1206980094371930122) (lf 92368640737296) (lf 1062964968028962898) (lf 1206980094371930122)) (node (lf 1342130966965370923) (lf 119860592590926) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7852417093) (lf 1099000916571226162) (lf 7852417093) (lf 7852417093)) (node (lf 140754200477880) (lf 9002776801278559600660) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 86321931657349) (lf 7084306412609045069848) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 1004379691844468744) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 1062958370959122502) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 828752497295687716) (lf 1958079) (lf 1958079))) (node (node (lf 51131384569877) (lf 9150404801462079504412) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 1098955282677751820) (lf 139100906021021) (lf 139100906021021)) (node (lf 15503777959) (lf 134155384815720) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 91266445148198) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 9002956967253887303740) (lf 13355835527)) (node (lf 15302172804) (lf 138551351017536) (lf 15302172804) (lf 15302172804)) (node (lf 1062970471896088716) (lf 105014501244966) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443662515) (lf 8117396131735627300876) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 131951059927056) (lf 5301723147) (lf 5301723147)) (node (lf 91277957943849737030778894) (lf 9150512902146787754038) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 103367511432038939215052822) (lf 1004413780195098684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 8117414150532183326740) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 138548666662936) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 105012487913480) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095537184) (lf 1062960569982378058) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050849) (lf 8707745998485074772004) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572181645) (lf 102265856147496) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 909808494965243924) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 9002677715489687502856) (lf 7181262891) (lf 7181262891)) (node (lf 3326259) (lf 882798992432857130) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11342520455) (lf 3539321) (lf 107759119499332) (lf 11342520455)) (node (lf 1035923583082487942) (lf 136355548954736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192783) (lf 891817740988891178) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554908754148) (lf 1062926485121794060) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5435957261) (lf 9150404794865009737744) (lf 5435957261) (lf 5435957261)) (node (lf 7583834153) (lf 8043744299713359953998) (lf 7583834153) (lf 7583834153)) (node (lf 66526963769369) (lf 945863680263340100) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224719069) (lf 81370840432660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84122774184073) (lf 8265006119719660945432) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184537) (lf 860268902083624972) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990887) (lf 115455096979538) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 1098968476817227812) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 7084369471799921393704) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 1062972117538930708) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441399517284) (lf 828737105206640648) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227973) (lf 990889780731117618) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 846777890921480248) (lf 155653)) (node (lf 1269911) (lf 8265006128515753967656) (lf 1269911) (lf 1269911)) (node (lf 1468229559387742214) (lf 1004393987374891044) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16980517101) (lf 74772696924168) (lf 16980517101) (lf 16980517101))) (node (node (lf 11342520453) (lf 3506557) (lf 9002956971651933814852) (lf 11342520453)) (node (lf 22542605918217) (lf 123156980039726) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513262256791076880) (lf 1004418177033715754) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 1098955282677694476) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 7896134284241535614992) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369155862459121680) (lf 8265123242996786741326) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 104576584825608357357961290) (lf 990899682979577924) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139104664395965) (lf 9002956945263654748180) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101715094446217) (lf 8855364980474223640600) (lf 101715094446217) (lf 101715094446217)) (node (lf 1116994424628641944) (lf 1004393985764278284) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7852597349) (lf 122609640210514) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 6936804525309719674918) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 990893079265935416) (lf 1409392645)) (node (lf 4362346521) (lf 136351119769646) (lf 4362346521) (lf 4362346521)) (node (lf 50033081278475) (lf 1004418176631062564) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 666609717644263436) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 8855121781696298680336) (lf 120952453791824) (lf 13624254603)) (node (lf 101716168335525) (lf 136351656640566) (lf 101716168335525) (lf 101716168335525)) (node (lf 119861130453138) (lf 909832140035276850) (lf 119861130453138) (lf 119861130453138)) (node (lf 70926621024313) (lf 7231871355800711905300) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14161207443) (lf 9150666003643397701648) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376620322962) (lf 8855446081551400173658) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8389402717) (lf 108864469598278) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 747687705076613156) (lf 2105583) (lf 2105583))) (node (node (lf 14698127515) (lf 131951865233436) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 105012756414476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 120959097700444) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 9002893904764476096550) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3490145) (lf 891816086218522684) (lf 1105927)) (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 15906611403) (lf 860288695038050342) (lf 15906611403) (lf 15906611403)) (node (lf 17181843692) (lf 747674509863337996) (lf 17181843692) (lf 17181843692))) (node (node (lf 10537246859) (lf 8855193839290336739344) (lf 134148204068952) (lf 10537246859)) (node (lf 129205167022219) (lf 123159664394326) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241853461) (lf 122607895183416) (lf 6241853461) (lf 6241853461)) (node (lf 8389615675) (lf 828743700665794580) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 95667712540696) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 860278797419986952) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 122609103142986) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 846766895268331556) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663780156267462668) (lf 8855364982673246896156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198940) (lf 1004393986301149204) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196226605860044900) (lf 6789032397843495747592) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195179) (lf 9003001991155533185062) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3309933) (lf 990895279094595644) (lf 1122313)) (node (lf 10847144912193109426215) (lf 136353267253326) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100949364644900102929465358) (lf 122606687420454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 846753701665669132) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 9150368766067990708240) (lf 11745239183) (lf 11745239183)) (node (lf 855780147877691534) (lf 8043708263219759530048) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553853078) (lf 122608163815484) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 7748515297854340235284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7896026202252887867526) (lf 113259898847256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 122604674023432) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564941984) (lf 122609640030288) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 945846087204864036) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615939732) (lf 131952670539816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197728441) (lf 1004418175557320724) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 738665112659066888) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 1098971775352045610) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 9002857885863061717048) (lf 1106053)) (node (lf 1237135) (lf 8855364989270316662824) (lf 1237135) (lf 1237135)) (node (lf 15503909063) (lf 860290893927120932) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 1098953083654373384) (lf 7584211023) (lf 7584211023))) (node (node (lf 11342651529) (lf 3408255) (lf 9003002007648207601732) (lf 11342651529)) (node (lf 7046766631) (lf 8265006131814288850990) (lf 7046766631) (lf 7046766631)) (node (lf 6107619411) (lf 990896932791222314) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 6125057704176870785044) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170760) (lf 9298086833846011674640) (lf 87970662170760) (lf 87970662170760)) (node (lf 63225878470707) (lf 8855446074954330406990) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 107764958167108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 1098959680724205588) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 828750302635278484) (lf 8855401009271242670104) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064487979) (lf 860290892316508172) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 1099000918718709842) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 828753597881057318) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 945857082723811384) (lf 4630683653)) (node (lf 6510092321) (lf 1572928) (lf 6510092321) (lf 6510092321)) (node (lf 1486246156383641610) (lf 990896932388569124) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 70926084186217) (lf 6936714439023520940044) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624369291) (lf 7600761199080276983824) (lf 1062970465587003472) (lf 13624369291)) (node (lf 828755251310133384) (lf 131953878499386) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241853523) (lf 1004423675128807474) (lf 6241853523) (lf 6241853523)) (node (lf 113643749955257345633878072) (lf 9002758786880050085908) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7748434236364146507923) (lf 6715317487938654404632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 9298240000213807661152) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305051) (lf 122608834773062) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 7231889378995314442276) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 102265050841116) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311931) (lf 1004423672578670604) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927719) (lf 1098999263142862940) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 91265371340838) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 103359999246396) (lf 4765048839)) (node (lf 1315106069458231300) (lf 131953878499386) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 14832672909) (lf 1004410480183771174) (lf 14832672909) (lf 14832672909)) (node (lf 7852679219) (lf 7231889365801174908940) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 100065222246416) (lf 10537246853) (lf 10537246853)) (node (lf 128655344099466) (lf 138553095848026) (lf 128655344099466) (lf 128655344099466)) (node (lf 7852499013) (lf 105015709335608) (lf 7852499013) (lf 7852499013)) (node (lf 16980599003) (lf 8707691946493453205524) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 105563317338136) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 882810539452432392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 111057050468426) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 8707709969688055742500) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572230805) (lf 8265123215508996046876) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 1004400583371014164) (lf 516155) (lf 516155)) (node (lf 13282196226605860028456) (lf 6051198663690790535176) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3211569) (lf 828755795293700138) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 1098981670956892220) (lf 9740061028098481635332)) (node (lf 96218610196615) (lf 136353804124246) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717199) (lf 1099000915765919782) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389599349) (lf 7453367388276404027404) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222791) (lf 117657408552976) (lf 11745222791) (lf 11745222791)) (node (lf 4362461225) (lf 8043744292016778559552) (lf 4362461225) (lf 4362461225)) (node (lf 5973401625) (lf 891820484734795844) (lf 5973401625) (lf 5973401625)) (node (lf 114852565098911132447113276) (lf 8707745989688981749780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 48929945329673) (lf 136349643374616) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 122604674154504) (lf 106115288719513) (lf 106115288719513)) (node (lf 876647) (lf 122610311200848) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 1062939679261327396) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 7084333443002902364200) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 990896931314827284) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15772246187) (lf 747672311913824264) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 1062942977796407338) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 8117450199120411656248) (lf 1204359)) (node (lf 1826959) (lf 8855446054063609479208) (lf 1826959) (lf 1826959)) (node (lf 1622212) (lf 891817740586237988) (lf 1622212) (lf 1622212)) (node (lf 16175194347) (lf 1062924286098735112) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812045835) (lf 83572547584016) (lf 108858631192646) (lf 1812045835)) (node (lf 2751766537) (lf 8855401021365870575662) (lf 2751766537) (lf 2751766537)) (node (lf 63228026216531) (lf 1062954526829281322) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 7231862348601457147924) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 9150548910053085855760) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 9298239990318203011150) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 1062957271447494724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 6789149506826970382372) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 9150666008041444212760) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 891817738975625228) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 6980100184) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 846767994779959334) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 1062950674377670712) (lf 11074084997)) (node (lf 15100813469) (lf 1835104) (lf 15100813469) (lf 15100813469)) (node (lf 13893197963) (lf 122606553202724) (lf 13893197963) (lf 13893197963)) (node (lf 7584194641) (lf 7748371178268217606156) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887580933094851559428) (lf 9150287701274697891856) (lf 990907372917162066) (lf 9887580933094851559428)) (node (lf 101166412513416) (lf 131954281152576) (lf 101166412513416) (lf 101166412513416)) (node (lf 6241804357) (lf 1062972119552196658) (lf 6241804357) (lf 6241804357)) (node (lf 1153058410315284664) (lf 765693306419363860) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946361877) (lf 92369177608216) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730989123407855654) (lf 122608834625599) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853149) (lf 108864469794886) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 8707628904894762926116) (lf 2023647) (lf 2023647))) (node (node (lf 33537319477269) (lf 123155772080156) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423205656064114716) (lf 1062926485121916940) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040911015) (lf 129757338239080) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 1098969576328790054) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 1098981670956695612) (lf 11208302727)) (node (lf 15302197413) (lf 123158187999296) (lf 15302197413) (lf 15302197413)) (node (lf 120959836651660) (lf 122606687223846) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577896691) (lf 6936804511016068513804) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 117657408552976) (lf 3154255887) (lf 3154255887)) (node (lf 7449468967) (lf 7600923349557583544374) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 882810542942093372) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 7453331363877431509012) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 123155503644696) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558569) (lf 1004411577682149384) (lf 35737953558569) (lf 35737953558569)) (node (lf 70925010280529) (lf 111063493050442) (lf 70925010280529) (lf 70925010280529)) (node (lf 8657838145) (lf 7748515306650433257508) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682645) (lf 95668786282536) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 1004410478975811604) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 666607517547266056) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 7453367404769078444074) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9731907719) (lf 3449251) (lf 909834882774548548) (lf 9731907719)) (node (lf 127005875364007) (lf 131956428636256) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998050958) (lf 882798990016897066) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863588) (lf 76971720179724) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 138548129792016) (lf 1187857) (lf 1187857)) (node (lf 7583834159) (lf 8855446067257749012544) (lf 7583834159) (lf 7583834159)) (node (lf 8120967257) (lf 1004413780731969604) (lf 8120967257) (lf 8120967257)) (node (lf 139105067245757) (lf 945837291111841812) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210772) (lf 9150404799263056248856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136901614297241) (lf 1098983321566609416) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925349) (lf 129757338239056) (lf 1925349) (lf 1925349)) (node (lf 3252619) (lf 990882084149723172) (lf 3252619) (lf 3252619))) (node (node (lf 778267) (lf 102265856147496) (lf 778267) (lf 778267)) (node (lf 1876165) (lf 81370840555540) (lf 1876165) (lf 1876165)) (node (lf 13429788193594314408036) (lf 801715505831755784) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 97862441107506) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 872488965) (lf 3539279) (lf 891813887195267128) (lf 872488965)) (node (lf 2214830097) (lf 1425454) (lf 2214830097) (lf 2214830097)) (node (lf 1622152) (lf 1004413778584485924) (lf 1622152) (lf 1622152)) (node (lf 16040943823) (lf 6936642381429482881036) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 7084234350616960499728) (lf 115454627168336) (lf 5033517067)) (node (lf 3825541129) (lf 102266795671606) (lf 3825541129) (lf 3825541129)) (node (lf 120410953375891) (lf 882810542271004722) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621122665) (lf 738671709728833556) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 9298140877041540218896) (lf 10403094675) (lf 10403094675)) (node (lf 102266796662930) (lf 9298140915524447191126) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555816989) (lf 1099000917779185732) (lf 53332555816989) (lf 53332555816989)) (node (lf 974943) (lf 747687703466000420) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 1277980) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 1004413776973873164) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 129757338239064) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 882796791798988838) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 9003074058645175894072) (lf 11074183301)) (node (lf 12953329809) (lf 105565330604086) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173398212746) (lf 1099000915631702052) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140753663541484) (lf 8707601870102859120652) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1206980094170578948) (lf 7084306408210998558736) (lf 120953259130968) (lf 1206980094170578948)) (node (lf 1342130966160039946) (lf 123159127523406) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 5570600981) (lf 882810542673657912) (lf 5570600981) (lf 5570600981)) (node (lf 140754200461496) (lf 6936804515414115024916) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 702645114753925252) (lf 7600815246673852039192) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957911) (lf 860268901815189512) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 1062972120894373958) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1827007) (lf 828752498369429540) (lf 1827007) (lf 1827007))) (node (node (lf 51131384569869) (lf 7600923335263932383260) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 1099000914021089292) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108016365720617126) (lf 1099008059235991647) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211559) (lf 1062940778773020710) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 990895278289256508) (lf 11208417415)) (node (lf 1368103) (lf 117661569302606) (lf 1368103) (lf 1368103)) (node (lf 129757137633420) (lf 122606687289382) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577880275) (lf 9002839847275296391180) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 136349106503696) (lf 5301723143) (lf 5301723143)) (node (lf 96218744414351) (lf 8265123229802647207990) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 105015977639996) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558125) (lf 846758100785922068) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642899) (lf 7084333434206809341976) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 122604673957896) (lf 66524279136297) (lf 66524279136297)) (node (lf 106390194929471084095471648) (lf 1062972121162809418) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050817) (lf 891802891542118436) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730837) (lf 105564391079976) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362575929) (lf 1004413777510744084) (lf 4362575929) (lf 4362575929)) (node (lf 16040960235) (lf 6125057697579801018376) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 8707746001783609655338) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 1062957271447371844) (lf 92918464454789)) (node (lf 1035927981128999046) (lf 138554572243056) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 53331750412305) (lf 1004411579963850794) (lf 53331750412305) (lf 53331750412305)) (node (lf 138555110105316) (lf 1098955282677628940) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5435957257) (lf 7600923328666862616592) (lf 5435957257) (lf 5435957257)) (node (lf 7583637521) (lf 8265105228598277226574) (lf 7583637521) (lf 7583637521)) (node (lf 12691900407449987498008) (lf 1004418178778546244) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141304224719037) (lf 1062930883168305172) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101715094462613) (lf 8855301930079440338968) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614182553) (lf 1004384090159480844) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990891) (lf 122609640079442) (lf 1990891) (lf 1990891)) (node (lf 3457287) (lf 990882084955062308) (lf 3457287) (lf 3457287))) (node (node (lf 1319063) (lf 7600878305864728363048) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 1098983322371915796) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441600868452) (lf 846751502105542664) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293509) (lf 1062947375842918450) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 8117414170323392626744) (lf 90119)) (node (lf 1269903) (lf 8855301938875533361192) (lf 1269903) (lf 1269903)) (node (lf 14430101703) (lf 860280998322323492) (lf 14430101703) (lf 14430101703)) (node (lf 16980484325) (lf 990866690986868744) (lf 16980484325) (lf 16980484325))) (node (node (lf 92919001391241) (lf 3539325) (lf 990899676335767620) (lf 92919001391241)) (node (lf 57727112241189) (lf 131953073193006) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513271052884099088) (lf 105014769680426) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130803) (lf 990868890815528972) (lf 16712130803) (lf 16712130803))) (node (node (lf 720655664502898824) (lf 8043708236831480463376) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1369155863667081232) (lf 8855419053356566134862) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 104576584825608357357961242) (lf 990899676537126980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 990873288056700948) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101715631349897) (lf 9150512885654113337368) (lf 101715631349897) (lf 101715631349897)) (node (lf 9150449853405433495704) (lf 860280996711710732) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7047258181) (lf 1062972121699680338) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 7231952430489609371686) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 101162049732664) (lf 2483134469)) (node (lf 6509830169) (lf 138550143057966) (lf 6509830169) (lf 6509830169)) (node (lf 58829174300683) (lf 105014367027236) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855513644349823500462) (lf 8707529812508821061644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 9150269686876188377104) (lf 6980042832) (lf 11476787339)) (node (lf 92919941079177) (lf 138550679928886) (lf 92919941079177) (lf 92919941079177)) (node (lf 133055269986450) (lf 105015306485810) (lf 133055269986450) (lf 133055269986450)) (node (lf 66527500640313) (lf 747678907909849108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013756563) (lf 9298239956233342550032) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9150593986731289870426) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 122608834707526) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 8707610890496253411364) (lf 2105567) (lf 2105567))) (node (node (lf 12550627475) (lf 136349911810076) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 76972190007308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 122610311299164) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 891803991053746214) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 8707755018878469062716) (lf 1006706695)) (node (lf 160531382312964) (lf 136351656640566) (lf 160531382312964) (lf 160531382312964)) (node (lf 14832722061) (lf 1004403883113906214) (lf 14832722061) (lf 14832722061)) (node (lf 1990771) (lf 747674510937079820) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 9150341744470226436112) (lf 1062970465587101788) (lf 86321394720901)) (node (lf 102266259726474) (lf 131955757547606) (lf 102266259726474) (lf 102266259726474)) (node (lf 7852466245) (lf 1004418177973239864) (lf 7852466245) (lf 7852466245)) (node (lf 8255135803) (lf 828743701202665492) (lf 8255135803) (lf 8255135803))) (node (node (lf 85772108734596) (lf 1245208) (lf 85772108734596) (lf 85772108734596)) (node (lf 135801968418983) (lf 1004393985495842824) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 945866978798223434) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 846766895805202468) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736230924) (lf 9150512887853136592924) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551351550108) (lf 860280997248581652) (lf 138551351550108) (lf 138551351550108)) (node (lf 13282160193960349040680) (lf 6936606350433440595976) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3244331) (lf 1062940778773151782) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3342701) (lf 8707854098070271393852) (lf 22541666230281)) (node (lf 10847144907794660253702) (lf 138552290541646) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100949364644900102929432590) (lf 1062954526560845862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 846753702739410956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 100065222246416) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260774) (lf 8265069192104676802624) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 1062972120223285308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 882786896731209748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 990866691188293640) (lf 66524279021593) (lf 66524279021593)) (node (lf 140752589668512) (lf 12818514000) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952513) (lf 90165859713060) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615939724) (lf 136350717116456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194305118368) (lf 105013293285396) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943787) (lf 6936723444023752441864) (lf 16040943787) (lf 16040943787)) (node (lf 3277117) (lf 990885382684606506) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 882806687403638840) (lf 1138821)) (node (lf 1564823) (lf 8265105207707556298792) (lf 1564823) (lf 1564823)) (node (lf 14430036103) (lf 882810541331480612) (lf 14430036103) (lf 14430036103)) (node (lf 7584210991) (lf 990866690986934280) (lf 7584210991) (lf 7584210991))) (node (node (lf 6198790635083801870468) (lf 3473791) (lf 1062957271447568452) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 8855301942174068244526) (lf 57728185999399) (lf 57728185999399)) (node (lf 7718232147) (lf 1004423674591936554) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 6272631656766815633428) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662154376) (lf 8043744265628499492880) (lf 87970662154376) (lf 87970662154376)) (node (lf 1378133375436873746) (lf 9150593980134220103758) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8191345281055680184474) (lf 107759119622212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513899808129212) (lf 1062930883168501780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 828746454143238280) (lf 9150548914451132366872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 67624059232307) (lf 882810539720867852) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315693605) (lf 120959097602136) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 8707691956389057855526) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 9002956965054864048184) (lf 4630814725)) (node (lf 10805813401) (lf 1687630) (lf 10805813401) (lf 10805813401)) (node (lf 1486246157188947978) (lf 990882084351082532) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 62129722695761) (lf 7231862344203410636812) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624500363) (lf 8043483056850111528976) (lf 1098999263142838352) (lf 13624500363)) (node (lf 101166412513444) (lf 138550948364346) (lf 101166412513444) (lf 101166412513444)) (node (lf 5973368901) (lf 105015306682418) (lf 5973368901) (lf 5973368901)) (node (lf 136905775554745) (lf 6789167512429386874900) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 7084252369413516525592) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 122605479125012) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103322218715) (lf 990900782491205702) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 765702101975515172) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 105563585773596) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 105012756545548) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 1099000919389798492) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 990883183661285414) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79187223900077411688054791) (lf 3228003) (lf 990895278289190972) (lf 79187223900077411688054791)) (node (lf 160535408844804) (lf 113262583201856) (lf 160535408844804) (lf 160535408844804)) (node (lf 15906414733) (lf 1004411579695415334) (lf 15906414733) (lf 15906414733)) (node (lf 7986896947) (lf 765688907835981836) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 102264245534736) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053944579064422538) (lf 131956428636256) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241689621) (lf 1062954527768805432) (lf 6241689621) (lf 6241689621)) (node (lf 16980598971) (lf 9002839851673342902292) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 113259898847256) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 882780300131205128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 122609103208522) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 9002857874867945439268) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914386186381) (lf 9298140883638609985564) (lf 103914386186381) (lf 103914386186381)) (node (lf 516151) (lf 860290892853379092) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 6124985639985762959368) (lf 1925227) (lf 1925227)) (node (lf 3244337) (lf 828755795830571050) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061028098951421958) (lf 3252619) (lf 9003074060844199149628) (lf 9740061028098951421958)) (node (lf 127005338443943) (lf 131956025983066) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532684431) (lf 860285396771553322) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028083) (lf 882782498147827724) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706439) (lf 119856431841296) (lf 13892706439) (lf 13892706439)) (node (lf 3154452497) (lf 8265105220901695832128) (lf 3154452497) (lf 3154452497)) (node (lf 66526963769431) (lf 1004411581708681284) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792886373586534460) (lf 9002893894868871446548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48932092846101) (lf 7084369463003828371480) (lf 48932092846101) (lf 48932092846101)) (node (lf 136902151184567) (lf 1062954524547579912) (lf 136902151184567) (lf 136902151184567)) (node (lf 942187) (lf 12818645072) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 1098968476817162276) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 8264925063722461151272) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 990873288258060308) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224444023324234301610) (lf 8707610875103090622472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 828760193877082162) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 8707746009480191049784) (lf 1204363)) (node (lf 8191210140627507527822) (lf 9150593959243499175976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13289160840) (lf 1004411579561197604) (lf 13289160840) (lf 13289160840)) (node (lf 16175194343) (lf 1098953083654569992) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 6420151563962208682000) (lf 111056580640842) (lf 2885787659)) (node (lf 7046766629) (lf 8265123225404600696878) (lf 7046766629) (lf 7046766629)) (node (lf 63228026183699) (lf 1062972119015325738) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577650871) (lf 738671708118220820) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 8265123208911926280208) (lf 5570207763) (lf 5570207763)) (node (lf 133603213631667) (lf 8265123247394833252438) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 1062972120760156228) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 6936723459416915230756) (lf 1056863) (lf 1056863))) (node (node (lf 1946378251) (lf 92369446043676) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648923) (lf 1004411577950584844) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443613413) (lf 14966128728) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 846767995316830246) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 1098979471933505592) (lf 13221568645)) (node (lf 10805780625) (lf 1966192) (lf 10805780625) (lf 10805780625)) (node (lf 15772377291) (lf 1062954526426628132) (lf 15772377291) (lf 15772377291)) (node (lf 7584161873) (lf 738667310608580620) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887580933094851559428) (lf 92368640737296) (lf 1098993765584666706) (lf 9887580933094851559428)) (node (lf 101166412497032) (lf 136352327729216) (lf 101166412497032) (lf 101166412497032)) (node (lf 7852499027) (lf 1098983324385181746) (lf 7852499027) (lf 7852499027)) (node (lf 1153058410315284664) (lf 765693307493105684) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182728842672787832836) (lf 92369177608216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 12818571352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 122608834904134) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 801730898994544676) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 131951865233436) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 1062972117002059788) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781959) (lf 134153237332072) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 8707809049979369701414) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 945859281747066940) (lf 13355786375)) (node (lf 125355601207428) (lf 131954281152576) (lf 125355601207428) (lf 125355601207428)) (node (lf 129755929673868) (lf 945860936248999974) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846332147) (lf 828739302619283468) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 119856431841296) (lf 5301739535) (lf 5301739535)) (node (lf 25841409253391) (lf 8265006136212335362102) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 882808887433527356) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 846758099175309332) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282175639) (lf 131951596797976) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 909832137216704520) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095537232) (lf 122609103339594) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050873) (lf 882795692824231972) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914654638221) (lf 1376296) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 1004411578487455764) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 666607518621007880) (lf 7315742763) (lf 7315742763)) (node (lf 3195187) (lf 882798990822244394) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92919001325703) (lf 3473785) (lf 945863679390908484) (lf 92919001325703)) (node (lf 819750800968704134) (lf 136354475212896) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1071978770998018190) (lf 882810541734133802) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138555110105330) (lf 990868890010124300) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1140957193) (lf 7084369458605781860368) (lf 1140957193) (lf 1140957193)) (node (lf 7583686673) (lf 9150593972437638709312) (lf 7583686673) (lf 7583686673)) (node (lf 6510288921) (lf 107764957970500) (lf 6510288921) (lf 6510288921)) (node (lf 139105067180221) (lf 81369766690836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107210760) (lf 7600923333064909127704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115288604825) (lf 1098953083654496264) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990885) (lf 134155384815696) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 90166933520420) (lf 3293443) (lf 3293443))) (node (node (lf 778263) (lf 105564391079976) (lf 778263) (lf 778263)) (node (lf 1613957) (lf 122605479460884) (lf 1613957) (lf 1613957)) (node (lf 1639371844329750628) (lf 828737103596027912) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178821) (lf 97863514849330) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1409359877) (lf 3178833) (lf 909828285704781880) (lf 1409359877)) (node (lf 4362346525) (lf 105564793733166) (lf 4362346525) (lf 4362346525)) (node (lf 1605768) (lf 105014366961700) (lf 1605768) (lf 1605768)) (node (lf 16040943791) (lf 7231790286609372577804) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 7600743184681767469072) (lf 990907372917112912) (lf 9597722763)) (node (lf 7046897705) (lf 105565330604086) (lf 7046897705) (lf 7046897705)) (node (lf 133605092909203) (lf 1004410480989077554) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077785) (lf 9002749779680795328532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013707411) (lf 8855446040869469945872) (lf 12013707411) (lf 12013707411)) (node (lf 133053390700723) (lf 8855446079352376918102) (lf 133053390700723) (lf 133053390700723)) (node (lf 8389369947) (lf 909835989198389318) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 7748380198661611896868) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361555) (lf 105563585773596) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 105012756348940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547813) (lf 134153237332056) (lf 16443547813) (lf 16443547813)) (node (lf 3490073) (lf 882796792335859750) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 882808886426894396) (lf 13221666949)) (node (lf 15100813457) (lf 113261912113206) (lf 15100813457) (lf 15100813457)) (node (lf 14832722117) (lf 860280998456541222) (lf 14832722117) (lf 14832722117)) (node (lf 16175186156) (lf 9002749775282748817420) (lf 16175186156) (lf 16175186156))) (node (node (lf 1206980094371930116) (lf 7600815242275805528080) (lf 1062970465587003480) (lf 1206980094371930116)) (node (lf 1342130966965346314) (lf 131955220676686) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 7852417045) (lf 1004410481391730744) (lf 7852417045) (lf 7852417045)) (node (lf 8389615731) (lf 7231952420594004721684) (lf 8389615731) (lf 8389615731))) (node (node (lf 702645114753925252) (lf 8264898033328603856920) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802102669491) (lf 1004384089891045384) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 1098987168514957382) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 8707691955289546227748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127537679366701088780) (lf 7896134290838605381660) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 105565801365660) (lf 860277698713649172) (lf 105565801365660) (lf 105565801365660)) (node (lf 66528037642343) (lf 1099008066416705644) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 1098969576328855590) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 103361073053756) (lf 13355901063)) (node (lf 30239724216359) (lf 119860592590926) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 990896932522786854) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 7231970430594467725324) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 138548129792016) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 9150593966940080570422) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951430) (lf 990896933999181884) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366109) (lf 8707709960891962720276) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 8855220865286147522584) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 1004418174752014344) (lf 66524279136281) (lf 66524279136281)) (node (lf 106390194929471083827036192) (lf 1098989367538212938) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249018097) (lf 891802892078989348) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730829) (lf 113260972589096) (lf 121508719730829) (lf 121508719730829)) (node (lf 8657575993) (lf 105013293219860) (lf 8657575993) (lf 8657575993)) (node (lf 16846266603) (lf 6789140484234552836104) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 93464394596394) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731907717) (lf 3219847) (lf 1098986069003206724) (lf 9731907717)) (node (lf 1035927981531652230) (lf 100067235512366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62127843434513) (lf 909832139498405930) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 990868890010189836) (lf 2023543) (lf 2023543))) (node (node (lf 82209907356971112272592904) (lf 8265006115321614434320) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7583834129) (lf 8855401038958056620110) (lf 7583834129) (lf 7583834129)) (node (lf 1794139) (lf 107764958036036) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 1098959680724140052) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101715094462601) (lf 9150449835259330035736) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495894168) (lf 860277698176778252) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 133056612319460) (lf 990907373118521426) (lf 133056612319460) (lf 133056612319460)) (node (lf 3178761) (lf 1062939679261524004) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 8264961092519480180776) (lf 1319055) (lf 1319055)) (node (lf 56630687883271) (lf 1098959680724262932) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175177963) (lf 9002857859474782650376) (lf 16175177963) (lf 16175177963)) (node (lf 3342661) (lf 7305757431078695960632) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15bc04880170b0215dc88187f70ede202c21784ff09511de62bb84bb22a5168e2d190350b02456481b81d70b32404c88187fd0ef21edc2cd8f3b0f76455a2d1c1d722b240dc2c085a31e76168480991030ff61dd44008863203e02bc7e791458bae451a881c3f30052396405091449003168c79d90230c5e20043b791029003075c007858110aa2002881d159206e17540eb85a31e76024400b8577101610bc27f84a90b42440c80945a38be245642c082450b46215c2ea84132046407431785a90bee44b62b88fef90be21f4425485783ae407c0528e59015e3f3c2eb85f122b209142d18581229645343d941d790ae3cec14b88571e76075c763802b22b240dc2c0824d0f661dd4431912d2026166481a84d122ed1f0e2268e588ee303ec81141d790ae3cec8ac90370ee244b48098599206a00dc00c811f1fde0444326858122f609243d7876f0faa0c4c1c58311064e212c3e185750ae6332466582cd1f9e175c1c68571200a16ac0eb8f8b1cb209fc04b82d1057945ee42b9179852e3cea8bbd031087e408c80f91758c5e45ce2ea85f6a25b456481b912d0066134c763512d8ee2456481b912d003145c63fe87790f6e455a42bc771006a215c00c512d89a644b28b2c5d70bed215e2d0901322b240dc42b912d9d8e0484881c4bb205943fe01a825290af1684809915909a640da400c25305020a9c2e385ab1f15075e0eb81d9225204040674771801a005440087bb206a1dc480288570b42404c014802d1cb23b1c0ec80cf00e6094a42bc8010f7640d43b890050aea33246658f3b004e396487f8fcf10ae0b3287fc8011e7601547c582870f7640d402b901d0b52011416987c522251eee2cd85991e7600bc809477180aa3e2c146858122b240dc02280551f16015c80e85a9002a20043b88fcf0bae1b843dd876f21fd1eee2eb80030aee1eec3e187d504d20afc881832707160c947f74771900201547c58581225a3cec143802f2026166481a8771049144b640080551f16014c028800d22b240dc2ba8cc9199616842cd9013206a00a40168e591d8e0b2c168912d22c7033c0e481d1042d44b607a828d2259215e0298051001a075c1cc8216900345947e7880100aa3e2c8b1901310ae3cec02b901d0b520114006858107e61fdc3b787bb0aea0b2c168826722df0a041295165900201547c591632026215c79d859b206a175c8ac90370b02459480286e122db0fcc2fd916b8ff645a64378862a2cb200402a8f8b22c6404c42b8f3b0b3640d42eb858122ca396404b83f30fee1dbc3e1916785a60af28b2c05300a200346648ccb03ae085c0e78075019d075e0eb8103019d215e02a8f8b0b02215a8b1c5810b423cec42bc2870499200602b901d008a0054400901310ae45862d08f3a90af011402b901d0f5e1dbc3dd80551f1616a4143826710ae0b4c7e748018f5e1dbc40085a922b240dc2bb840509aa12ec253902c90af015c80e85a900aa3e2c3d7876f0f760114143826705a215d4165477180aa3e2c14385810f621dc442b8057203a457e2d4915d8c62171a8acc5810b3e167479d9013005e45648adc7b70ef21ff41f951598b3e3cec2ce9013005e16048abc2970495455634b81630699454e81691518a1212a28a7c80b10fa1fda8a6c77510c6451a8a5c5a11e764526013824ea28f18c42fb514589a63b1c00b800f1992332c1f984cd0052008c8188e591bf2076c04f813f02f706040bd8216a287164c12751418d2e058c271513f844207e42ad87a7111620f289ec7b50f2f21a43cb513b837202fa89cc14d0d0205dc35591378f3e211c43c513583fe07f41758733069d44ce30d82eaa2630f3c0a5868306721aac3ee888b10e1051e36685108283051c0088140a25f028c06745fd8a92159a0b2c1c903a205922fcc5fd0ad617e2322d129042e05f409e463f8c7e1c94322512d8c62160c37083050f9a1f3c3b8877510c221642fa912b8ada171a894c11d0236085a893c2a504a5449631284748e270f641744165842e43bc02e811b21e20592388c7110e421c4a0b2d0f302c9448e0019100a243153c23a48079076201a87dd0fb0f85447e43e880aa23b1dbc400511b800244662d58266a2070014881511790fa1f0a88ac8031019444e00191118bae0af2887c6e10bf544360ac8216a217175c2ea8fd4a2130004883c5a9080544163b88856a2070e34326831290071dc440151018baa10b287fc85f0bf543f640590fb90fa217a3e2c7c504cd1ef643f87bca1f316842cd908e85cb0f6417248138ef2204a3e2c7bd10fe1f123ecc87d0f751f1e3ec886f0f8d43de0908144a1eb210c3cac86d0f2943ce0ae8161003143c60af815b003143be0aa815300310fb61e983eca1db018413e50eb8a9610c423a467d876e08cc1f6407d823e0c82039c07300fa006233bc67d0aee19da4c7c4f709ea13a44c750e98c6e18d481d50e7823e439632d8320a1c707f410281e6a1c308bc0ab8190a1bf068486a50dd83fe081c0f350db86760e0a86cc57b062e09fa86bc7290e42068c1d150d5823e0062869c6350c6e41aa868c05900ba085a472c2f505fe2392867d0cf09ea13ac58b50cf964e13a458d4dcd807205126e1c4af09823c0a6e0cdc31b8200740108e189b83370c6e680271b81370e00f80250056370a866c07b010a0062865c22d07c1) (ReplayFast.packedGroup 6 0x1ddc00547738ee6002a3b6c76d0015141e2a1850689b3151426c44db8a8a136a234c54708d1118e2a3846288cf151c233455b8a82156a2abc5410aad15662a085589b8713246e15213845a484a905c2a72415480e1ea9202828f152c0a345678a92159a8fac2a723e9476e1e991da87df09041f751bf8a9a46fa8efc3d523bd46162dd9184a33b08ac8ce51b98bb646e28d2c23d23494636332918ca477163c8a4513387b244ca893c03d224d0b9e1ec82e688f3153c23c450d8a961432239c54f08e511c62a7847088ef153c23b434b87ae0d2a1a7c3d7069d0d461eb8350874f0f541d343a187aa0e821cfc3d5073d139e2a684e689cb153427244e38a9a138a1a4c3d706910d361eb834c8cfb0f5433e44df8a9a137a270c54d09c10fa61e983e887d70f4c1f543e787a60f9a28ac54b0a2914462a585108a1f152c28745138a96144a2b1c5490ac515862a485608acb15242b2521586ea485291cc59b230548de2cf8258a34708cc8d151418a9a45028aac3d722a948d630d8642a467043402c827aa46305d4917c8410f3b21d43ce42e984ee09f42da82e8a45b061420f522b8af619d23efc8750fbd48a60729227846e0432912c1a303c1488e13b8279001a4822910c23307d9487e11c83eca43b016490b827aa4371cfc1718216a43301842dd8410a42f03b40748018a42b0f5c34681570699484e2a087550ab5481e3aa84f70a4e04d449d917d240d484690884b10996131c7725211a42212fc25d8ee6a4233c042699080a41f483c7cf84d31d4d483e26584c71d4948361ec80e52265482e01a91e7241315cc12b5207843e0eac0cc81c0a40b1d3427a852712760884424c84903821e963fa87a48d8f22dc17f89e4833b0674363848d0a0d480e36783a08abf15042af4a0f89ea13ac50752019d4e3e5c0db8e4495e713e427a84eb131527ee30b86150afd25be420887390ea21ca49dc5410442149c2ad493992de27ec49d8359127127ee1b2835f13f525be1b3835d06c625ba578caf1091a2bca8ffc0550066023a8d7c5a1235d2806777908b096642124baca0112e947f62a68693081a13928fdc54d21da479c34984e4a3f308ec0c651f78bda15fa1d1c3d5074547d601a8055011d2b6625484a302ba1392500cad906c20d5c5004ad994120d6c56c497592ea250c1aa897ea19f263c867848d164147ce09084a8a3e3478c8f351ef806604fc8f6c015011d47ae2598c2aa3d330c461284ad1855479e02a827ca3cb152c2a684a2a3c716e42da873ea3c308bc0c44a9185ee2a428eec121094d41668ee9058a3bf1b3c1d15059a0b212cc82e51dd898a12e40dd9056a3b71d741f551d990b61e1e41d87869c973e940148e4a874b0f541d251d787aa1b3c1d251d58346079a8e9c5ed015e0b32175c3d905d547461e9823307cd473e2cf825aa39b161c2e442b9812e0ae28e5c8b9117a0bd446251c985ce471e3118dc58c3e15fa55bc097057d159e3b2856687df1da41f74aa581f603f46e2496192c225b64b68a9f06ca2a924b6c35706be2ada4b0c96d12c20d644b151c5807a04f28e1c72b0e421aea6f7cdef051a38528e0c7450dd146fe0ac84e2a37b0f5432b865b074d46ee0fd8205031546e604e82be8ffb20ec3fe51b783f608140c851b58076094a8d9c03b04b546c63828676a35f010412b50ed8b7643b28d6c4f50ab546ae3b48564a3531d7438751a78ed209041f651a581ca042a8d1c3bd23431d741f6519f8e920f828cec5410ea212042ae519b8b1a0fca8ccc0970b45443e2c5910ea32f1b2c3ab873ea32b153c2a68410a32708fc8ac51918ed2463a3eac09d0579043e43e87d48213043c0ff810884b300f412c48e185e20bec470518f8a9209042b3419381ce041a0c7c18f03fa064a8c6c12b09550cde1e7833680d3008c1f9806923171af43fc518980460fca8c3c05b01e210428c2c33b21d9460e01d8256a30315348798019033e085a3e5c88b0f9545fe1008213020d06fe2a0855d037e45f641f87a191061e828bdc159032145de27d91308d971b2c364857ea2c308f48acc0e50219454e1e9876306de0fba8a6c3d307dd44962a780f1224911d6175847500c210428a5c7f1108b211c4225103847a043281bc03922520062816c15704720db40c84fef8cca04ac190486381ca08f408241eb8caa15fc344867883d307a40fd81ea900315c47f785fa8f87162412647818b6201342024779849601ac3bac7b10d7b21fc3c041d7a066075c6fc86bd1e760a6c8168779203e16044008599206a175412587b30eea218c3e186310be91f0e0eb8df90d7a3cec14d902d0b0220042cc903504961ecc3ba878f0ef2407c8ac90370dbe40c43e1809921fb03dc05c46bd83ae168420f46b98d7a1c8c35c502d804600848b0901290af1d64384477983ae37e48ac90370b021de480985a10b323cec81a829b087e40c481186df0c5e092c2fc880ba2d21eca400c1d7083d1e66416888b0f311de68ac903709a6133425d8ec7206240b409087788f770a6c125476f8dbe17ea2d1c01d01f202e20ebc76f202616842cc8f3b206a215c0eb876f2026166481a9159206e168c325902d0ade024400b85810aee12a481184ff0c5e10bc87e85f68edf456481b876f099a40c23b7d159206e075c00b876f0ef2407a3b7c1d722b240dc2d1864b205a)) (q (ReplayFast.packedGroup 6 0x37ee1bc8dfaa7070bac94f87250cf94e061d78a4ca6ff14a40e1537d829a1a0426c537b8f721eaa9bcc47b129d37ee3b1914c9bbf377c15082951e79377e6fd82971bbd40de0519036a6ef08840cd851d24b7496c2ad536b86be4daa9bac35f02961a0c19c503da07a40ec35190c8a07b1a7c353903ca6e706ec0de8e22a6e3058c27352a5844e4a929b7c6810d514db60a5814d14814dae0a59368825304a40928216a3ab079c8ea81a105994da63a6822709f64a929b3c3d50346085a9b2c1a307494d8e3908642961f032c084490b92162cac492847d1625242e485848108fe2c3a485c92108f6242a9b0c62501e211da994c15126514d7e007825aa6bb031421a8454a6b7104c15b535983a644a29abc0a326a94c2698483f2a6ab178c16553538596029c051810aa6a3068c8ef534f8cb619e29a6c0ed04e60baa9a5c031019d47262a084f1029a47242af53498b2e19d29a3c04904d14cae312932aa68b17ac16653438d861baa9a0c72b0d221a5c8ee85108693056c1a4533f85ca0b04878533d862a485a99dc4652673206442153338a4a089c9995243823e0c728e0c16309c9467629286c52382490c8ce533782b2139299ac2fd13cd4cce27b93318ab6490c37447e3866e1f8c429532f85d609b41398384a65b485c175532b81e20baa994c685066d4c9e89291d324914c9621c81ad0a254c8e00a813ca64310c43908725263f144c103912095c31b143618ae0a63b0dac8a687230e4a4c3a98dc58707e54c6601c912ea62f221c37453158072033a989c2070a254c46882884aa61f09ac175820d069d49260789248a61b02e43c987fea6171ffc1f953098b924c1e88287f8a60b0194981c25d05694bfe0f490dd03ce4bfc08353018196064a97fc03300ea4b6a97ec40708ed4bee01991ab00314be62038470a5ef46ac04752f5840e0432979c40b08e505e611084f7026a05e449d52f182ae0632977c61b25db1d6432152eb8aea15f433c52e98b3e0952973c03525cb166c12d52e3a1de43c41c252e1906e20fa96fc82d107a157a96ec273062a00628c0c0c1018e460296dc19f0342006296cc1a7042d468611e91a0a5af157c0bcd22f02f14b562ce8678a5a71c8c395870ea5a31e4c43352cf8d1e1cfa966c61308c94b2e32f873ea59308cc8ea52c7807a473a962c03d04b54b0e2e492c1a20a1ec295fc7f1257b21142af52bb90261ea295cc5eb059d4ade32a8678a56b06641d581c2a56714a43a3855ca43f1d7490f52b18bc60b22886c54d22194abe3b38642a55b1d9491e47ed90d21fb2955c13b02720062427c81b109d4aa63b482350aca077c8d252a781964a12936c1a524d94a962af922f02ed4a8e8828860a543019412e82b0a53f0b94175861f05994a76302863ea5371ee43ff5299841a0622939c75b24e5493e1f0924f02ed4a5e878834ea52b1b5c28a529384720ddc8a6529181164a0a947c08b22c14a36342815109b54a2e043823702094a260ab834ca50f038c08648878f4a221a942c08b02114a0e073810ca50307fc106818aa4ff055c1a7527d8112489a93dc05504f549e616583a6a4ef042493ac44d083d49ce11f9250a4e3166c12a526f834a144a3f4c7e9110949b62188512a4d748ec40585faa4d310c4892526781ce4996065810aa4c706bc36b8512a4c304d40e0525f81ca1c4a92ec03504ad496e8be81c2a4b303949255257a296157292ac6cd0a25494e11f8564a4a314dc2b2524f8f3e1fc2926c19b0d86141e2468506a497186c38952498c4a1c4a923c6c30a0d21464348850a48b08340c8524390d220fa920d1af083d0fbe1e983eea47f08ec2fe523d846a17f290dc057082947263bd883ca35b104420c51ab80a2014c10b519f847245328bbc1f9109d458e30c8476a27f004c047513b880e139289cc6190c8544d6294855aa263186c17350cf8256199419150cb801a00540a24a018166042223ac3d908e925d61ec921a927300e48b148e18a8244fa0b2c03902c9224e57990ce91230f648e441bf844206fa447c4f3227122369088a0091171d348d64889804a44ea441c35f22611dbe2c5876e91030d7c8bb419d8a86067243fc93912e921f617e88e090eb15248d5486f8796467a3eac5db0fa921b63b38640908f080489a483b8056450a41cc58922ad15762a0855c86730f3c19c4335879e0cd2199c3cf06650b6e1e882da8feb0f2c86543e187960f82232c54708c914162a185048fe71fd43f947e38fea1f8a0fcc84703f11e8e42387a29037211c40d47e9908e20e23cfc8470f3d002e3f4800a8fa71fa43e947b98fd21ee23c9c7e90f251e263f487888fb71fa43ed477790761dda413c83b104d1e4641d8790809f21b4027486b90da21aa40cc86d103120c643a883090d3220c4404837910620da426c88b10991dee445877a906b222c41a482d911620b240bc88b102d1f7644587dc906721a441947e790d21f9a3f2c8690fc9208e4378822901f21bc40747cf90de1f3a3c7c86f0f1d208643f88208f9b21fc3e647ad90fa1eb23b6c87d0ed920ae43e882a8e3f223c38f485391261c7a428c88d0e3d213e448871e909b222438f4571909e15c2425c84d0ae11eb642585708f57214c2b847a990a215c20fcc7ad03f11e9e3d581f88efb1ea40fc477b8f4e07e2027c77d009d002e3bd800a8eef) (ReplayFast.packedGroup 6 0x2d6c5ab863701f611844845411a8060e049ed873b04261ca41008c33182a303c5bf91cb888211dc60f8c1908c2441e321810b0c6e03ec4844ce3a8060e049ed83d507ae0f6413b8279008a004c2bc82cf19c630cc60a8c07181e508c5bf80972396110460f8c1908c2176c88351cb87aa0f641c083d704f215e413b8013059e500c6718c07008a30cc9ed8c15181e4eaca118b4118661cec109872904025044082863d2395508e221844f183e306461b85d508c20274883d10728434454216541f81fa472a3e4cc570f921e449dd4ce399c60e028e5c3d907a60a848e5540387e20e04a0f940d281630cc1f987f9220a5034a01541f87020fc4a0ed3db0831257617b82ff12b9506e1ab88cca8330f745165417980e4fa460c5415805e008c5a0541398ee4fa4678541181ee2dfaa07c5e3059d4ee640387a8a4170a8c01187ff0ff21e24882806d06be47322c8d3db19d616a414085910b8e18c49054c678e521cdc5ba8c67239e1ad2633c3d707a6319c1af83651479338e1eb83d904ee00346714b4b9696167c9dc825aa7af0e3452453b9a81a084c10083d907a600ec08292239196482650e82f314592d2ea0687290e6e1ad45a58a3899c70f5c1ec920904f133361ea83d707b20b249eb82c68b23503c686858d1b6233342c88c63192133361eb83d9054a488a2c8d40f1a1a16346d885911b6e0f541e98ccd27e632bc9dc8c4519c5503e2c185872417344ca06920b042608049de81051195503615393aaa4170f5c9058b4d01ee4ef45c7540ba81616242c38c0ea81734342ca8c32a813275417989dca80f0f541eb811f0649501689b8174a8074f6c60a85a927560a042e38637183d50060ed813ea7ff14242514b75809601b25a5cb750d422d2a9fec6a114714ee61ea83d3071a4ee29fdc57d0ce94fe632c91dca7ef003400a8142a7eb0aa49d553f387aa0f5c1ec831f063a15ec00a827ea7e30f541eb8d19276e32729f7c0a3059d4fb604b80b8a7d74f6c1eb83d90b4a16a413f805516a54fa61ea83d927cf17b405782cea7cb00843e153e3a582171a9f0c5d70f594af62ed842c84b30a9412c47e1a57a1f826b5c4611ad614046b14bdf9ad606e45ef52c38b124b0c3e1489b91360d6444e53df8e761ca4321821308ee2ebc5ca8b9927bb118431b8908a7b70f5c1ec93d98b76018413f53d78af2004c13f53d58f5e1edc3d9911f0f2245a421680b908fe17da9e6c595005e4f329e4c09927914f4e2d48400a7a318bc2fb53cf813202f29e6d15b049d4f2e3f0879f02e94f263db879101794f1e0f0844d03c94f1632c8672a7870f541eb812b0cca0c92958cc4b01711f1e0018005057e1f1c1894c5f87aa0f6462f4c6787ae0f4c52c8357148d318e1ea83d9256126e60ec83be87031cec39489b90702319c631863d277f18c451b53b5956a0bcc5434c6b81ee312631888f298070f541e983c09787160c8a34b8388c22afa1c0c3d507a631ac1e08c6b0702300c9de8b8317860f54100820907a64ed462453b78cb60c7a635c38118064ef45c18bc3276e31240db8201041207841e98c6b135d4ede9de83d5040208241e98707276d31ae1c08c03277a08041048c4918d607844ce53bd8b3646ca635c3d5187f0eac51549b98702300c01e89b925ca319a4dccc3f277a31ac1ea87310e520f4c2f893bf18921c2c3708ab913724f061d58aaea77f30fc620c3d507a60efa61fd3bd07ae0f549218c410702300c01e87310e520f641e9825b0aea166c1648c67187e4efc0ee870907814efe2f88c6b0e620f543948c490e161b841c68aaea77b0e049638c02a777025c05e53b987ba2aa262bc38d156f175c55b4c4b8f1e1eca4f5d15b04990e061c0828118c616244f58c4b005e314e8ad87c2968b076c6e649eb98c627ac1c0873b07ae0f641e98c5718ce314c5a2808d01160e0c9d0863118b72ad454382f311e5314e62b8c6718c616241c082810e761ca410080210f861ec488293b918b6314c2fe863b0c5e13d456753b98b9a18bc62953b783c60efa9dac1e1036e4ece4d789ad075a26e29d8c7070785317e05182c6861b0c343d64c5798c61cec10987290402113c5c18c530216190c07d8ad98c6e23ca53fc5a9239927ce090814293d7091415783808e7b03e444c438187020f5c1ec83d3153e27cc1768a7e87030f5c1e9838106fe316c4f5818517861cf439b84c9098a12cc2658c4b18be315c635859d0cb219ec209853315b1311638183c093d72d146318c45180600841eb83d307020dfc0b383d905361f0c4fb89eb0f6e1e1c179807087030e0439487370d754ebe32c91f2988b083c10083d3276248dc2cf8bc304ae00d45a293b3275e31129d9c20f04020f5c1e9818b06fd4ec61c087290e6e1aca9d7c18902d624dc1aa896287030f5c1e98a39070231141ac835d13ed4eb601a859f04ad4eae1eb83d92753015413b537d89e64df29d3c3cd0d8a21323f5c7dd0fd54e9624f84e6a7471d9c94953a18ebe18f2965c66325954e7e11f8566a73b07fc890539b92de1ab2966c0df25994e660ac818aa72f00d400c53958152027c22b533b8456035c99d855ea727032c11881e6a72308e41f347758eea09329c7c1af0dae1442998c74726614e3607080e30031494611d875b24a14e2e1208874a71308fc2fe53878d0a054419c5385847a))) (q (q (ReplayFast.packedGroup 6 0xe0401093eb0b12110c8ae8381048e096401093eb00024f6c69c8d731ab211e62308402848f091c6d8847904b2163c1c0859127560a0412487b322d217ec36c83d707b2015413f85a50f5e1eb42bd857327e632bc326867b1b6d091e1238259005e009c686844f175d091e1c0859127560a0412c82470f6e2d043fe8baf1832113c60a4b41a822324404b8259004e1edc3c880b901f635ba2c8c38127b616445a08db1089e10625a0cb6b0b22306460f8d0d16821ffc3dc8259167b008459e4c1f88f2164460c838127b634d45b5804b04b200842218d6f1aaa1184a088c91013a10b412c838107ae0f6440a880d0f72200c12584030502169413c4c1984b20914a05858f089e36c22c8cb6b175e16446d88c190ad6307a60ccbaf0b2236c412c8b6b004230642e78c331922176c6aa84411a1a093c94d8b409867096401083d507b20b3c048829501ee4ac41254c1f87024f6c69a804b04b209142b4940b088235bc6aa8461013250842014c198b2236c45d7825916d60084127838127b634d43d787b7223e1ff45a08d0d088235bc6aa8461013210b25a0c25900420fca2c8cbaf16d616446aa809916821edc3c885a31add30561f98d0c968348ec12c459184b22ebc2c78b6b00424fa46488591167b0a541254591812e1edc3c890fc88f3175c2ea8c9127d2355212cc3810b2211e412c8c33175e503400e8b6a84b330dc1c08259281a2cf42eb85d5282d2cf61c08259281a30dc9d593db182a0a049518c1e84b311e42c88259168200745bf42598b2211e46718c3707024f6c2d08b3d003e00745bd8b9504b216a45c482a3285a21648b48b4b9786175c2ea94348f8f0e343e34b3d88f22ce461b85f10e76084c3948201020a18f4a1944798b2230646338479004600b45b58b3d0702449c5a54479983230dc1c093db08f232f4667c443083111e61098201021a11e265ecc67183230dc2f8838127b61cec10987290402333c88a8cbd16a5333e2f8873b04261ca41008b57197b18ec65e810d199e507a88acc3718ce30642c88c7f197b084c1008cf70b420434667918298ff118489191152211319e60c859100020e049ed8c33182a5054607942327b9306661b859100060e049ed83d707b24eac02a940d050209fc6198c150b4a319c6078443183e30642ea8461285a10b4407885898cf0e04a0693ab186e30cc318858307ae0f6402a827f0b4a15ec9ed8c1505021644000802d177e171c42a9105223a101426a91dd1846123c25a884b185a17542238c18986f16441c093db18ce30cc60a8c370b5231fca188449282a161c60c8c1f2756118414091090c6e447442a85c698ff16446338c3707024f6c60a8c330e76084c394820116fe00a48e58c0e98cf0e04a068c6718fe32f4671cce3004600745c74ce3969a00a459c4cbd870250349ed873b0e5211048bf8643197a2daca128b38997b0e049ed801d285131fe5d9801d16dd319e001838127b6319c221844f1ae635646d88d3908c24424402880f085a176c6668c9498cf0e04a06941c8b230e049ed940319c60a0463f942b28625034152803b28722d346758d0d0b2232f442d878718cd50e61c0940d0e76084c3948201089e18ec6b9810d1b622dbc31b943781fa23caa18cc0f089e30daa15cc7f19c6500c1c08213040250aca06810d199d50ae63f8ce30502500c1c093db186630546078443183e30642ea92a2999f1cec39485f10c7a0e04a0684790c62333c47985d70baa504c2218d4301fa2d5a23ccd0d08f2110c6aa4ccf8702503439d87290be218f414093db0b0618c447985f710c24414a188d2501fa2d4a23cc73b07024f6c109842108f21ca42f8863d1a6a2dac6b7863508c203f44844c7f99c60e0439d82130e52080463f942b281a041431e8ccf16d636c45d780f711e618d46b7515f8f1a1af40354ccf8e761ca41c0863d04260804a068105054a0a04667915f0bae1754a1a94338c6250caa1acb8727d22e62a19c381281a23cc07b80fb16b5333e39d87290c7a084c100810507024f6c69c8b6f199e2ecc2d4804b01ee01ac3c4885d11f218dc6b948f987ae0f4c2e5890106b223e28afd15f178550c62d4942d8b0645728afc381281a0a049ed886510c21e44882915f285a160c318942f07024f6c5a98c7b01ee4fa405c80991a3d457e2c1915f172950be2d485c6a85b21943c8885f222e025c15e80b907a618c41798ab4a85731fc39d872907b20f4c6198b7f186e160ca088c070bae18f43188a2314ae17dc179942b10c950466668380a547160c2d4862f1a5f171c95185f698ff500c1c08d2f18fe4f766668c0698ff0e049ed873b04261ca4100940d18c6041463b8c91169231ec5c380f7088211dc640864327ba31fa697cce328060e049ed9411281a34bc6868d3516d62ebc22080f7012e35bc6aa93ed08c2176ca13c78b223e10b2697d42d08820e04a0682811a5e509aa16c381281a2d342c88b8f01ee216ca15c79127d9509e1098201020a0e049ed9427167250a65cf80fd27bd509e39d87290c860e049ed942501ee01ac3c1878f27d934be1c0940d0426080408293db284e11046978b3900962e52a13cb4d009633aa697c73b0e520e04321940d27b6509402580f71a4a18dc675838127b61cc439482010412112c2b285131a5e246428c891ea84b084c39d847716a6) (ReplayFast.packedGroup 6 0x2e7e2d4804b08052e6619d827c971f1b3c3854b8d8b564d1a5bdc5a90b912dbe05680af07492d3634b93709667104402b841e953b04641898479049d1f5613383050f7f1f3c3df47ab8506092a16bc3d507a6077416b464f8a1247ca198c24705a6321a0efc74f07c22dbc354409b8136077c1988cfe8beb164c326824d062211e608787ae86630cc45c7438198ee0b4c123433197a2132c2628d19066234120efc09b169a0e040ef8b7b09922e920efc1df1796133c2698cab066232da0efc47903be17d42678bf28beb11e40ef8bf31b4a134c1988db683bf091c14385ab03be17d45f6864f06622ff2327c595005e193412687af0f5a176c2238bd88beb13045f341df899e132462081df1b1d11e662f8bc7099e134c646833119310ece2ca802f049d0cc61ea83d303be0b5e38283c281372d3404d8cd5171a0b5c62f8c7285af2f3c017859516721ebc88b824705ae3364187c2d30fa90b6638085970cf50b5e267844719bd026e5a6809b279a2e3a130c24707aa0f6413182610f561db42e78091059d0aee1ea83d304b328ac51683ab1339026e5a693cd17a20e0464e824707aa0f6404d8a8118ed026e08a802b04b211e468985cf0aea15f42c78b390f5e1ee408782bb0db2026a15dc24707b219ec68c864d0dc21eac18882631511026e0158b330b1e2ce43d787b50f66445c08787e722d2026c63b8a9d08f106d60b6806c8137045412383c9071a175c15d82bf06260ecc1da830f0bea0b6416b809b0c9e19443a981b5066245da5cac2f704cd2e262ca802f07e52e1e2eb85fa96ff0eb45164b6f8fe621ea540c38d15012d361ea8b4d181a0e046058b7f18be301c1c6824707b22a061698a808fb70c4c3ed87aa969b303c5a68b7e96af06c41df4b4d96ae2d325adc1211b992d5e2578c26969b308c1ea83d3169a30b40ef83be969b133c5df803916992d4e2ba93fa953b173c2fd49ab87aa0f5c1e98a9d153e0eac4d54b4d83b243da1c0c381169a4f0c1ea83d72486308c60784bd177d2d361ea83d710120c7c2bb8b4d23662ee25a6c3d507ae0c7c2bb8591169a46cc5bd4b4d87aa0f5c18f857709a646cc5c74a938fb2099a1c0c309070216542c993f087030e042c88b4d15252ce659c824c969b4f0c25e84d31012362259cc283048d2a4e9e18be3101212ec5fe480987aa0f5c9db4381870234323bcc63519ed16461ea83d7248511e61ea83d927dd0e061c0802f048e0a1c6294381971e091c2d5828707aa0f5c1ec831d24860c7c00b8bd10c8e15f401582cf0f8631dc3d787ad0bae176c689844919e109661ea83d90bc64fba123cb570b220e043bc8259048e16245a684790042092c3d787b70f6244743c39105167111e65498259048e16245a9802b16b611e44048b6b8f7209225adc59107020f5c1ec8cb316de2fe402a94070af609fa5a9c247169a09642c4824b0f62441447c4b398b52012c2e3806b08fe100a549c59107022d5c59c93e915262d4c2eb8b5a96a7091c2c8838127b64a8c5a94b5ba7e631ba59cc59107024f6c59c8b53a7e63282405c80b0bed2ce62c8824707022a4c95185d527e63292549c3810b221de69f98ca68b230964123858907024f6c107873104121cdc2c88b390ef2110c2268513169a16a45ab824b0f5e1ec48828a931692350c2ea87ad0c8e194c6b184e509452a4e12c8591048e16245ab824b0f6244145a68b390ef2113c5494b4d96721de4221844f0b220964123858907024f6c69c8d251a3e18bc2ea85f710ce1ee4125828105364eac5a947798b220964123858907024f6c3bc8b5704962d343d991691786175c2ea8c7b27d2347a5abc247052e09625a6c2470b521de42c882590b12092c3d8910522b92d262d48b418c5e171a3bcc77907024f6c69c859104b2091c2c4829704961ec48828a939ae623e62d48b4a8ef32ce4123838127b61cec109872904020f641e9844108ee042c3218779172a2e7c5cc93df0c6e118457482f315251de610982011672042c220844b0b220964123858907024f6c104877900ca4eac02a93f5006e4fac140824b0f5e1edc3d8911f0f224414a0880b1003223e404b93ed277603ec6928d4317be176c090842f1ad610b247cc73b0e52190c1238c8118e203ec31b88f88ef31cec3948b390c86084c100810b0882164412c82470b120e049ed83d507b2509414d80f704961edc3c893ed01721de4048940e8ef3164412c82470b120e049ed8b8718f62d24640804b053603e43bc4b398b220964123858907024f6c59c8ceb0b522d045a693ab0502092c3d8910519ee2d2e31b85c69683091c1c093db19d616a412c85890536012c12587af0f6e1ec488e8787220a100c03585c708fe33da59cc59104b2091c2c4915704b2091c2c4915a8b2309640108027005e091c2c483810b2211e440487b904920a0414c93ab1682113c5a644798702091c12c802127d6009c017800127b62ce46758b8f089233c423c8cf696730e04123825900424fac013800127b6113c2208b95173e11e45cc45918702091c12c858916724eac140859104912ce612c8021004e00bc123838127b62d3459c8b5316de110c5ad8c7f16ad2d0659c93f51711164612c8027005e091c3d99169168216445a58bb29683096412385891a26451c2eb85d5282516463d891050f5e44741238259052e)) (q (ReplayFast.packedGroup 6 0x153c27b84e909ea1e3c6999219082631840838b69052203e446088a1122a0df40c8478f8e4e153439a854f07f2118420e89811602061435d4783982a01a46558d7d1aca154c6b28099016608542a682030a9e32c42308d292432104c62c810716be0124148801d01f201ac45787830a421e3c05b4cb18a92080c105854b0a9e2c14290851f13862c4438181e6995715242a5854f0a0212b46b48cab01f22d942098d2d08c22c142928481161618145834cab9ad2026405982150a92080c2a5854f115e041c0458413246e34b46158461004e2c142158527102a1e4c05b48af8a92152c4578527122d31ce6a48d4f095a354a457c5490406082c2a588af122e079c2928703123931c65f88c1517ca12b45f54c6f8b1245225fbd1050b892ee608f83229763167c16c4b6d8b2e0b6601a825a80d335c46cb82d9182a361403484ad1b4d01a60348d9705b231cc6888c151b0a059c2a6854f089a2ec421f8d5717ee05040d88c351a6e48642098c6516da31c4024801d01f2457c5dc4c3589ae118461a4bf79b2e0b6460a8d8509662fda61ac5490a9a153c27b8afc93230aac20f4893809a16c4201480f8a9a152c25291e5002a15ec8ca42d99b760b646558bf68f93203c5d742d99b76306416c8d848efb15342a5854f120a1234483477383ba05023b7c8310ef90ffe02b919480d301a46398d1080d301a46c288931b760b662588d9680d330645fb876f1aae15342a584a523ca00542bd91951a6e01a44c888931b760b643b78d57175e2ec422687c880d3152c2a684a5002a47942bd91951a6e224c6dd8c1917ee463465881150c9a0b642c5876f1aae17540348813101e1ea426883ff1b4e11345d88099004a1dca449cc6f1b2e224c03482110a9a080c2a784d71a6e4864632841316da062c0248c71197a00849638c34997b0b6403686bd0f624b1c61a858f049531c61408285246e30d23e4c4d11b4d0b666da8cbd05b2369c60a8d85095a365a16cccf118e201a42258c191b0a0b642bd87c8997b36d46dd8cbd1b4e33dc60c8d850896339267bcdbb17ee134c678c44b1a2132f66dd8cbd09a22fda675c0b308a932f66dd8c19096e3612629c04104b51dbe2a6854b0ede36142a78c53087a005c2524c538ede36142be91e48edf01a42a7854b0ede2ec422180a5087a15e43e4c54d0a9e365c5998c528edf32f45fb876f0f92369c96384b71b7533569638708992716348b647c9912632f45fb8cd50ede1f240ee8c930e0a36ec21f8ce589763442649c5490a9614f23e4cdb519c61cbc1058ce5074a33ac6718c93012e175c2a4854b0a7a10fc0d881391a2200a405e87c90f2632c44338323221e196c6dd4ceb8e5e1c9c963870a8edf338c6498893197a2fdc66a8db50bae1cbc1058c350b1e009c3b783a519e233ac36c843f22da3442675cdb519e2339401385490a9614f40d881390f9233ac66c8cb099e333946da80b30e5e1c9c101820b1b4e1c3c0f386e5037a26a2675cce51b6a1cbc3938dbb196f1c2c63dc6e114751dbe0138893197a2fdc66a8db50b1e338c64980970bae01a42a6854f196e06c40ee80bd1b4e1e4c3c888670f6e17ec3b7824b0db236ec33b8ceb030a365c5b684d718f533ae39387350d7532de0138cd51b6a163c6718c93012e175c65b878b0f261e4488b88670f6e0af42fb82f10495338e2a5854f015e17b421e4cb7804e4fb465b8d1119c62db407c8d7099c701a46cb84d7082634da65bc5490a9612d425d8cb71b4d337e08f8cd98cb60c8a66ac441088a344425a8da6997b12cc6cb4cb79b7632ce382853c995f1b6429e48939126365a4c8c4611ae1224e4498c6f00d212342a4854b09d22642449c7270e6a32bc3598bf7112630646c240dd81b603743b648938a9215342a588931b2d32be6dd8cab8996365a653c59f236532961ca83c0994315342a5918c99330e541df4c9186a20e0a646c03f0285319e08f814298a7135c69b49678a9a153c6298c6715fe259c23e8912990315242a6854f1302262c23d898c98e731cc638cc7117ed31ce60c8c731b2d01a6619806898f734dc142921918c931de39c87270c791ab6356896f0aad31ce2578d8498e3134c25e8dbb18df30546c24c418f1e1e0a4b3c21504063102034c5490a9a29a44b38c6f1ae2153c2a68aff042a080c23e80690216244a637c9671ae201a4633c2150a9a080c2a7847b090231044824c53842a15242a682030a9e2bf458f847f12223106044810680d335c42a6854f1882369c228844d088e36d46888d570b1a314c23d8481120a0224034841898a715342a78aff08fa11844898d37011201a690c8b6d18ca01240344c418a3230de2a4854d0a96153c58b8b1908f62bea619c7390e4e190a4b3c54d12cd1dd63ba8070983f2ea46118c1e985b0aac91b4c23895e30645d144ab824212aa60fcb7d09922ea260cc54d0a96303a60ac65923c9303e09084a4981b166c92e4b958b8e2e540354c0b972e48645c24c078b364b125fec23906f645325fcc5410a4a19b4445896f0d512fce3af86ba97db0dc41a74be3a60e171a5efc6a7051e17225ecc2a122b92f461c582cc979f013413347e381f602e2308c26704d2184434187e28f4f02642ea93d4809f013c3d34bcba25a4f425e3c58316922efe960824a977303e405f4bb3813202e25d7c0992201) (q (ReplayFast.packedGroup 6 0xe2c64f8cdf1a39168e9f1824a829f009c0348589016e152c2a78c6f0f6e1e443fe814f0bc2110421e83f301221f8c67c414f80d231bc3d991690b1202dc671814f179245145fd414f99c61ce4393863d00d231bc3d991690f6e1e440138589029e168c64b8cdb27d9168e2a4854b0c62451c2fc8a7514de175c28d8c8e8923345c8a28c78829f1ce4393863d00d2306421f8c6f0f6e1ff40138589092102de0348783016e053c01385a318de1edc3c88c331aba026405c8cdb81f635d2657c1b1017930ce0348589004e31bc3d89105052e18c43088ceb0b8d30160ee8bc5830a0502308c5d5013232ba2d1c44b004e01a42c48c1918de1edc3fe8c3309230fcc2488cfc829f1e0c05b85a30052053c6198c19089633f40348491816608541018cf9021618dc5e2414f80d21ce4393863d003a00a460c80b30c22053c6a48cfd16be104c6948c7f1ac9053e0598215040612440a7810b180a35a2248c5830052000c67a8ce50baa451c42f911f0f5a1244217414f9a3e080c10a80b30216160c00e80010a9215342ea8c0516ba18c420991471a4e16a426b814f163d30163178bc581f62bc62a6854b1809184660c8d5d1b0e345c5b98d9d082635d469e8bc509ae259a2d1c0b71832168c3088af11b0e12c46ce4a7f9b3a15342a7869f239a29fc2d58b2e95e31e0c05b844b0c222bc4661cc0718252bc66038c1909763092432c4611125184639c87270c861e0c05b85a310ca01a46618af10c223582578caf11987112c60992c71a392bc604c80690b0e18446bb83f301f64c32308c58711421842432cc1900d21c9c1018d87187236fc593923719ce0fb443286371ae9219605982150a9a080c2a58af107ba33441558b73020a34922d1c0b70f0601a439c87270be218f42d18c19198621943188cda90cb175404c8583184a363491b914710ca1e445d980bd01ee06c45af808d0281336e2a6854b14d612345374cc3983202cc10a87270a9a080c2a58d49183a35843188b27246e0fb466d8af107ba330c155810516b2349607b8c048b471ce439385f10c7a01a43c180b71832168c6a48d1f8c6202cc10a854d0406152c6a2810b01f630122d1c0690b0630642ea8d1f1a4a168c3c98867228d168e01f80990e721c9c2f8863d183201a45d980bd0362168c2d082570282023407b8bd69a4b1754034858307e633f4672864b225a451a68fc5d5013217ee2a4854b0ffe1fec3c985fa9a33160c6bb8cab1a2345d4230885f223e2eba2d1c0690b061ce43938c210c7645d42d18bd710be219488f87fd175e0fcc2308c130826305a657c5490a961edc3d987910bf745a405e85fb036232ba67bc03323da050a639c5ab00920a441334c059232123448945a38132160c8ba92d10b452f5e2c185490a9a2d645af8b5d01321754317917510be219488f8791175e10bc5d9847d091a2c7a5e2cc191b0e15342a784131a7a367461a846109ae2602597cd3d243231a2593c1dd0a92152c659480f9b1a1a84663469d8bc60b32308c5490a961c0429e81b1017a02649638c1c892f301490c8c16816f2f7405b8be108c22f8405980690e72085439382030a9e441a0a7c85f10c24474882840509de171205bcbdd0f0601a45eb814f016e2f5424b844b17f5125e2a7854d24322f142098b3f00920a4400e880f17ca026468285830baa125c42a8b4117c1125e3b684970f5902de3c18bdd029e2f5c04c80691a0a161c01483f30ffa02dc5fd85d50f52191c8f2849117c902de014858707e61fe488287ff0f26153c2a69219178a34142a4854b051a17242e386110a7a06c405b8be1090211fc57e84eb17d518462c3802907e61fe48828d050a9e153490c8bc5051a17243808c010d3e2faa0a7cbd70406082c0598c7303c233dc5ea8069029e2cfc02b8b27232a30042b9857b0e0a19ea0a7c0290b0e153c2a68bd724322f1404c8d05165e14fc14880490d3a0fcc60087f70ff230543ec911f0eda44145f28269085e053c08c85c90b8e482c2ec874b0c2131ce5eb8c7317aa33de2098b3f016601a439c82150e4e080c2a5844b17c2041c5fd863b01f218bc48c4c7380d202642c3802907e61fdc88f842f0baa31cc5fd4b27813200a4034858717d60fcc3fb911f08561fe48828d050e4e152439a854b0cd21a7c35985c5164e11ec5f04c7397d615242a5853d0e02131c600469d8b0a0124148801d01320fcc3fb87ff0ff21f6488f8789220a09a4133842f085601ac2e485c70d06037c30785d901f21a74427c84f08cd1e0e3c18c7319ee2fc2682c54d0a9e16ac2d48bc524322f5a67bcc0109862faa639c78319ee31ca3bec46101f21df267bcc1919ee12b42618d8c99ff2d7c2098d2899ef368c25b8d7c99a7334c350869f1995334e6d186a719a533c6603845899d715342a785ab0b52314490c8d2299cb15342a785ab0b52313490c8cee997b306467e4cb18a9a153c62e92191a5932ae2a6854f18da48646a044ab8a9a152c2554c738f0636bc60c8d810962364a638c54d0a9e16ac2d488c198c24864699478398e21e0c67548af817a22863c9930a8f1f178c3044783982a02cc2a4854d0a9e116463987831b2636046b6878f1142104c69984d708c22bf2450cd6d016608542a4854d0406152c0838b6901f2245c24689108f1f35b46c980b300d20854108854d0406) (ReplayFast.packedGroup 6 0x19a4645c6a10d6a28e2642c1d901164d2a623c3ff189e0aa493d8c47190a305c6278c431956132c6584c85988e320e0158bf71a4e31c62c48297177e17ea623cbf70e7208542488c170b121c4c69385a719c617ec69e8d2310b245a48ba4c0b87fe302a621c2a72759307e1d383c097d715342a78bea97ef16a42d58bf71961302615291ae966b30246554b318a9a153c59a92191661302e62782a900aa2e62604cc1516a92fee3fd91690be52fde2d485ab17ee32ac60a8bfb16aa12bc6724bf78b5216ac25884cb17ee2d525fdc5a90b5630545aa84b3095a02dc638844d17992fde60c857097d7328c90c8c4296ab15342a78c59243234a25a3c54d0a9e2d5490c8b4697cb15342a78cc12432311a5eec29b27c92f362a6854f18152f2e15491e697931f643bf4b2f850e0a6c5a345a78ae2124405b8c190b4e30945c0844f08a2304c25a8c3095e3028c16545a78ae2306405b8af11792169c5974bc99832113c2288cfd1a1212b46814b2f975a2e8c2568ba8964f15242a68af295e3299c0348ab78b1229fe01789ea94cf0a5c0344571892202dc0348b7d1a0a2f042c4857117f6113c5ea802f07e61fe488285fb17c1203e19d831e8bf7162414b8b4a8ae312445e085fb00d216245f08a671a0a3004407857094e7152c2a780a50879299e2ea85d717ba338c5e445fb8bf617c42488bc1016e2df403487390e4e15242a5884b17aa11345f8844317ba140431d8be10c5e2c942a98bea90971624017917107e51246533803b239e169460085a5101e01a42c28d0514ce1244223845117ba2fec5f085d50ae318bc4258bf70ae245a433685f2901f15342a5864b0c9a2f948c68bcc8b4b299c24884510922299c5398c19156e203c2d28d87097636fa407c44d03b648dc0a0854d0a9e023420c9219056916960348a67092229fc5398ab70e721c9c31d844d088e30642d2880f15e21c9c39a86b514ce1244226803b00d215242a6854f19a6105420f8b330ae6242c045825695e335943258d768b4b15342a785a515c32ccc20a480f901e35dc6b0862f0baa212c8828cd30b89203e3188c190976203c6a485c50baa4c4255bc44d088e01a453f8c191a2e339465f8cfd19ea33e431785d5258e3474350864b0f5a2a8642a85c494ff160c2c3844d1a2d29ce2488a6703b60504226922c94cf02dc5be92c7177a30645d184b11751214e2468aa08b4f307c2258b928957160c9f044918e5e1c9c24885a719aa169c24880b70956299c53f8ab7007a1c9c10191cf14e60fb44294ab78e721cbc10a8727041607648d991b5224e0bac1e383c50aea15dc949836b238a01f400b927894ff2eb45db86df258e2ef2539cdbf1b5e1b946744a67a58e299c3938203177a36fc6d786e519d207648a683c694cf1c9c101914d10a7299c36f86e3176e214c6734a67975a36ac3708ce110a707641e3462d86420e9a255c5a7092202dc39c87270c7a01a401e91cf258a15d42bb85a1095618b46d78cdb1a1118b62a5854f14e6214c21e80a50c5a2eda429c62d100335742808d868b4f2fc42488bfb0b4e300436f872f0e4e1c245fd80690e721c9c31e862d8c6229f22d3c0b7194e2df2248c0b7180e4ef45be40b780d202dc671814f0922110431688010b4e301c60448018052330a2d3c5a7180e30822d3c44100d2330c2d3931a8f4b11f45334783837a02f2316cbc917c22f542c3802907e6169e3ff879301f64fb2248c4910b4e2faa315c62f01f22bc22d3c491016e169c600862b09862fc2315cc01087e131c5ea45a7816e12442d38c1517ca10fc2578bd48b4f12442d385fb982a2f922d3c491095a2fc2248ca7f029e02dc03484910b4e30648f445a799c630242eb8583087e304c01483f30ff645a49e88c20892301a453f8583016e338c61984910f06200403480b714fe30cc24885fb0b4e338c9638c9b0b0600a41f987f9220a00f4671869f190618bc8b785cc8b4f01a453f8583005202dc619849107e61fec8b487ff0f261fdc88b87830a2e1c9c29f87350a96025c2eb92c7165e2adc05c916d277617dc3d686b3079a0e2c5708199075e0874315862d0b4e07043d288528f0730642c18ce30ade191c593802907e61fdc88b87830c96194c9638cbb1936047c55b838b06451e0e2c1802907e61fec8b493d11ac917ee60c8ce30f062c9c5e585fb19092f2e671864b258e17ec64d4b2798321cbc1058cfd0c96194c68e8c9f164e0e9466f47838b06338c3c1880198f233942eb8bcb19f11e0e6718c8b0bf700a42c183f30bae025c01485fa892330cc6718491191e31e460c84b51909124661980690b06338c60c88011a3e33ac67e878310be1242675c069186630644008ceb258e12d46c64d1f80d216ac2d492c7195533ae9638dae900320042668cdb89763602400c5d70b0633f46728d090dbe192c4004b2f8bae160c1f987f70ff61eb48b485bf0bed29fe0a7806917f630e453f858519b529fe0348b2f016e338c64b814f187229fc0008029003a345c5b98d75235e0a041538c6901f618dc16987d494ff01a45fd814f187229fc1f98d17186716849624a7f98721fe48828a7f1aea30cc14091ae98672cbc5a54a7f8ff244145fd8c391a2e30cc53f8cdba58e36fa619c03d22dd2cbe2a6854f0b5616a459747e3830a050a3c1c5d7222e1eb455b86530c96))))) (q (q (q (ReplayFast.packedGroup 6 0x44a40a24c1d84624bfa60bc43501d611ca605c69723812fe627a8bf897fb1a0c19b4beb8146027c3894be58aba4ce42334bd78eae1aea5e8c63f179b113c0844bcb834a14425cfc2350ac52e1610281fd03c517962f2843c96eb016c10b4b5984e20d3a309c29d1bbd11a606f861308d12d565aa80fd01f637225aace0501ee39d25a3c8cb145e11f451a4b358a9e039c10b4b318b761b2a590c51d0ab5169e27785a6936313dc2938f06935f26bc09a896293270eac4d8498f931e264c4c784ed16412c4e9de863e961b18742bf4acb8a5a10c4990856503f607fc289872d2241183606b847f0c1a119a4b3c0a3059920ee3ab86b2905b1d8c5fe4801847e042a3ddc23126011df611983ea892f12cc26584c9092e347235ec90508f6244a335c2210381192e11081c28c23087c95a40dd81ae03743c580b88bb70d641ab89928b4f1d349b744238c9a0c421ffc74d044e4b7c9be432b87fe108c1958ba888470ffc60a85db0c22013c1ff842309ae192c09780b70b4e2eb463b843f173a2e8461a89671901192e06985708c2312b41ff8c150bb70cac5d143ff88463054027844d0bb6110c39c87270a9a153c227863b07fe35b46c08d531b5617d6317846109ae2bfa1ffc7390e4e18ec2a4854f0bea20042568d4907fe35922fac4ad0e721c9c31d85490a96361c6b2862f0aa62c922edc423089a110c60a804f0a96153c6a78d931afa14042278c771b3a35a43178461160d14fe1b6818c892f305467e4495905a21c2247c74d26ed109e0ed8140826731740998423809e0fe420a413386562e14099844d18c104ce1958b850266314402785490a9e113c6348c7718aa0ffe2a9862f08c22c32099c04f07f204cc5c2832b81a602da099c4430829034e0998c1501a613240d9c4bd1af9034e0998c1501a633f42598d02826704cc01580d3009e2fdc2a6854b0a9e06cc6268d1d097e33f48c684a523ca327c08880170af6191c2be843d19ea0cac5a883ff17960c9c14b85f487ff347439387350d6a4ff465f432b8b12012c3dd87af223a1db43d68427173d04ce0698133036634742658d028367134c2648da2826704cc0698c1519fa13246be413381a6013c25e84bf1826313468e8c4307f21062069c0d30aee16742d091e5026630f425f8c248267013c069857723ca16741958599089a10fc1ff84bf091d034e02781b30896113421f80d30266108c26584b307fe3054247cd61177a34646df44238b12353c5d48d691a2236721ffc589174635246b28d111b0d034e39c80d30e4e06cc225863b087e04bc02782110a92153410187350a9e0ffc60a8423096631646b28c09031a1aec5798d4908c22c4c3178d868847310c62e43ff8e72034c39381b3089618ec21f844d009e2fdc39a854f0d660ffc2c284cb1a9e2ea46b48d9d08c218bc2ea8baf162619ac95d43ff98da093615391ae826747ac6158c250996305461e40d3825e013c10a82030a9e314c0d9844d087e37041268c15089631dc08383ff02662e0460e8c3901a630821ffc12f1b822d0c59d8b5916f22dcc5ae85890f4e20ea126c12f1b8210fc39c8727049a2cec225863b17ae2dca126c12f1b8210fc10a820302662e0460e8c25020e1df461041338096162414d813316ea1af43d887ba82670a6c2c4816d026609343d7876d1a9e02645d4432b865636bc25f8d808657134425c8d8c836706cc60a832b1b5e132c6c9432b89a213146d141b38366131425c8d7c836736042598d9281a703e4230862f1211013e02781b301a612420d9c54d0a9e125a027c04f01a7034c658414f823e0512027c5710a9a153c60c8b5503664864027832b19dd013e05b8bcd0ae230645aa854f0a9a16240d99219009e2d1c010829b17ee0fc42278443029e34f46918c770a02349c2ea8c371682123c98841b38ae230645aa80b7179a06cc626832b895e32c20d9c44d18c212b4658414f99de34cc226843f08962f346918d3d0c22092a069c4cb09662cd2027c1b31a4e06cc31b87270e72190c62780d3009e15e45fb8c43182e16240a78297179a29cc69183ff065615c21ffc54d0a96153c60c8b55157e2b1c5658249084612549bd432b80562fdc638414f81a6053c60a8b55096632c20d9c54f0a9a48642098c4d196206cc26485708367153c2a69219082631346588c19095e2d52069c54d0a9e32ac0d980d32432104c65884c7189906ce2a6854b0c9619345aa918d17d5034e0698c17189e01546558585009e15e45fb81b3065602dc2b88bcd006629cc69187ad0bb631f405180190222047c5e88bea8657034c6418c168367215414b858517ee32c434f85c881a7313c0278573054e4972027c7270e6a0ffc627804f17d6302c5f280d3182e310c19540d3809e2fac6058be507fe1c9c39a80d319de06cc195cc8b195506ce39387350b3a1aec9a740d3809e2fac6058be505322ada027c3ff189e01540328b3117ee1ce410a82110a7e1cd41848c4717ca0d3413e827f05020a9c60b87130b12338c6918c9b1956321408a802b049a1ebc3db810f0f2230545aa865306220c4c5e8832b179a02643b680bd017206640d980d3009d2f46051810f0f5a0c4c2e78bd0990b313c1538c170b120a041848bf7016e15c45e68c1901462d543298c8501461cbc10583a304921ebc3d685cf0599326e5f287270e6a) (ReplayFast.packedGroup 6 0x28a40b680be9be7094c8da80351d12385407b81091195064e0c98a369bdf039c3134de181ca348c0868967072a07f411b8c909b93484c8a587f49b471d5495f87f48327064c6d14dbb806a022c1294db7847a45326daca5905f6279a6d1c7250b3e1ccc35a86371b4628e26d3ca591b4b0bfc46e4da3a0521a848594d9784d6362650e82f7119536161f182ab1afb15d42b991612506189a6baca3b1ae719b451c4d7183b204f46b5c017019d358e1ff8a309933348c072928b020a0e0c0fe823119320d426aeca1d05ea28b25cacb9505ee0bd44684b95943e0bfc464419382a6064c1528b949ab3032c1e34b958c6e2e5263dca5b05fe237a467ca2d05fe232a0c9c59f0ae646d4129800d006a233c1f18d5904f631ec0c94d599ab2167c8da8253006a233c43189d705fa170c46e4d598ae6167c8da8253001a00d4467836f04fa31ec4eb41938aea15cc31389d505ee064c45b4c7b854237ba467c7250e6634f451682f505f627540728105046e1acc1c4415382a631ec4674d5782c63516135834e97db09ac5f64c7b946e31ec2cf8d449aab278c49a84f113c102fe34186aa817702fc00180ba9a8b18d47b54d37804634da6a1c47d14c529265248a2c9a7b34f446882fb116d34f617e82ff13b934de035918b231131ee39687250e1634dc51b8c7b1a7125be4b7855e9a7318d48584d37946e18d48284d3593ae0bec51b4d2f83460e8a649cfc90516385a467c15320d6324c467872507d21cb4385903b07ba1ccc39286b52192296c3368a589927167c7bf48cf82a641ac4678c931efd348e07282e499271cb4392870b055638541288a37192628b417a82ff143a28ec1d888cb1a46032c4ce4c938e4a0fb4910823d192644bc693ce8919eb03dc4654c9383f61cb439283a50759233e0a9906b119e3dfa524c2fb13ad21ae421863990d618e2467c72d0e4a1c2c51b89d705f6233c7e3828b21fe3852467c9d70e4a276c6498fed19ea233c524838d1ff9054e9df872502a60fa46938f4d1e7e0f7452b8d298c6e3db2693c7330e4a167c35a83e91a4e28dc31b94192051349e83793fd2015349607282310219348e43180e5145a04141d882311339347e0918320875b28ec51583ad075e28b4910899c979301246398bc900d534660a692a49a2315b45e14d058b5634120a9c1530c6e28da682c5c710aa216c3ec87fd22360fca677c10f062533ae07d88da992715dc2ba872d13b633ac1d2833b024e0c82635c02917c72f8c1f94b998b56171a4edc5750ae6276a363c5d519250b8e01e825282cb0be452b415382a6059417193bf17290b8e15482a5021237847b68c6b1c65059636382810b020b8c5cc8b950c6229f437086e502ca3c747b485ab088e3d842ea8d2e999f21c435441658b42167c155907f1f6a383462385ab02c92e5614085811f663db42d585a1055641f470580230fef311c02487f70ffe1fe43ec8789220a2e525ccc2a9054a3db46f0863114fa1b843728f6f1ed216742238f531ec2311c2ea87fb22d22f0a363c5811e8a414c2d082a5055640fc7ca8dfd0b5646240b2d30717b1054e0a981650e5a1c944eb828d1f663c747ca86310b3e1c2c36349db85be09ec00982ca82cb15d42b9872d0e4a276c1508ccf173233ac0b2870b0b3a167c22b8f6d1e6e474c3188cef1e5d2e6639687390e4a0cec5cc8c9b001a094c6f04ceb8e5a0e841d182df19d302ac16549db93ca18c47b685a10b3e449c83e90b309a63bf20b2c5750e4a33d44ed8ccf119e059416f82c8919f0fb49108d0505fa08f445488cf075e237a0b2c1650c6229f452683ad14ad05967fc8fe3071a05945264ccf85423d146fe803519d5276e4f289e913b633a4318922120a60eb44ee415385c6054c1718ccf13ca18c48da8f6c999f0a347d98f1d1f2a18c42cf86c794fa1b847da42e38e5a1c94385859f277e3db20a9c5750ae6054c13d862724f601640308ccf08e5054e2b9872d0e721c9416f82e302a60e841d2936506762e640fd80a11936003408680ce82a71c9436382a102a600ec0188de082a71c9436382a102a633ac682863104a63db2682c9a5270229f20b2c63105f64f5c7fc415399ea0b7c171873b0e72032c0628ceb02ca054a67ac5770ae60cec5cc80150649054e0a98cf51be5054e39d873900aa023c00c818702a604a40cf812c99eb382c6fa863119df0e345264ceb84a63d12363c6c719d3265c4f289e913b618c41d790528d8f032c363922113b911d68c3847499cf161c9844a9d8ca62a72672c22725ad3386396936299bf089c8e44cdb81da4cba61ac68f186933562c791749987009c5e34783812e1e0a5a0c5831681330601483f297f31d0c5fc4cbb8b064f425ecc58317b132ae23e933a994708849bf4c9f8e8e4cca64dd3ab23e12c861108b2099172bcc4c743ff89de0ffa642c02704952d262c18b489907160c8ba4c818a42493263ed2a9234d222e2a0888a91031d344404c6d8ece45325acc15f16b12e361488b8c97db055c5f64c698d1e4e92632c2212565315629a926c90eb08f443a47f58eaa1fd22d2c12f0b4904ce0998c6498a73f841698fb098a307ec103810a989f16a42d58fa6989b0f041e381a3074d311e2c39188988716848d94c3d9bbe0a4c14f8de49873025c8884c37807a07740a24c35a1e6006420784e49843)) (q (ReplayFast.packedGroup 6 0x424044810b129a08c40bc899e81b7070c69e81130c1629bc31280e51002278c4f289dd13be1d44116847b021227ac1d483f50112042c22b845d126a08c42108517132e157441e883f102e1e8423281f301b6192c3358027026203724f5cd3d038629bc07289e50212019440089e30ea227744f583dd021608dc1188935194705e44cb49eb9a7a070c53780e513d6279431289df0c6220044f1847b20a129be70b89e493d734f407286250386044c2c089e513be0fd4085823f13c611ec73d907d004e27aa4edc47b13c51ab601381cf27d90f8e01380bb039f312c12541c78e4a08f41f680c1039e071a0e1c1c3146d0cce23d8179129d070e2b981131a7a070c4eb823d05060a5c1998d7d24f63ec431a8fc6866734f40e183330e4a08f41f683e31b6d0cce11e8d7c84e7378428941c7847a1c946db80e512ea4e0a0e1c11313ae0a4c69e81c71492295c06589a5038607b69398a7c8387087c05987250e920ec41f087f10f46494c28b852d0386066c53741c78666044c4eb8297052634f43998a4914ae29d4176822d0eaa288c0f686ad0752071c3fa89a50fe2149c422921317ae13d453d41ed94ae0a5414182931ab207b20e3c0e50ae61cec39c82310182031c0e783bb042e09cc0e343339a7a0ccc11f86118e4a17f2199c11313ae0a5414b82931a7a0ccc3088a368d5b1cb4392870b0e1e19a4338851714f613d49cd888a8c230bec70b8a550c220ea47d3899f0442385c3128a4f08f61d4407280b30e761ce406180c90a4e05e42ae81f9107e08dc87787a1042e065432546119c2e1894527847b0ea21cb4392870b0e1e19a433885171b6a13d435643338226275c14a8283052634f45248a5714ea0bb451181ed1f4e0f1a0f6c2ed14461d541168a7d01661cb406589a5076214a41f087ef0fe21f7c3d18611194629340f8819507460e94064830913b60ccc6f38a450206368a0e3cff9253d07160e281ed038d448e015824a9f4f03942b9873b0e7208c406081cf018e25d410b82731f4e0dfa139c73b0e7243c49b38217253e067c1398018928b25144eb511583e20702888c82d0ced25d639687390e4a1ccc4388974a21f14a4632917d038d34f64eb8945146d1fae3f589e511b60bbc51141659a7a27940b288daa20f48648c382e4a2031c9439986ba957f2afc47990f988fa2b3a864c0af08ad41be0d38072a0d70a7c1448f24a07728e4551835f12d522fe46288bf118711ec4614ffda1d240a431890269ff3017413e4def8aea15cc8d28def0215348e112924e9667250427b8a1487c70f8c39d873901ca469401880891a460e14599821706823fe49714b3380ea469401880e50c4a15cc39d8739014200641fa8129082a45045994d23a34a00c4072862507c615cc39d872d0e721c94399836f0d66326c2ce81931a46105410b80a321e62cca7fcc0a31a453f8615590fe9ed314cc384497f92fe13dc57b4de580c209ea6eecddd051a3792787d18b00e121c602e88709df719444fc4df381d23da2319c74f044a18ca574cae908fa2bd24cac99516572b3c27d896a932b2cac27b89948327081c0c982e49bc306bc0d283c4872f0e5c1914da39b46083499f4da38e761ce43998217267a0d425e4c8e7113223c451c814b0d064dac3a884fb044e157c420879d0fbe21cc0ba93750d56007c5e44d718c6241f26a2cd711a8936168538631215135c631b86351e1d351677e86311df534a607d8e369a4f3ddc1468f2099331d3411384fb0abd044e0898a3697fb0bec51649d589f613cc534494585fa232a3f5c7eb05e20bf44644883807235c2403c94505e224d23e0c9d70f7f0bc450e47818f82201c3c0426784ce1efc180487785a62752438c34104f91fae45b82f713a9044e08986508fbb08b46d146518fba18d432847dd9a523dfa328c6311ed518ce9ba87eb07c110166d3808712b10e4e88e840484a713ec9c48a5483270e64055929e8227044c51b416d844a064a089cd2702da167c392873302261ad41c9914d1b6e07f411c82530c6a1ccc6c490271a8a37821c9c11302da349c2cf82530e661c9435a86351be6409a0fcc93505f625320a9c36506ce2772089c16d1a4e054c43b81131b0a094a089c25306d60ddc1bc83531472251c2c086330c16232c5148d890446189451780d709f2151c0a58683079e1aac441887910e21e7c40d81f90fba21340ba860d02262ff42e986510b620e4c3ed487782a6094c15282ab19321a6c43b4fa7841a43bc7b4c0a305c921de39988cf145a0bd443b8a1c9933167c7b4487790ee32627cad2310abd3da639287330d6628e26fac94d05fe2252129c253236a00d46fa4f6187720c8a79fd33511b9385e70b82f505f6275270bc9dd05e2287a6fac9d705f60bc417e8a2d143a218c4654d9782f22692693d3bf02d9064e27d8da282db054c0c98a3702da40ec2cf87330e4a1ad46938d971b6e37ce51c8a2d05ea0d941ac8a1d128e2fb45144d978b3e1ccc39286b51a4e40ec467914d252607f46f08d97069d378651c894706be28a2693d03b04a600d470a829d13ad05b651b816d01ea37cc1558e15054a3f1c024828121f2160469b48778aea1ccc6f046398e761ce40ec8251a25204f20b6cdf3055638541288d2706a6182c467837906ee0dac6b88f0f14721d2c465816d01fa18e443b416d928e) (ReplayFast.packedGroup 6 0x1d442af884110e6064c42382810c3e188c16880db06a628a434187e10d52192c33483090afd211e1b5931d04d6211a2abc1930aae46061bc91008aaf28e431281931aae1a6c2ab4d579aae298423f928f11b1355e23d8481251e234a2abca352316064c3998d570c4a0b4494787252526155a5e4c4fb1791155e3a5929b1792253c44a91810aad2f263a582270abe20f440b92a917924ad63f0930526d52f261408353145e18345e452a9919a183451f518b89aa0b440c982810c961ccc0c98d570e4a4a4c4a3874b2315355e1b58d56a4631c9439981590d66196427143098d0a0544396873310621f7c18451798e761ccc8df910d2732127c05080391869064e30d8193146d378e27b8227026a48c449d4d278c3628da5fed1792065064e4eb819317f930f627b814d07fe4dbc25f8f9494bb3aa41418e9c832730f452e819298fb25d414a8f7694bb02248b049758e5a1ce43928de31936071e0e38d268c73089c3a8863708f629944478a5c8327186c51b8193187a1c9411e83ed01ca46949c58c7d0c7211446a2886390d6251a0c9cc3d13ae186c51b8a35032613dc4a34333a1e613920c9c975032628d20e3c2972551064e3928db706de1d440e38193128d071e3a887251b6e0d4c072823d0c4618940e341938e4a08f41f680e50e761ce43998333256a052410b84e521da064a199c2270e4a36dc1a9862310c5071e23d91a5021a071c032833313410c2626c932909160c2433352b58e4a36dc1a98623044e4db4431d2a51f2a019443581c710c525d64ba92b3a536256427b8a76a53713e427a895492eb28e4392823d07da0ea46db835301b6095431185c31eee0a0c7dd8975032a4a6a954c2831f754a8632c8678a53728d44a38c9f1476468c43592051339155e8a385571276089c292892b2346256a941d0c5052e3dea93cca7d2346269261ec61b1a79184e3098c3ca4db08ec2b3522da45a278a512c8dd05e628928e5d1cb11b1499604682b6a4bb14cc289525781c61042927c089021145fe272917f09bd493605382ca944f289c4f482ed14b548ce113814b231d221e37481c1910e0702691c14d1a4505b61b2816c9bc7378c14b8e10a45b28841768a549bdb0a5c1418deca41728b41b28946a3e30ec44d151e9a3d23dac1418fb0a3d749ec91951e9852e0a3478e51e585420a2c14a8f24993f089c5fc866d0e32327a8e6c1350389472e52a82f31441333e9d38ccea393501435451c594724dac51451c1802e0054079517da2fa15628c7d2310ab1287e301863e9193287c8c788d105da23228c7c8b7143f502417c82ef143d45c60b1835081b7036c31f860301b535f646589d705de28724a2d0b1052e3dba06dc0db146d054e0a884d881b71c940a989452526036c4a34945928a054c11e80db1afa02244a340db8e4a054c8c780da9bdf04d44db4b478e4a1ccc359486b826a26720bbc14b0f3a21cc0bb82a1017d036e6f78f3f146e18944358def02a6036c2cd8597238245c451a8a390e962d1c514918b25424daa8e0cdef128921ae6f7886b1e7f362451b486b81b6165c0a98f3f0b3618948e0886b146d47061b5918d84d60aba435cdef01b617c44354f3f8e4a1ccc1b786b49a87350c46d486b8c163cfc4eb82fd10d6236423d88d290d70bf42e188d909f621aa6f7c153047a46340a987251b6e059c06d85970e6637bc35983849bdf054c6f780daa31b022c6be518b946a1f845144def8c0e1c9411e83ed0e761ce46be8def00ea01fc08080c3019643c400c92d90789460699c860ca2eb015c23951718e4a1ccc1bc86b48c971e043255137846249926dac52d0ac127860fd85108f33123426c415382a628da129c79902ed07e629483b11b91054e06d85970e4a1ccc8b88db504a645c489b81651c2e189417d89df0ea603940fc815313c507e68b881651c2e039406d872522e9054e04481f902a601d4032873b08f64da40a689e12302328a129d17102ca385c0728625226e094c06d51818462460408542538b2e1c943998a4f011207e41298db58d6636d2129c72504a627742e185f10e4a182c8c5847b10d5462e8ba8a5490d7089c435517f82ba12a28bac80108a2494a8b8c8cf011644da8b7c14b254906fe0f881bea2db144c28681a9094d455e3aa92570fe9452e3a687e0a2931a0426d47e1844e1f828a3c7510abd155e3a88556a28b14bc289513781b6316e2cc841e8fc34dd427d87e0972b2e5462d4e1794de385c896ca5705da288a893cd5d146d43d62d492c28c7300e431c4fa7819243c24f5c39d042d21ae3a8886b0abd119e2af8841107a1f7c40b846713d629923bac0210ee9379e09382169bc3314c31a8fc705a63fb26d1c47b26d5365e0d781a7095135660bb91370d512dae5b5885c9527058c1a749eba6ea28fa4eaca930f5d044e52782ff11a5036e51b80db02260a044ea86350c6227aa4eac28113a92f3e4678a3693d716041fa8a7f20f527562c083f514fe41f431b908e90cf175c2fb885f10ce445c3dc911304951f3687a80fe8c9716c45e741c3947a0bfc46640db9a7a070c06d823d1bdd11964ea898e872f049c1cb41f38f9a1ec412540dd843e0ec443740db8226036c14a8293038634f406e8a5705da288c072880114ea1d5408480890216255c1188d9681bb0a5414982fb1c2e03944008a550ea2))) (q (q (ReplayFast.packedGroup 6 0x21ac1d68ecf0712022c08491b315e20ac419d83a084cf251c1338a388b830834086426784ce28d21fdc047038a185c8f5861526a6036c12a92b30cee1702133c725038a08f41f68db702260fec94e8725047a0fb41d482671b6d1766106810a8b833fac7bd8fbf050621da1fdc3a906a613ec3a68c9f07f649e22dfc5f10c7d15660898a368aaf289452c41c5838a232a281c1f911bd07160e280472411136e1dc8a3a89b31d3495a43fd8c0a1c2a19cc1fb07d9071651c8725038a08cc8a692210752468c51a894704cf0d4c28141c59472071451a42198a56221a0e2c2672566251c4ce874d0e4a0fa41d4914d0432149c09a893b240a210441f81f10f3a1e840b98cf50389099e1a9813106d628d451c8947133a28a43a6814b1bc504c60238d7c8227011c6ae8725008e04c408987c082630ce4023813104ce4e143e04131808e35740988a388327101c26f413184ce011c0c9857b0c5215f4313823d24ce099c098927309b104c6133823d0c221c94133823d07da0ea46db80470c160ff426d8353026229e226dc353193e28d20c9c1930673011c6ae41939472136c39282670326136c133927301b619d406d8629066e059c435814106720e2e3368a3a86733c4c31a8efe866f17743044131933a0ea41e2838b147613ec11385410e9614a45148a1d0ab611941e7814b0d06210441e81310fbe21cc4268339066e1aac35f86c104c617043ed44db8e4a099c11e83ed075236dc1a984db234628e451a8503993e28ea26dc72504ce08f41f683a91b6e0d4c26c8a77134e1d4427b83fa89b328d427b899d0e4a099c11e83ed0e960ea46db835307f5119e27b8c9f07f626a2232c21b0ab6210441f879d0f4205d688a817488c74e3410b43fd87fa1f02202c08b056d0ff61b58db687f7089c09a8de30a4e24ec0f88848861318845864267808e36220e1c35306ca0fbc52b4047808e349a0cac527026a15649178172832714e492940bf9e1618c478440478326011c05f81518116464a089d293128d02fe4679191008f28d40c98047017e251c1be9100817f011c1338193017e044c07281c3032a05444ac8405244d054607284ef02a225420e1c0e50326189423d808b244e253a0cac0db0c46187c089857f032a070c1169147108203943a8819301160c249138958861321cc34183590d5219a4184922712a1070e08980e50326022c0e192271291070e3998bed128d06560c9811301ca25340a8c237010e0432089c1930c3e188c31280db0e66369c0898df50afe2fb40e1815109de294417f88d482a31a0c23d875102a20bfc116835911aa451c4208873061219a43544151879e11ec3a885410e5a182c4688a510456035c6558151228e1084420883d106221343bd84d9032a140c245851514a502fe02382670326187c31180db017e0ff4072857f07f64a6c4ac43fd89ea369a05fc267008e02fc0c980db01ca188c30f857f128e0fee045823722f24a2a05fc7510326187c311862501b6182c3998da7022637d42bf847b011a2fb499b91bf03860fe424d86590d0602fc1ac822d0c4a044c23d872d0e4a1f745fc83a918f61c2c386838f8896107a05fc8d114a608ac06b851917c9011e27b819304ce011c05f83fb01b6233c1c786350c6e022c20f8bcd21850fee1a99100871f089c3a8861f0c4628a40a58f950e5a1c9439986b3145a1f741d4857f0cb619bc1d68d2f10d502fe0c980db04d60dcc15a82af010a096a023c22702ce1d44133862507f625b4231936d08ca011c31b847b0c72293c0898a65147e019407280bf021a21e443d8231108a1e7c3f989a1242605d40dd87f4808f059c231846507f64db4133896d044e1d442a081930502187c311862501b6182c8a38f95108220f43ef83fd14b229b4523857f07960bfc3ee86852652191c023884d022a0e3c677877e87fb059c2318465044e451c420887307f64db43a8826712da4a940c982810c4a0b4430583fd01ea011c3bf87d908ce1f8463980be88cf089c61e8a4087fb089c8a3884110e61d444b68c3d07f9118e30582d10c4a064c140826707f613541fe80e512da1d44045846308f6043451f82310296378c4d044639472182c168862503260a0413383fb09aa0ff404584630ea228a498187e087fb369c0e1835f07f9118e13383fb02ce0e0a1fec2270ea215046d3811303861a0c6d184fb08f60f3c0a591470fc23e54420883d0c96012400f8873102e2134306846300d602fc35486490bb21dfc2e085bf0f590fee133819304d6036c467808b056246cc08443018cca15fa133c2672302064a133ca350aae18940c98d57108e1c9494983db05020b4430585410ea20c04536895914ca263c523814d044e0f3c342855f108220f441887df109a136426d848b07fa0fec23388dd04ce36dc1a9938688cf1504396860b01ae32ac3bd84210a06065428a8a7086031d442ab86250326355c423872525260f6c14082d10c162f2407a8db706020d4c3e88787128e011e232822726da4a947ca801f00d6011c025804908cd2f263a885570c4a064c6ab88470e4a4a4c16892a923162f22954c5410e5a182c4a78949112a25441e781510d0608ac06b84ef0abe32ac420883d084220c4426877b09b2140c0ca848b0a2a254a8c5c7510aae18940c98d57108e1c94949846523164ad4514518b844e) (ReplayFast.packedGroup 6 0x55c0c44adfa27a04da56ac59727f61822549c65909452a4629c8b9e951b15cc2bc8608951728ac5bf8a3a94e3177c3044a6d8e5a1c8431e492f865601a2409c23b0f531d842fe44938ebe190a216c42d102a204c00584930f510e2e16f89a685e30bc41c5492d925e24b2530c587198124ce0ed893294a71b348a24a518b1e3212527c7612711292e34b8a92948f16ec6f24a4182ba31a251fc3bb26a1289e2d9857e944b13a427b895093df278c4ef89d913ce24d46d189e493b73d9c7d68e751fbe429c2c482870d5926ee4469211099212bc78249a780aa25ba2dac9a713c9095e2cd825684f316d413c492f925e0bb417d8a98925b24b450249b193ba24d41b289e6935327644f1893526d6279a1d0c221026a0e824d3c9db13bd268653d8957134a29d43a68178912f225c52a409d813a4af24c7c4b3098a42e24bfc4cb098612c478146118c22295a4bed1e51bda37724bac44d0e1125ce2c4858f0b2a423a4b8c0e523d525be2da827a92bb0a1c961494f89ba1452499c0390a3924be57a82f1151924b650a82f513dd23ee1ac89708bb30b7c2ec48f7a1de0642472d18900463c3a3efc6650fbd235699c92cc919f0d7c56a4887a08a413482f90611cca330c7a346c18d82221a440c97f09f2233a360c3650d81176e2ed888106ca25ca467c4f512f5229e09a89b0912f225c4d1489b886211ca44bc3ab1495222e0618fa688c7118c85e41c183821baa443c9bb06ae24ca440c5db15bd169e3a684ef12de169a43dc205041a02c487748779cae03dc6fb486f809a09a2434c52b24c121463a184fb226921268fe857e90373a9c1698eb48fe3126c20847efa04e1a7c81547e1a04642ac35090a68f9b1f342ae47df825612a23eeca3911d60d9444c47db91d628e41ac88e68fa3165453f47cb8f96226c1b2835f11ed1f2e48188a706ae23ea3e0c8f5076222aa3cfc1fb0ac91e1e3c3879f15f20bcc54d479f91ca2a423c3c78712491e763ce895d113a0bd444b460d8c1a2bd447f82f715191e764be88a505e6257a3c3c8e512051dee37283b48dcf39141698e508d8b18dc44046c1925e0d6449646bf835641ba1f0c74f07c119f62d984108ceb414c31890508c97192c31b86311c15192e70486351c29192607384728c8f361431b8635218511963a8846480c7004c006827121e2018a2e0c1fd0b8118e699c92128c4f16ac7d4461f8442443a308c9b707562ab22afc73b0e5a1ce4392855e8c1b2b3c17a8a848c17028404f82168bb3179c165455fa3c609fa2acc1fb25e91476090813c89b7005c09f431986be0c62231c6a121810ff60fe85d8875b0d9427c8174874313dc293918e872314740cd88e0871711ec54540ed802603b494f4335a80a1aaa18cc743043613e409a866d0c19071601d912e82bf1cb4392870b08a21c3206dcde303e204d490240478ab2036c023808b026318fc06fc109010f113c20f4047808e021c06d91812445036e2ac86170c2a021c02380db01be20b4464857f046e185c30c8089083a0434918925681bf04c406f8725271228d206fc94702be156431f927109ee037c4eb415f8ab2021c30b8615008e036c3928733038a1ad40af865b0afd09061768a1c838b011c043836f0389044e40d87f081bf31f41508974810f021c0898725247d021e51c80df0ab2044c023824109ea472c9168087249e107c16dc44f0c7d090651a81130ab2037c30b8615008e036c1208a2d244628742bf822d05da275c16d8a290d064a741ac8bf914750b6e043822f0e761ce4399815706e20d348f08b59063204ec86f846284cf08ac23e855e84831d34089855901be185c30a804701b61ccc1208a2d244615fc4ce8237010e149c49d884110e6099c1a983591452055c9448189063237340844267933a1d34396872503f2372451d83a9074228a434186a90cd20ff2120c047038b28b450e82ed13ad037e51c80df09ea28d206fc11304721c948a680df23460e2c33e855907da0ea41b683530c32011c30581c51476149412041c594c2290c53c8a4b0a8e1a0c3a18cce81bf044c2ac93a304721c948a6804707da1864305873304ce037c27a84eb038a29a206fc99d06da0d4c51a8a1d145e275c51485410e9a24ec11083d101be097c3418841107a2fe43ef87cb109a136c19a82db072228aa133c1130ab24e8c09841c5a49e02249cc8b5b237d044e4a38a39038a044c956855884831d0c50e8a2f145628a41e885470d8a1a0c42886e8838715ec2be86268227044c0e292730482011c9114113838a090408986170c2a011c06d872d0e4a070a0f6c52d0a21070e90583c7028221ac33b838b1dc23b3c1d682670705044e089804714ae4ed44d281c311b613e40f68175826a08941d8852b10de1fbc3f8879d0f4605d2120c1c504821842306c14b0d0647220e2c947038a28e22dfc1fd09c507160e2929d0ab1119e32d91de87f7460c12b803502110e861d08c3f13390e861d486170c2a1cb4133c2670afd07160e28a3482bf0d341a5815f04f5099e18b83a119d20e8a0e2c26707f625b40898a37038a011c1c18677071616fc95384668b7f05044358ece88cf1d341138a270cda14945fc888b0e3220fc43485bf0dcd0fee0898267146e18540e2804701b61cb4392838b08ce4a9c0e2823107f5119e1c5867724161d341e384670282)) (q (ReplayFast.packedGroup 6 0x130c69544378b0a36443278d3082a3001421580a502a2147427e8437096e130c6bd451d9a0212c467d44fd82a210ac3178bdb09fa10fc6a644fd885618bc5ed8005096210fc6a344859046120a21bcd91096235fa0a8c0050856029431785850a8e15040a8869f0906209441088271066218442d85c50b9a130c2b682810be61b8421b8413235e12145b38bff185d12160028585085618bc0a885470a82120c41088610d3e209c42d85c50ada173414080a517b6209441985f30dc210dc8d7844d087e306c2c08b9a886f1a7c2a2854109fa059c26584c31a0e2f4c3b98cd682a30544002842b014a34043178bdb1a9a357c21f8d9082a3001421580a51a0218bc2a385450a8200fc090841316c62f6c2418aa117fe35344148ba718521e4c8cc80f9191217b40578019081e102c16591af120a054457e40a58c5e161421b8bdb098e207c410911d0ff2369c269919b231212ec00d8029174e35340528d2b17d22d8c6bd812100ae0062215c005090a10ac68a84c71b3510ae2428005085614742228bab1a0213346c8451d8b0a15142a0845516e21a7c2638b9119e620ac408880d1066200c41084fd1b4e278426584b102ce33b45a78bd319f600cc28e85350a7232e2215c451089210ac5d5c4c70986341a215cd01085635325b8cd01174e346c6a64485890a2dc42278441174e3534415880d100620844f08b6308262eea4f0c5470a8227825b8cd9b090b00142a385411756130c6d4844d087e2ed46ad882b101a200c4108da7090a34ec07c841316e12eae227844b088200142a3854109862eac6a8882b101a200c4108da7090a34c407c841316cd2fbe5f784cb1b21357e26184d117d134fe2f0857e93c303e4242442b8b0a151c2a08d8b0a8e150c2a08003085627844064d1b805220ac8a783f29973151c2a185450a822c5c2038b0498231d6c2b04bff8c5e151c2a0848310521ee45ee4bdb8a8e15046dc8483104220325ddcda71a552a862a385410886120c6a6881f223e36e2327c5a91b4e1a7c88e8aa08b03151c2a0862f17b6120a214c3f50851126688f8ee08853160424c864f0852111467944298b3630442148d0e8c9f160424c85470a8234543278bff103e2eea5ffd11f1b72111c679464f89321604002857708ae193c6804bdb90521ee491d464f899612c45e9864f19f5160624c80051a0e130c68044298a8e150c2a086370906207c413911f10b610a42b685fa8933001424c84cd098e364221bc5470a8210da24cccb9000a16042a3854109322f6c01484c707e61fe441084830c5e366c2cd8c2897b7001425d80051a3611440028cb91a36131c26985470a822f6c241862f1b352f6e2bb85810a8e150c40f8821223e1fe41f9800308562ffc5ed4d1b898e2e9a24cccb90c6e1262415c5470a8620aa5edc44717b532e600284c71b292ffe26384cd1b2235ec3278d4c977718d42414b77814a0062444c0a3003100166d08d1b000a2ffc2a385431a7e2ddc65c881f1052447c3c98dbd177603e4444882b1abd222621f88891b5936f62278dbd1b72110c6af4db98a8e150c2ea84289a7f36e465c881f223a368468d8da7082634fa6d3c5470a8a4f4a65cccb91b7136860028bff005a151c2a08db90b0e362e1f987f913c320844f0482b813210aa002c0051b7110de3178482800b001468d84371abe20ac40f8cb98a8e15044f0c637090520ae2a38543223e10a421585d5013236f42278bba886f001468d843f086d10e60908018886f36b40028d1b007e151c2a28541105610e421b843113c22bf48798da1095a362c24d884987ea21224f0c0051a3600fc2b08df5173e158c390851d13c120ae6d680051a3600fc4158da11bea2e7c28e84ad1b1520ae4158dbd0a8615046dc862f0c7e2c9261dc7650ac120ae00284411a3500160028c3b0b2a151c2a08b8909321fe4410848505fa29fa24cc5470a82369a002c5470a8615142a0803d1e162eec6dc85871e0a2ddc31b8483103e208488e911f10561fe41f98003000a44242158d3f1abe015c05280190242047c6c58cb90ca61262785c0290a8e150407d848510421fe498d8db89e0b03f42a38541090a20843fc8c471b710c4632983109e071d741f442b9871a0b4c15c4ee18baa10ba3d5c5950f55168602085a104b515763a8855c9d6b120423f8abc9ca308b48ab4e15847a4a42705c66f0ce20c22704c3d70d1a1cfa6fbc61b092537d611d85629bdb434413f4de58d2613921cdc39b26891976330865d0e7d37763b392349b9331bc14b87b30f9e0c0a6d3cb891b4e120a0f9c1f30605369e41187fa9b47195c32a873e9b13167c33d4ccb8d9e0e9a36bc3a3025a1b5c36984a29993332c66482169b0b1a24343857e9abb1a0427986aa9aaf0dd493f4d2f8d16349e203913b19eb083423b4bed8d1a2fb2677c61919d31d943214ccf829a13cc8a44cab8ec636da364c6cd0d921cac41d867122fe10343654c9f8eae1c2263ec40726c131ee38381e298d319bc41d4c3f8d161392038c4a10a2901be038800100dd22e63b0856085e722e44f888c505e6281a5f2c5e1087927b62db873e917b0aac8d748b9917a0bfc17a88b8917b27b417b88bc979304ec09c83d9242e085c0d092aa9413006490b805505d5231e50488c705fe28625bfc28305263e325acc37121c12c3662593ba95eb) (q (ReplayFast.packedGroup 6 0x35b463f8bc68a8f299c5d686231a12151c6a984411b5629443d9916919c6323c2eb858f0bee18d46b645478a8e16240344547975a02642a38b690c4634242098d33004e092c3db80b708521ddc026864f81a601a2311cbad0c4636bc60a8d81097a02da311c4d309762fc460c8d808be74c348c44547975a009c14a80f70a8e354c04c80b90a72457a2a3cce3191e1ab42ca858f0a8b34242208daa8a7315342a7804900962302298c46111a514be2278daa8853045c08a8cad194236021f0c09707c215ac2b487c505790f8612582350f5e15b488b82bc846b275412542198a52088499841f78d16137a0fac837105d07be1ec86230e7d07b64fd8642814b088492d40058be600140f680a50a5a14bc2ce85630ac207ec3b093c50c9d029600281ed0b3a17cc052871b0a8e150c0fa81ef0e2e151457d81f723222b9433485370a722c2c4e08235085217f43d489830e4619cc32c91be83db17cc8c880a5000a19a438d85470a8607d40f787170a8a07b457d8ae503ee145c2988b0b046a1ea4584853913820ec4214821907c2260c097835302b247e2298c5370be508d611d8983046a10a44e041f78a8e02942a185f323222b942b18561047e1d9448382ff160d07b62f9800503da165c0fb853103f607f411d86c10ac2193c39187210a261bec24e84e508ba107c20781508d8314b42f945318a6217ca0fbc5f303ee14c6296856283ef001405285470be614c420f8065232226f42a289bf0cd21c740f781f70e2e07ec11d89310efa450419a86c1138e13e46ac477d8a8a17cc29880a50a8e26fc24e852d000a07b42f98415083e015c2cb85610e42144c0a8845c8df717cc2979191014a0014334871b0a8e07d40f787170a8a2b8c5818429130107b62f985310a5e464405280050e36151c0fa81ef0e2e151437d81ed15c61df44df45318a622e7a3becb030cd210a44c088130ced07b600286550cb2195c2f984e3040a07b237dc5f30df614be3ad852f0ac11bee00285f30ce61ba63b08db48c9f144439085608be715042a380a5157906b60d687a282a300c45bb40a5814a193c3be85f30dd202943928721000a19a438d81f503de1c5c2a285410f3e4c842188c550df644840a889cb0ce62c8c0ff820d27f21d8c358818d15de10a44c5479f8be60294002859d0b2e107c392872108623154890845701ce03ac9a5477d959617ce2a185411592151405287650a861df458c8635000a1e7c2cb85f28f3f02943ad879f0d361ba433980048f3f02943be85430a8a150458b876116351df632780a48dd708fc2b146e98efa1bac3cf43e18dd21fb41f0479f8a8a150c56146eb814a001432c87250e46101c375477d800a196405287250e4210c40a8c47102a24482375c81108ed14d61b7877c814b029429a85430a8a2b2c56145f38c6e36ca2dfc37b04720faa29ac0a50a6910a61d8842889b71a2c89d40a58b7e136c05281ff0bf916fe2df843125f116fe052820d0e6611bc27244298a564c5c43440a5800a029497e84290cb210ee20385be88531ccc203917e824b165c69f40a5a1d61cb405282050862253c23940a58e6644ea002c125014a36d42f980a5024a10a400287230e421e7c2b181fb03fa144c28891fd09ca103c21d86ea8f3f049429680a48c9f1c943918d268be7029409285470a8a17cc327876115962c02327c0a51b6a04922f9c0a5024a00142a385450c9e19b42f985610bfa14bc0ff90eb160517ce002866d014a04942a385450eb617ca327c0a5024a1c946da45358a8a150456240a58a8a150432780a5080e2b12052c64f000a049405286eb0a8a150423884730e66083489d8ac4814b207c0028429024a193c41180a50a6a36542658bf48a6b10c401f81210a6a1e7c20580190a3a4c9229ac121007e14d40a2481f800a029440f80a51b29208e3278125081218842188470903f12c46c147a38352006221dc49d093614242bf843b003200fc6af8bee8dd71bac26384c30962341c2848cfa8dd7340425d84cd1af614246c84151840e11ac28a41258a8e150c2a28541024a054458b8b05197216fe27084df041a1ccc23b41518a8615140b081510dd62c7219ac7a90d1616fa092c5430a8a049419a87a302c22c723d1c1250a8a150c19a86eb800a1bac3b0866d16351bae8c885450a862bb438d87170ac24e2491e8517121e27241d8881f0f46221437582ff0be218fc58c481f8a86151491f898903ea07bc4344335824a054605280050a8e150c0a88407157505863ad85370ac105468c885470a8605440fe81ff047608d42728c3f0e6611dc5728b091306270409a84f9066905463d485fd0e461c943ad84e519ea0542092c429000a15042a18547160a32e49b08a970a8a2c5c6058add182e207c106812521e6058423b83f70abe105c86680331426097c907481f9bca44ec399868f08e210cc2bf4811841a139a3cfc47108e61cb498946d58f4e48ea0d7c1af2529193e2a08547157917ce5658b028b031d6c2c041518a8e150c0a845818a5e1e7c529451d8da21b542bf44fd8c32448219ac3650e3a07bc0fb87170669136e2a18541159112160738476886f003c26d442b8eb219020a8cb090cda2c2a052c0050856029431785470a8205445ed84fd086e14746d3848510091476676843f1a4113f631785470a82120c40f911d1b4e) (ReplayFast.packedGroup 6 0x1c3c22781e7057502f628b867b15a2196428c85111599026e1d487310e52367c04d8d8f0e1a1b8c51d409b8012095c04d8d790242367c2c983d507ae490c654864d07521cc439483d908962d146cc870b174a1b84557802722860f245538a8906161ebc3dc8261190d026e6cf83a90012095c3988729096e363c2258cb71b31002604d83f1001232a440493c32422367a004c0091b3202f4059809b057233746318c87071a098a15cc3d5040208241e983bf18f60f02131c09b17ce02f405983d50402082466e81e10649026e0048d99180e026a05ec0091b32026c9de8ba481370fc405e8263174a0b5c04d42638012366405e8c63190e098c3818c27005e091c1ea83d3078606c458687aa817b098c61380bd195200bc2ca80091b320f541ec8cdd07660ae412787b70f220afc64385e3059e024405c80fb1acd0afe12787af021e445c04b838d057e2a748dc856f1af2352c18986590a12044425443b38766309c05e8ca919ba00246cc82630b2e00bc2ca83d9174a4d5c643838d153a35e41dac6590cf50ece61380bd19523374131802f0b2a00246cc83f107b21b6438082b9174a026c9ab8b39190e1ed41c687e7153a0ed46bc81b116b50ae66c78c2704c600bc2ca87310412093c25a84cf0f6e35e45f38791275e1e0c28993e9190d098e6cf8c27017a32a40048d99048e0f541ec826305722e949ab8c8705ae2a0466e42d787aa0f4c4dc42b9801236641ea83d3099a363c15c82d719b90ae625d8d79024202f4654802f001236641ea83d922861ebc3db91170f220ae464385e3059e003c0488caf02890ae615c824685af07749d8426389a62f9a05ed3c31af2202425d8d9e80130f541eb80091b3e02f49db8ca8817b00246cf826305ae02f488b87af076502f613180091b3e02f416bcca7184d02f613180b3017a321c2c683f1048a00bc04d824f0f6a1f9c16b81b103b2076c66e8d8f071a1dea16bc0bd190e1634017824f0f6645a413180b307e2091404d80091b3e2e1c36c82d719ba0e343728a9d2372363c6bc8d4b0a124eba131cba504c6309c014858d22b648ea1e4cc57222e1ebc91d4263974a00a405e8c870012367c2c683c90362098c66e81b7258e2f9a131c24707aa0f4c1e186d9170e098c42f43c9848e4eec3c58263a22e083e1698c38817b00246cf858d048e083c1ea8213040208241eb873707b24f9c6a585d504c633742d783c90362317c5d281e10132108c05e8c270f1648dc88f842f09fe16b49d78cc909c635e419488528b5f00a462f8ba48793098c66e83d907aa4f9c6a580091b3e1634123820f0426080410483c918be2e942118c27246e16b46648329135516b6140824705562d8402480f71a6d108e04c85d5247649ac3d787b7223e1e4421780bd09fe0ebc9d78a9d1af10f261318cdd07b20f549f38d4b17ce317c2c68ba5013206dc457426387b20f549f380091b3e17c41f88c5f04c60b5c382845a84c700246cf83d907aa4f9c62f8263040208240f1870518050b5e1ea83d30785098e0048d9f0e62082416b85131b1e4ebc25a8d78801316341238b3707aa0f241ec84bb1af24f0c654864d0d8e309c0178009190e4f9c62f8d4b174a175404c8623247649ac3d787b70db61b7488f87ad0f222ebc2d885af0b5a02e406b884e80131b1c613802f09a62f9c2668d8f097635e409093c3195219342c682470bae093c3d79117021e1eb413184230012459a131c24704c630e43d146c7897635e42698be7024213346c786c70f472d145d246c789a62f9c2668d8f097635e40908c3719ba1b849e18ca90b1a1b1c6a593e9190e2e1c87d8c568d8f134c5f384cd1b1e12ec6bc8121186e337401486e10d8d1e7e2a692ce8efb039489b416382c61a5c8aa835104d60e22369ca3f07461b4c33d4439806610e23bcc01700260c8c18e90cf0af6450489284108eef0e241a7471d8ece0fa238dc6cf23511c5e58981088df70ee41f6427984f2190a36ac5730af619ea29ac7630a691b061b7868d0d75188e2c7862286231f7c5a6411982320c4223cc11908f20c42356c45517ca117205ac027049e312c05a4673914202ea311c0270da91836822904d08c241222a3d14121d915161ec87650c361cfa29cc3d702b6379c297c68d0699109696d81e0870302340c74325836e26b2186c58f1016294217ac35712ad095e12b852f05ea0f541ec8381059215f41eb82c7002e0c9464e84251a26173c123873b0e52343431e85ab1786160c5228a4d061a217a297c4251a261de41e984250e761ca431e8a56884b318c1c0c38104af0f6450e4229844a08a4451406b80d62da40348d6d0a5e30c439c82150e4e1524101854f0c8618dc12b82a70556022c175914d1a86183212bc257084a14bc61891af230615d4539845284af35b403486370e721c9c321852f186201ac5b48035042a095c1538c6105d610949ab8c8f08530b4c51144259ada01a431b87390e4e190c10a85490a9a080c5d6810b01f6247c2a3891280d714bc6188491003e14e4032842900d22fdc6b68739042a1c9c101854b0a9e190c0868637054203f4484806b12321dfc3c4876d0ffe21742128c4717b215146a9454789d2364a297cd6d00d24f3468486231a66104c5b48bdd0f6645a42a384431aa6320c297462394ce01a42a393cd1a12110c6a9844f1b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ec42a885d0fb21ee488d824a84af104c0028fa305a6024c83e86370c7e0a2401a82571ce603ec40f89f10116238a12bc057006a006420990890c7e37cc4f8808d0556257c80b816f0d4e3bb44128a9a82a300d48648018816b015c0188888800b02d404986310b0618fc144841304ae16ac2e3885b10b2209c8b480051ea63d5c0a88c831ea100161348093051218c42c180b504ae16ac2e3885922d2104c02b8035000a006483c80af190641d2134c289012618c405a82570b0616ac2e38855222e1f6410784131e5a00147ec420f85a6175c88c8007057905462098f5300ae0544717916501f63cb424480af0aa2006404180851665001604982890c62160c05a82570b56171c42c916910aa445c209805707f200d400c8091000a0544051910b041e320c8b38334841f41cc1878fd6800b18c42c185ab0b8e21648b48855222e0014737820f1fae02bc8b99072800b024486486310b0616ac2e3885922d2320c42e87d310b6209c3c888550fb232ec00285d30ba2175c7268c7501f617e424380b909120c1418380bb08d200042aa83b1103a206413487f30e3e0cbc3fa42578b06104c02b8f9d1f3e3c6401a801904ae173442c916919063e6c0578f830bae32ea12bc6a70d3e3e1c7d2811385564eb205ac0930c62160c1448113016a092a089c05708260a240498113006218c42c182571f3a16ac2e3801910aa028c88b8fd705a6444a12bc02b00ae104c1448093022600c412b83e302663a9400c809f014205ec214c0c502790f8e20985ab0bf6215442c87d922d2446c64182d3066b00c402b81510032028c7ea41138b06044c637824b1c8239bc00d85ab0bf6215442c87d922d2446c64182d31cda20a472641138c62160c05ac7b30e621ec2049c28908260fe419a8973016a29fc83d8fa11a16343c8478e7101f618d4049802714a20f8c3db87b30f4e209c3e79169090e0c1418385f908d2044c06e40b588260cd4144805700620064051842920f63e8484780b51fb510a64b98a7e866b0a242098809105e1b1c19a80a1001e1c34051863f106620dc4158fa108523f6a41bc63f011a02243f5483381463eec2148fe89057028c00784c902863aa42148eb68e1b01a4323870d0c6a423c6d884af0992130485d8d45218e208e0bd89328e1b01a441146c780ae4e5c415433580d2003c19a86470e1a115c05780ad1bc21b1c411d07b1ade208c264817b1a891b1e31a80fb211e1b1c7f64823a0f61324411470d9d1218d473c43358c7e115c22e80af066a02240458801166627c47dd82d31fd10cd641988e313e21c34046895f09f213b427b8a9b152a2a643b0868b066a0aec359483398a633ac72382d31ca520be209882f272a20aa417c41300ae00d49ca801890132024074882b006a485a415c41300ae3d647bb84af09923dcc21c8e9c904b4b1c35c48238286351240fd2171013011c175470d8e1a429a144c4131012071c3f3881f10460a2414188250f1520a60578018904b12bc2648f730fc63a72411c81f10123c9420993cd0fcd207e1468809052e071c20987e7053e1e2c25784c91e3e3a343f1c12100661f8a408c811051a0a5c79348119efe0a0c7e34809850243fa0f6c75f03d91fee321875f0ced1b862f186e08fcf1f9c78c828d1eb11f9e14b82831f411ed61468e3a85db21f417687b48f8b07fc17542ed85de0bb448047b591c60be4547449f881a057424f47ab8b8e16ac7c5869f1f211ea62c38d04893f138c24f857e8f47161c2d58be28f171e0c78a828d1e791e0e14b8b7e824b1964092477b8ff21fec398d10522d234442e346738b0e03ec339470d81f63a02372c0fb09111b8e39187330c851b8634e82c9014e0baa36ec45103c91b6e5f58a088d8f00a404b80b90f161e4c88b87ff057a15ac1f945bf948e43b49249155243116be7b386371eed16b63e890788b270a7c1498f768adf433c8aa45479ece0a5c85345098ece133e023864284a713cc0a68253199d10be30c867c884702340a143df81ca0baa1e4c0e709f90ece0ac83318d16138a192c2c125b90c4e2f189668617055c7fc42d7808e18f216ac69722e1025639083e50dfe307a049ca510f661f3c3db87910f5e1f642c7802701f618d41f180b9060a0c1c18680070126025416a821f07be15b42e98269065a0cbc8bb42cf8a8e486215fd1d90b910aee32c9150857309ac17542638d1a355a130c377272108263b185be817b15d42be867a8137026c04680891175026e44c808b126d00260048d9904c2309c04d8ba518be321c1238d67016b163c14182d30c6a219a04dc0091b32098461380270412091c1ea83d9050629443d787b7222e1e441078c8727ce4f3c6a540098012095c05e809b19ba0f541e98c4518c6321c104800904ae1cec109872904020f646cf859304c6159415c8a85089e11045d291211ace025c05a847d15050ae663183308413026c66e83d507a62d5a04dc00904ae080410483a901364f1c15d42638012112c12b42618012168412b409b8012095c04d80bd8b42309a04dc3d507ae490c654800904ae026c05e8d8f0896113421f8d99174a352c2c78027084502f60048257013616741d487310e52080410485170aca098433d80bd0cb21b946bc85111b32113c2208ba503ce352c0de850113650986004825707521cc439482010412) (ReplayFast.packedGroup 6 0x5c20390ed228212745f28343093e165c373853d08a91cc64d18a5512aa05d453c471f852e3dd2373c83b07111b1e0458a4700fe015c2dd91950032011c92f8beb015e11d48d2808b21da4504523805700fe00642dd80e5011246549ed806524be0b0405a823f04620d4c37386c71bee0e22386c93513c627744cb89e713d213ec0fc46e78dce1d4c17d89351946278a373c99f14aa25343a881788d8f255c52689a514ae481c53a46c183b62e7a33ac82d02c9194699382ce8c73283423e8a148ba302344fc45c788fa4daa06ac15d0a9a04a406a85fc8b471d8491e4555954625ac1ab8ab489ff3d5c7b884bd1d3510a627b8b1e8007104c001842907c5126600b8142885319449e68428890f057419844698d761d5c33d445f8cde19c42bf4429885218dc6b84429a0f618d484743e38c7e28da19ac7630d810cbe113868306be2fe2001cdbb0005035639184e280073f8401a805721fe0234153800301aa0cd43238ffd07c60cbc4b043e39ffa005c31f8a4b06924a5c08f85b71a8a10440b7932b0f390cd606a90ff054e000c00b8fe1006a18fc02b833514964a5c2db8411079b4cac5ca4335866a43fc0468fe1006a18fc81d83cd03ae096a1e6d0ff011a18fc19a80d505ca13e44ab43359fc200d4197430f958e2b3c278896a81ab3f8401a832f006a3f8487f808d054e000c18780d5232218fc12d899503ad035631f88f312d6464400b863f07f22b3c2a0832f2076292c4238349252e0c54391914d0466088c4db8a39155a2b1c54383cd0332053466780d50edd0c3e187832fa39e1ae2187c25b0b3e28e43238ffd0d4e40f43518d38860f231c18382fd05f6240a183c92505f22be2172ca591b4a29ea05ac129016a042a15dd0d30ce9095e27a84e9142105463458697070904fe3ae8b8e812740442589018800b3bbc2618ee880070a24049800504ae0b94183858714fe18dc0a8813f0982000c71c8f23016a34141698f32800700140a884c7099212bc12b82e50512024c2c3813f0c6e29fc183877b2336000c1878e2b1c7e38d470c85ab05764ebc2e38e3109fe126442a430f800a054426484af04ae0b9414480930b0e29fc31b813f016a0c3c2eb8bc310be218488b87d9220a083c2e68f1f1d1a1a9c49981851e290c3e5a28e8e85cb024c12b8637027e00142c3828905ca3c9c2d585c710b61ff46608e3d016a3cd41698d0485cb024c4258004857b1ffc3dc883884af054409f8093000a161c14482e51eda3ecc01785ab061e171c5ef8ffd057a095c3ff42bd857a00c426484c11dfa42b40c29400861f3db40178587177d0b962c382890c622adc78e85ab0b8e215442d91170fb21ff41078f2f016a330471941518c8e04fc04980050b0e0a240a88f791f7a00bc2d585a284af1ee412541518b0e0a2453f83071e4238dc68282d3016a3cc209fc2e5011a095c0a88057006a006400280930512104c18783070c62161c197919b005a04fc6828e4508523a9a09fc6e7018a04fc40d432f8c621dea183c6310b0e1dec66042e584ae0544049863100ae00d400c863f0512104c1fc9395060e023c061845708ba042c4008421015e10d428b823d142a0b945068a0713e218e423443078826015c01a80190c7e4e54044832f05ca1faa12bc151000a095c049863100ae00d400c863f0512104c183833514324e541f18089105a0cbc17282f287c7023c5278b32866b161c31882890b9a216c3fe84c7098212bc264919b104e015c209808d01160aac19a8d0505a20f8c22f84f709d222944c6847d080e261222fca750aa21d8424186bb08be108e2db868b08210f8e4ca91910f0d0cd65d88e4b1d5a3ee44998fc4860f054400280930c6200d4353869f21fe0aac8e7858705123e443d58d0510b60b4c3fe8fd1198202d472e42578126095c1838fad0d4e1a7c7c481131f690c1e12b809302a218c402b8035003200142c382890b56171c42a885b222e1f643fe820f060e1a9c34f84c9065e3acc7f28c2d1f990cbe209830f816a432212bc09302a218c400285870512173442a885b222e1f643fe82571f5a083c183cfdf016a330473a425781260544144800500ae00d400c8413060e329c31885870b9a216c3fe82571982390a12bc6310b0e173442d87fd10aa1f6422b80af07e600a412b911a860f001404981510c620a242c385cd098e21543ec91171f6a16ac1078fe5016a39f40148ce684af0b4c7274151812600142c3828902a23ecc85485ab04ae0c1c2e4885b0ffa0af465384c721650c1e353869f1ffa044c8594257812605447d985ab2152015c01a8019000a161c31f82890b8e216c3fe82bd014637cc12b8fe30d4e0b4c81482ab13e10af62c38cc11cf5095e14481511f66015c01a80190c7e028c6f98fe305a627c454d8ca705561ae20a8c057006a006404980050b0e0a2431b815102663ef415e85cd10b61ff46608e490142027c12b42bd8d4e1a7c7c781131f95095e12384c9095e13047558fb710463f0a0a8c0930c6e015c01a8019000a161c14485ab0b8e216c3fe8cc102a2028c050809f1a0a0fcc169802d192a3ae464b817b0285054674180350992131c7138e8b084648da002c0930826015c0028fa320fa16ac12b8fdd016a39cc13481511eb509a62fd92c118dd095e0498413000a3e8c2d5907d05120b4c12b8f5b12e6)) (q (ReplayFast.packedGroup 6 0x26ca1c6c38d0f8d24ce2bc927a926318c468b49258bc61c0c3044919923228ca48ec5490a9e2afa48cca350a3628ea489ca370a92153c487ceb51195242612e8b2f05222d0a483c5190a3e14844e9860513a12416015895c894b15342a58111022e12946c6490380f20062479c8f30a9228d2479c54b0a3228ca342c5251239013e0a6882880970124025804e82a71a140a948e38bfe180c2bf48d380624bda463c8c709ea13dc4a148c7927e13e450b48c3a69e047c8738263028523067f781ae915f11fc87c4523936a148c56448a78d9a3da2450c68b0d6d22362798d2291133c1c6e18ee8910b28944aa84ed14d1017e02f8b7490fb4bec0f14875a5b6078a2f6c0af0bda0b2a426c0ef00311fb623f88c288074ee42014447a71e111c0d747b78d86146c426883d0ab51e0639987250d691bb601f89f28b9b1e043db45cb8c6e03f4037878910ba15a62e685690b9506d600f81b48b6716cc4f641f583ea123206ec3b101ba1fb437646db80fe1b6c08546df8dbe17e2429c52d10e9065627b8194905f130c41746dd87b61b722a2c1a710a50ae630d82b8845b1b3492e4229845a08a20d4c5490a8901c60d480708d0f1a1c634439b81460e6a437c227187905de1ad81768f9b08ac3e641958436065206dc74d01b521a6265898e90a3086c428463386ae18ca433d249220d1f1e32987c715391c560ac8c3e8ddf332c1df41f583ea0672376c6ef0e2a1bb2429c315074d213e1d1839f0bd62bc224acd5d092a333a41cc56d17f520de2d58589050e1722419c1ff040e10fc22181e28f6b484444689bb0f6920be26384b12105130626184c1095a4212415c5210a56149c59443af875e2ae2179ce63209e06e476b42ed85da0bca246c68509191d1e346834e8ab71d1c2ad448d891a054a414c2271f2920963ae8db690470d9c51c481f81ca0ae240ecf6123b5206e2599082903312b4772480b84fa0baa049c093098e12bc8174809845e07843fec20503191fd61be83808fe71d8c91043cf86520f3c08c46e78d7228e21e7c7d70f7a1eda1e5c6b927f90da61e783cb06d11b7637386dc87c3009c1f0424b8042163c405824a8f8b1d8c1f447b78b6221ba3dacf0d097a42da3d5c6b50f4f1cac385479d8a5208843a384e919024b842ad4771876e1dc23c5c34304f91e1e1198dfa86731d741dc833923bd1e0e0ac84e08ef708140fe81e4897742d484384bb21811de630c84708ee3435c910475399b2433c09381468cc31984251473186ea4bc237dc22f26cd1b9e1d893b28dbb4f049d946ad847a454a34ecf4b051a3c5a328cf8105063f222efc17b03c517763c1906b0f1516fe2df82830f6916fe72382971c5511d63af84ce8717165c30443458bba177c39f42438486385a185d19102c90c0617582e703fe1bec37042898f8a0fb2001c0030512275a121c165016b011c1ef40958602450202bca2d11960be44eb4003812a291c185861b0c861d7c3b2862900ae02d40478031000630341a28242861702d469e4095a1da0e2c0c3818506da461402b8475010600642dd830b232a291c05a93db0006059402386430b7e492c10380950ca21b742124651882611d405a934b148e000c9ed80570b764654185808300320e2c0c385bf24920b3c90c849d21da011c1b681650c861d64936853d0d5916fe16e92d90d390e2e2dd830b21da02d432885bf069a0e2c3918643233e0592328c057148e11d4041801921da04ac18a865089bb34a47b344758b76015c05a800f011e0c2c52380e9002e465487693db008e1c4c16080af015613741918475042e061c8aa44dd8d2203a416080af01561de410b8187251111268e3857f0bc61c4a1a2ca47256611246ee91a315aa29ec4f2834514f9112602392b302ca190c3ac83890cee28e4224920b0ee23962224c8b711be0d16336928286030c040b1424380ae02d452385bb232a112426e9327148e019402b85bb232a02d422484dd249203c430d86430e461c843a08ddd04861d6487693db25660d141e386e6868b0d144f546e7874608141a683530dce1c3439882f90ef51b9e46f873111a207e445444dd948e186c32187211bba090c3ac90ed27b60b3c90c84dd02c619948678d97078e085c16e83a4889302d40b28995016a47fc52382d107b611242b7cdef12d511267118f091b923a6a092ca151282229c4cd40b580ae4f6c2dd919500fe022c8768a4701ca1b1c00181250ade08f46db91a50e4a112492f9125016a0b3a363d2db0462085c08580c121e115be0458a4701ca000c2b7823f0ac61144085456f811205040928003011643b403f80570d8e15bc36bc68d17ad15be02b800300fe022c6068125148e1dbc87680890b764654023925f0ade43c434e92dd069a1a442bf86d72566075a36bc9b12566164a2b7d0ed148e16ec16080af264e11d42b782ce8d8f43b4523804724be1b1c8aa91410cca04ac00c82c106451b1e92f85bb232a486423a9327015e112496e801921e2314436b41258006022c52380e521da022402b85bb232a4f6c8c2887106861b1c00b804724be1a740d38217047a08c43a98475028204b409286e70daf0f1c36b477b933e05e44a6475380ae16ec8ca808b10e2291c07293db0d8e000c00b876f008e497c34e81a7042e08c4081823f047a022420987528edf17742f1925e8ea7) (ReplayFast.packedGroup 6 0x62056c0ad015205ea30ac6151249085e10b83208bd317a421e47278a3a144a37dc10b18a204b49c646d78356069c00c46c7a20a15a235bc01d21f91a9646a8c6482b7056c096465d8d3635cc27a85252181193e0ff92988c8b0f5c0ab806a8c570dd436b46238462084222bd1f70bc6115a305d3430fd2491a2fac5990891172e02e805900d50a8e23d88a282e30a8c0b886a70b95177e23084828b67014c03a8051031516961268571839201aa272c4e5187e4ada0aec4e3237e05740a1454f806609422a6c61922424494926454b815601aa2a4c23303460edc0f042498d161aea02fc58f0491002e005805e8a73002c97b44bd8016234a252c00b0b65125e005887c84a3002c12844918016177a1a2c00b068910b600586fa884f002c36341ef801607ba20bc00b0a710fae0058bc886d3002c305435980161972196c00b1b450cae0058dec8523002c704424d801630820bdc00b02f5085e00592ca842b002c9ac421180164d9a105c00b206d04a600581288407002c97d4197801646aa0c5c00b127104ce00591e2820f002c64d40d98016465a05bc00b0c89024e005912880db002c39f406b8016085a034c97b09d225e200fcd850d6d002e03680b700da002c00f8b7d18462ea200fc06d0922007c06c88f300d6152c2a4806d0ae2076c228853d001601a439787270fa20a1c49787730e15007e03685711832002c034849107e2007c10a82110406082c0c280d90fa20a1c14c892f0126332206cc06d001604cc2578c2a80db01a4036828d0c9d01b6005802d00da4c6c034406d8ff24414036800b00d22fdc2c38b4a80db01b46b440d387623942036c00b07e203642578c151ac9002e479806b0316112c0c5801f082623cc035844d087e0a440058d2d1b3a2ea46a7806d08c230ac5d7880d1006034c4498c5c81a7093400f400b801612c40058291031623cc035843f003e104c08387390e4e15342a78d411b7e358426b846100d218ec3178afe80170a440c588f300d610fc226801f0826041c0cb8d411b7e2ef46b08d8d08c2026460c8baf1802129440a802500d2002c02680d2832f065c60c84cb0ae1065e148818b11e601ac21f844d003e361c6a48ba30c4630940cb824d18b10a460838d771ad20cac1488d648657041c2588d76852330645f084cb1ad10a3e9588c6e83671204505418b9a060364083c107031606cc65f8069125e0a3c681801f0e4e1cd435d808d128506ce0c58107003e0614681849717a9062e2a68549020e007c1488d030226304c479806b03162e4c2138bd500d224bc5fb81b28523041c68187270e6a2c9c35d8a3883672bcc482418b816e04bc0838d03003e08442a4854d040601a4497818b19160634046811312860a1c609418b820e01a45fb892f003e1c9c39a869b0d7624140898c12820f23cc0358c15003e104c226844b087e01a44978c7717ee041c05b8025032e062c6968d9d1a9e35a402685d50b060264230842c832f007c0328cff1a9235946c3886508c21f24402418b803e23cc0358c1508261134225843f00d231dc08384b3016d041e2a6854f17522edc5ce8ba1174617d45cb406d9b3a353c5d486231ad1007e036818b1a0635a400f8c2b11e601ac0838ba9032e10fc6a7419791e601ac311844b1b39041e0c581071a05062e5b2801f18560fc420b83f919620a143e841378f624414a17406d80da06cc5bc8137003e2d0c34d8069125e062c5fb88372586217401787b9032e2d420d9c1b309962cfa0d9cc1909622d7a0cbc01f168623cc035844d08962cec91d8b728317007c0348909125d01b60368137947215242a684f509d62b12099cc2518322f02083c8f3089a01aa06cc49701b2347460084af1832363206cc497098e12c465e8bd480db1a6c00f87270e6a01a43598bf706563054484806d184a12cc4ae406d80424b0a025c4ef1471007e00f81330e4e1cd403486b50f8d007e0348133092216940c588f300d6305439c82150e4e080c0d9801f198e32fc226844b17163314083863b0c56334200fc203042204cc2d281890922062c0d988f300d6305410a816b003e33f42268ba3020e1cf46b2401f86560a44248816b0096007c036877f0fb22e3419487850f2e0974479806b0a92152c08b84b3026e03640d885830a7a1c044a08cb481b3045c0b5832b0522012c00f8bf711e601ac39385490406152c036877f0f0a1e243ec876d0f2e1f9442e8b8d18e6036409b83690b920cb41ac81b1032e1a9429e88e10e0a0fac4bd41b3892216940c588f300d608541018b51089a112c63b810716ba24745b9418b8656305425e85870522062c0d944bd96be12cc5b2413392623054920828109220a94099891300d21fdc25e8b5e8fef161c0168bf70fed24c6920828109220a94099891300d2161c0168bf70fee134c5bc49138b42244a48ec62f1239244e92082150e720a94175813300d21c9c48993bd0c7a24c454382d318f22bc42ba91b29227085439c87270406041467c86431225257e8828bd8924b17fc32042bf8af619e20dac5971249062e034804b17ee08442a4854d040615c40c581b515e60afa4aec8f300d6305424880b7184a2e04615844d095e304a4a7c00d2645250e2a4854d04af283c12b8a169283167c39a8211069e196c19089378022096a3e3ccd31471148e29185290a36))) (q (q (ReplayFast.packedGroup 6 0xd9444643eb845e0faa48dc2dd130919ce01486728e871d2c3a140718da201c224dc25d093517ce01185f28da7068c36942f185f60bc2437c74d10dd241e0558a07255e025492488c8812b02ac02a808f07ee281c321875f255e18fc2ff8a1f082a291c2dd9219012a43b2479c9fb0b792196007913e90a303cc035436786ce26c2002c85112720012428d0872116134477342418cb609023cfd0f106991d0681190331cb209a479d471f93f60a422edc5db11e518b6093806a8357005c0d5862c8e2f000c20a43af875e2aa21fdd3d905610c9687984e2848f482c51c4131856e43b2055c63f026202ac0458865056d05de15792e7056904ce3cf806c82630fec098813305520dc491380e50e2d04ce1fd813101120c942dd817682630fec12e824702621d9c11e813305520a944c792350ab233844c54133847a1d9c1fd923504ba091c8f58ce1026504c61fd871f055204c238fc3fb07121d7c6fb8643148e269c0bb4717a7b205da311ca3b142e28b21fdc3fb01561c5c15843fb811602ae05589d68793277451a4325846e25c493e42418cb204b2055c325015648a41208281148e0c940bb4241864a0a04120897c864b022405542cf9b0a26ac378806c8157011c97680470155031e70782951ee9030606080c7003109e651a8a391ac6251a120c63f247204220bbcbd1083102ae14080ab0c7e042491c8475255e0d9c1c48dde815718fc0558ce9255e0a0460686e308ea05dc1eb807500fe090413c82cf0206040444580c300d60064093838913950b3e2dd863f0af611d41408c0d19c218a41fe82cf082a112c2208de5256645b438f42cf940a105213cc91b0c45090603f8075015615e495786e319c211d40bb828104f209d412040ab99d2338431f8177050201fc1fd927b24b21dbc0558741064a0c4c140927b24b218fc0bb8ce100fe1dbc055832523a60f2403a83d701ca109c23a8c0d0c52287c167844b25661c9c38fc9070e3e42f2167c455059e10523beca0d12990f261e4932716de4b741d1474180fe01d41eb927b01ca109c4f843fb850211d4957838907f5188e64581c684f30f5c3bb820d13c109de1e38623078109061eb83c70782109c92689a482ef11d40238241050233a4957864314aa253451e838714b21d043ac822707f613ec52d817704ee2104428899e84834a749cf824084bf37e414a8f3a848318cc120825f139e09e4959425f84f20904507825e84f31d7c1ed82811bee09e41bf83fa84830a0413b920d04810fee140863f0bba166c1fd4277846226e43be82768c670d841aa894884bf255453b8a430c66097412f920d144128961b18a38942f0ec44ce4a138eb24bb43028a118e5a1c3a507d1f114f128364ad83b11255277651689cf947607e44ce46ef8dde0f1a4b1c9dd126a0d5c4ec449b848e04ca025ca35009628c2192c32507450b3e2dd9219059e15fc24d853c881b10342078930920f241c41589cf12c5282e10280b121e128162258c1c93ff0f5c878801900d6049c1a849cf8a4a273a35ac75f0dc607b42cb86b4927f24fc502835713fd258e483882b13990d9e1b38a388d271a4c48d436786ce0d8c4b14a078c36269a4f8d2af078d27b61ea806a93d714644e74287805e16ac14387e893d315cc91549e1884e0f1a055c0ab059a0b2c0d3861b141127568b0838293971b8c1a64073820601ca348c691069927263489288938f052c9e5937493830b0c1ca869106a1115e2be8456937f08cc63649bd9816322a4ddcc35093e29024dcc075250d26ce3a586aa8e871d343a18b2c80e70404049807286370c6c00c49ada01e1a8483f49ab9b0a1aca4d2c5452719268e1a2860893371d8c12449978c0e18043484435886a44824c7c36b056d263619686790ae61a624c5c1330655261666681ff130926268b684a2930b49342bc832a93071a44036498180b209f240ac013102925e630d83d90ebe36140364973826609f24aec44b03c5205600688148f3f1e7c349857e91c300d4470494389a63a12494c4ed1221246e20685bc80d301a427b84ed15dd22d648a88b51252246c3ce892091e72b5c4798af68d0b1464342489d844e22723c0c45f0f0125068e9845a80df03dc03744a1894214f249cc4c90996131484646918d2a1a442bf439987b20b041cc90ef00d524c628e892f835a144a492c32d0cf1247635786b100d9124611784908dc31b8417349138bc615fa484c3d90bc60b7c46946c58d8a452a37fc6f70dfe01b2482c2a10fd123ce1af897a91ab029c07946bf91aa1afc83686a320bd1afe35086a720c50e9635f83a491c3096c2cd863e91ab4034804869f2009213e46a8e62858f028c42782c691ab03ec07b8dfc8f1716e43c548d3900a1822449c5a1083d21f62cd83fb011621969de8108902b0054504418b840e07fc0f2405d81464c54051818b03a201741054217823e085a402cd8501b11fe637c832c8fef3d0c2308f408fd3161c5f147e5830e05fc1b447c98b0e31aa3e3c23d02151ee619d93d88f2f04cc13f478997e61ae42cb8d848f0b01448ba43b58b3a0ed23bfc899026a22aa384c6cb0e111db60d685108e7f0804109810a8e7b2bac1ab8ada8e6b11840e7856b0e79073e07d8027039e1cd239ec0fb0132509c39a4739a1e61382280c50114bd1b7e31a86de8e6b009c5d9472f8186) (ReplayFast.packedGroup 6 0x1fe093812313da0c7a034c597135101160f983fd0e2e104c8d7807f008a02540328069234a05d42f69191024a4ea443f91e9187e0f82092c0690e2e07cc8c891af0d5a0492034c09500fe1c5c8d781f307fa011421f86eb00d20a4c20985b30666231a034c41323d20a8c034854685271c5c2208044821716b47b340af85261f4203fc717235e01fc04a810b03e60bc40578cab02ea4acc2c985b4815f01fc38b81f30e7e0bc41fe841306de02ba0f9c717006e0254432870d0c65042e03f8095090a042c1f7899e8217121438b91af00fe02540f991a5195605d408541f3890a0ff40f98717082646bc03f8095187e01a43a041f38e2e46bc242807f102a07cc17e44858e2e00dc20991af00fe011404a808f00aa1d042ee844121d2231407d843f1cb633dc2628e1a86df1214880836685e30fbc5278366815f46bc04a8367015e01541fa91010d72470c2df87570cf615ec32d852f23cd042e08584e727510a3e3818f028387208c4a340af815e0d9a085c5dd0b6902be2ee8747051d01fe04a80af07a601fc8c882f1047a000c8d283fd18a22cd41b793a9187e10548d78885038e16d2070c1c3065901fe05783d3008a0e1400182f118a20ff403f823d0f8e2cd4070810b09ce4e2c8d38769180a214c2f4843d0bca01b42be833f27fe1bea273c003024a10a68d78414824b1f1c0018045012a10540f98441087e191c0928141234619dc53a8a7b0cba29f2092c833024a15bc78482971d350bc60018095085202bc8c882f082eb039c3e3410b8f8e03848d283fd0d2e139c4bc849d025610f449982d4815f02bc1c4837f008a0254001810b02ea4d8453741758712293c0ba410b800621941769361021505d604a85b4821706cc3b085610a5a16ba057c09500060dfc1eb8389008a042c08986b1082a302c01b864918a20ff403a8a4f00d2071c19d80af02ea05044c7842682eb00dc00c8175025a10c454940af815e142e023925f1c2d05d601b83d7003216bc09686590a161a1a085c00307120dfc3468353012a1c5c01b8b47107626ac6058939090a01a404a810b02e9192604a81648b5f17a42f2829085e30254487417585e224b2085c0e5145a042c17d823112d62b4c0ba89b685e30bc48964555906e08d62c48bbe808b011411a88012322039404a8e16846b155402283fd046a1c5c2098c3f012a22142d74555808a08d438b8413012a15548d28335275219221f0cd550b6a0f82324d1a50f8e03849aa83fd187e19248d780f5110a071c2da89da8aab1c5c2cc8235008a1cfc04a855487c33eb47b38e7521223f7c02682d307c115560238e1724be1dbc2aa878e8e6b1bd4359468780aa0fd424d85bf1b8a49ea2dfc29112e5155634391c7059d0cce61f8068851f155449e847b127d08d602280f5012a000c3248717235e08d419981c70b6a0a3a2d9c64713f10bf600182fc866708d438b91af0b6508d602280030e2e08d404a83f505fa469493d89a7275215ec34a8679066616be3238a36866746bc324873f01ea112c19985bf0b5e0a3e8538f671cea425c04c8027051d16be3bb85af0c6e425484d87351d011dde50c8a150cba286a2dfc5470b7e18dc8629095213635cc2308ac08b7f16fc7af8b831ec516fe14b90951706426a199c6ff23410bf68d7838906ce1d02151cc0b23f508d60f98776808b02541858717006e023c3c28055008a262c001809519ee08d444f83331aaa47a42df82fd01f60a8a11ac1c70366429c7d68ef71ece39d462780250b1208d416887ea913f00dc0478055131616ca214d3610fd50bf644f82fd0851227e4b2892885472294151889e92cb13c435e48af92ca22bc44c498b806a46bc4c545b383e616ca2f5c5eb0bce247230ec67d0c3a289a4d5cb470ec21ae4359829106fd26a605e8608921f243c55f49958af21dbc93d469d8d3a0a5c1418f989103265444082fb118d260e1eb8982934b413c73b81b71df1258e73f81b71e0d1846308874e86b70d6c4b144578af215d422b499f9002263e0728e168eef00dc02a8777011d18ce0238a090fd50d6e3198a3d06b625324c5d21b011d01a60348d5505f60c3a214c4ed085124d617e8934930b255c2768a6a86671a2c61f833307fa2192359c72b0e421aca4bcd38d0f8d25c6399872d0cce0c223a7ca5714f6255c3a78a6a929312d485b493d927a27f41ab8a02927321943868a0905d924d617d88fe859f1d5c16748bf8aee1822211d121084522ce84393cd1ee91fb62c98bfc8c732714459847d13a106ce45f8639117e1fb40d9488da38e0baa43fd1e913511d3e3a7888c902b104c40a85dd118e1d0240ac4130e821dde1fe93a923f603944008c8a8e8340cc80e85a90e810ba69d5805527520394174470d802247b22e3d0631db2134482e4497948e16ec43341f3882626f20d4c589052e07ca04ac0ab10ca18fc30186050bfe303467086e3012a171c222893926aa4fa430d8979035244cc40a92af040e07fc106808f0eee00441c3887f092e177438645c7812a1b8c670863f181a17fc30180ab10ca019449c93550a9a186c4bc81a922664abc1068777070e17744f38935116e278c4ef85c713b124e604a9131120f02ac02392af119116ce1c285dd118d025631f80ab10ca241c9aa82dd012a000c8b1405d999a0172009c0130b65013e278804e911b)) (q (ReplayFast.packedGroup 6 0x4a422441e7a5b6079a440ca3b133a14a451a487f8e46488243bc99d037b06f44d2486b946e232c2408a3490a73af480381b91ca9214607e80fb1b9513c6278834c909f0aa420f484d808e0b9c5ca412786420c7c09391d685c30b84926483980f2109231dc7230c751fbe51c87e18fc21a8e35187ee906f011430946a38d461a9c8584621935a41ea204c4090c4211c20d0cedb099641a2058c1a101611dbe3b784d1096e3bd2419c589039d20be82690510d3e415202cc2a505520dc4892874300b11cfe8928a470e7d208e184912080b311c423980590abd0bce25984cb20b500961798025005638ca179ce97004e38820dec1bd05e5206e3b7909f097e3be240ccaab13262ac20facaa915662a7c0fa8ab08edf3bfc85184b9215d1c9e78390c1097e42d20d2cc0f034a1c9a2dcc5b91cf91a16342876e902b1a3c0ae4807a14a42ac25b909c9003074c0e581968fdb03ac23b4435803203ac21a47eb811a000a36ec6dd1201022e04587e9811201122f9c5f303d1148e29188f48f8f230418f46dd8dba23fa0dec1bb037a38823e0c7d11d3d1e2e890890e8f0b26d44558481136d1dde14682a11be11dbe491851f122d0fee1b583fa8ed339dc07b8e068d531d3435445f3828604740f34007800e17ca3a3c2b106e64f623a1c2b106e24f623a0c34307051cfe239847101de25ba393d1dd181e15ec39343418b960d04428473784d60ac213dc27f06e609ea397c20703fe0782394c2b106e60caa383c2b107110d4624c814321e2047c1a846fb9e963d1c34f8f4e8dbb11ec24088fc875f1b741d793b28db711fc57340eb81d62132366c47b11590c7631d84e280e301c418e46b582fa01aa0eac1d5039a01aa24cc00f0931198e05890f28cc3490c03e866326c918ce8788350899b1b3433044c1836e3a1a25dc4bb09821ad426686328d6b13044a4908a8d2f056427181338e4604ca343d141191512ee25d882f211a12bc85c467d834a143a32ec9d30a3e2732099c72b0e6604ca04ecf43013a3caa324c639116211fc4e1463b8e561ccc39b813280ff01fc1904633896e4202252c4a50afd18b67a48e93037238b21fec3fd13ad13ce27985f689b328e451a8a2909b2251a1d5c9f513320eac4fb46118a3a14522f4c7290c8517362eb85d51fa516e607b8e0c8b6b002c03580a7003116ce42780fb01fa371a2a5c0a70a9516b60088d6a86bb275c51c835d1451033606680c521dd164e2178ce88a9f1ad431f4547912a506c468448f92aa2564495848f12a5134e2a380f71baa134c70945479286388a297c7c111d513ce8b583f289e30834505445388d6114a25ac3f310721fa210ec21d1145095612a891109d6248216bc47d09ea13a4580425589ea13a448a423f883e095416b84b509e208fc08444f184aa0fbc0b242d784aa0fbc16b81652326385a16bc76505ad139e3ad87070ac112d62258c3a847f08fc93a8562849b00fc126425584aa275a242c23911ed09f60ac8c0b1bca09f2213d315002e373220bc1ff2489095612a818f05c6184a1feca2514590f264aa937912ad0d9e53b836711b90e6e064872e870f2a9443b436f80da129434c4333a69a006212fc6010afd07060cd81c084ab0ccc0e1836f04aa091412f89d686df0ccc959436788fa299212ac1d704aa3cea199c9d706661ae21add14121da137c27085b91ff10cce97486128387070c4eb42fd81ca4932091c12306450bc6184847085d338ac0db8e8c84a720ac29289ea8417370c10584c51031082e6e1881b111106b67738f01096a3c1a0d3c4b9210104a62be88be820f135c2e640d9a0c2417c317904c8183030406c892308fe2c4206cc47b0902243206ac42f0c7502d6312867c812708a41294075835a1452022c71700060bc406a80b5008a040c8da807507a6024c08080ab01b200c402383df0666030c065844f003221ac4eb81291a8a071c0fb8984816b0bc406c80ab016a385a049c1010206024a06cc0d5008a00c402a808f020603643b1915307da041c1cd82e881b34eac022803100aa023c08181010156385c02386db0252000c06a8a4f082a121c8d7844f01b2105c1ad8ffd13ca255c5358a7509e21fb206cc0450062015404780ab1c2e011c00184150202040c36d80d5275604a43c5837f06a6121c527842704ea0fd444280d90791056e3c786ff23bd035638b80d5232201141788101020601d4055841300ca46bc023847702b645344128723034e27bc95987ec834f011c055804518160dbc64586470fda27920adc71701aa46441e9804505e2040403a8413006201941c283530156302c2138c8b089e191c4d040d585e202ac12193ab008a0bc4080810300ea02ac38b8413006201948d78e17008e0d9c36d844f02b63ff44f2895714f61fb459584f301aa29aa0adc123025202ac70b8047089e497c10583871816109c0ad81a7089a184437588810c8d0bc617880450062023c02880550e1a219417e43e18e863462060c927165a11f458a4093812603042a7436f8202040c05583d700622a34061888b003227fc035899524f6069c166925e8667201c4ab4123824618b217ec031269618cc9c1890685e30114018808f00aa01440b2913311910a8e3b0875b0ced0a4e51a91c5128d07ce2cb83450de218220bac09302850496516894706c2275a04ad0e50cb6) (q (ReplayFast.packedGroup 6 0x11214dc3db07f60b440d44235846a17ea09bc589053604dc5ee44d58b1204dc89141bd811204e42d64023804618c42c181bd0ada13ca25fc7e510c9125615581a088f71ddc64943d1a5d619e40f5865906490f36115842a872311c4890841325010bde39187a684f315e42ba92eb0e11018e1c180630711099e15780448387009c9e48c8481af0a0441b404f928e13ec113874d0aa21a6c26a814d009e28dc06b81c304f2169c25f88288387120423d88cb145e18dc073868109f6089c3a6888f092a1aac03283f910f21eec44d8845133a2c8451940d7809e28dc34d81c3048e035c240847b1196385451740d7809e28dc34d81c3048e251c1af8a29108e287430783d106a61a0426a84fb044e1d342a88541193209e441e848b05ee232c11e83e7104a28ec9d383cd145628cc1db81af133a10843528431145d013e4a384fb0e9a1a6c02783530386035c123404f872202ac465894709f61d340278d19145a019c13389d6872302ac465855108fa186451742678e9a251c34d80ab119613ec3b39139145e11f4133884110e6035c1a9886e81af02ac4658947029a1d9c89c8a2f04ce20f440b855109aa11f413c848b01ae26fc26c899d108e28741e892cd19be0e442108199146606bc51546198c324abc30c8a35128e4bb451d8681044e482c5fc473780ee4aaa395c3c5137e0f02388c2b7047d0f2e7638f0d07963c22257c711099212ba388cf5509663a52385d2c705651b369558c8a8a0f066c28346b5808e4e845ca43ff8d1a4c3a027c755044e0ffc2d384bf009d1ace022823e8d2b10c422a931f08120fd428e469381124a1402281088c4f4e1433b81a085eb295c04480ab05ea29122d8cf3b0fa2404a2c9c7251421144e154836e80bb0b7402e450ba1de0b34165921708590db61b6862721290876103821c8197032c27341a1a50a032c0d084e7811205021a1c06d06861e5a269c4d326e6258a269ced91cca06e482e41a18212032c0d084d3083e113c226871089a7134c0d09385077e1b3c3ab841f089e25d2269c4d3011202ac15884e7070609ac89344e789a6142a0d0c4d30a16134c2c98623011202ac2738383149e1acc20f8559088611342898919034241722c9c4d3078e142e8b083fb0839139e39b912686771dbc40d407f867601fa1e4c08901560f22269c10918862642261c3a30e561acc648436d8b5216c47dd423783961ad2115c7250e5a1c2a0c8c4ad0986428a044c089045608dc0c8422b883a134c115836d21da107c8d7897d13ad08ae11584d3883a107c2d0927d01ca1d0a0c8c5c1032111a623486b887c31c0c56a438d8156142a188c31122a908ae11b822a857f15cc15f43599a6a28b20f9c72b0e4207ca141cfe720ba3fec85f8f75216a175c1c6422b8156456470b422984523df41418fc084530a5c1468f22844708a4115410b8452042c11188fe843b083409680ea8437086c10e410b845208ac4bd400980121a5420f808d00ca042a16aca7514f6255c5228b2b0e9a45ba085cbcf06f246445e7886b06d60a4a004c695083e011c15480090d264abc249808d0706450416a866511c5024e53c87a511bd0026049869511460022049c47500131a5420f82ab011a024c004810b15aa139a085c75b11161582004c695083e0aa4155841501260234645800900ca0a041a9804702160dac1f091a30eba05041ac85970de20cb426984a486b300143da86f706b10f8664583e08127107c20a869500f6023403285930d9a0fe41a98092914b011c67444e789ce0012049ca39145a251c0498a3087c328e44358a35128e0f8451848a386f22f3a273c4e723222a441e3489d82521e3c4488b9490a3011c5ca83d900d91b7620382f08db71b7457484810db508ae115889c8f6f233446e889522962362252c345094904f60e5813c8d2b1c5c20f442f885e190a1b7c18500890c6645488cd11be237418c889486b30d641b741ef8d2a07ba205c00d002a102a3b4c8fb12ed1cf624d827e895f12bc74c46cd885e4aba331c8510ed119766e98edd05363a4a324d06320ae12fc76c45c98b122dac2e445f58282432c944855e8bcf198c39e420f851a083a077c0ef25e516961db92c8827f0ee409f4543840e246a170c5e705c1134e391898c895315dc4dd43cd8a861eda129c0390b4906f60118904818f094c32e4005800a01140438005008a06f422583f7235e12a48c883cd25662d5445b88d91152149c06344a9800a0592251c389047d06f60028045083d00160de85a1037a166c3248bcf23224acc25182ab277a4b1400284d31195128e2cd8f0307ce12a4094860914e207ec2f08513094612ea254c59b1e060f9c1f481290c1229c40fd81fd0e4617842718513126e12a21e6c3d30466228a0dec6cd079a113c32481bd232205842b18a8d025207fc2fa8b94837b05040de46cd879a113c32483f703d2050c00a81e704662f3a1e6c281179e464495986cc82170f3408548a3a1ba05d40f441bd933a21ac0de489f8c4a10d62058434834b06942bb91dc8c931114225888b113e26445e7919107d20f9c324872303fa0d3c48784d8913f47d420f488b979e464422592b323220a04366410b921e042a366c86b0215198e1b288ce8817102c3f6464987d20f9c392939c840b081410686628c7318e432484810c721b343244889951a) (ReplayFast.packedGroup 6 0x179c3b4898687ab01dc040801887a7258404487da879b2e241f985871e790eee30283cc80df01bc62086b6864b18ec19243a386b6125a1cfd041089a419a1ccc0fd0b7106ee1cc81bb0372399a1ccc4c120c904de09b886909a212e485b43938b8e132c262906886bf0be42bc40498b0601221abc08b011d0d3602281870bf90d2e22581e8869311842ea8402868316a45bd92c310aa00041c943338afe1b2c1a2870e80e70804039431b8afa12a2129c20104a5085e2c88216862b148428343138116107a009c2010025084e292821284470ee438d410b82161544111421b8442086a064c0ab01910c360e882010ae10c1639482b686070f5c1a042fd8b0612d216dc3fb056d0b2e3a382b6855b1674492427786be271a0d6c20b035909d6361851b0a09089e03287cc8427089c27b855a836b152c165415f845e079a0adc03f21ed032604582130192178c17e9103021a07f413b860704620efc0ad815f05be27020adc5e305fa440c0da8275047e021c94240c985b6468416d86070426178c17e815b036a09d411f810d03f60ab4136826f12264a1418980a301920c6c8ef42ad90fa0ab213ac08903420dfa0adc2db021a07ec0ad810882bf0224175827504d62424251415b932e181c63181b526ae0c4c05180c902be056c18a833285b7316c3c7429b8116464a132c4510d25084e9ab8108836b022c2cb878f036a084c08493570626156423391c68427165c3c786f90de2318c3fc806d122616dc20e4203856a08fa067c0e51119006e00d80cf1b81073e0e78f6b0b0e3d4a0e7c5890b2a41ea06ac75f01a905c6476928d11cd030606085250a3e1a14582847f164904de4348726803b007477781371d3e1f4409b8e9f052e3c4209bc01d0406107a003c587000d0126317846119060aac430401d803a09946ed401d80923c4409b8e29089e3c4c0b8801d189105c677f8f11026e38a4032844f1e2618c4150801d1e1a05c476781a113c904de78880b301ee019400e8eff02122b6200ec01d0c7d001e0038d36803b00740e78ddb05423c42024c0fd1dfd007678881cf1bb602ac3148047003a3a7c2c48bdd0f62441477f864301fa1d942b4877511b213ec786401d803a4ef4714401d839e376c055801d1d3e03dc45b8049054a3b3c02380ab09264abc3ed826b244501262cd8f11039e376c3148ead009216ac3ea82d105a63aec9af9354803b073c6ed8f11048a0074055862901ee31bc09b88b70f663bc415b87cf05360c141689222839f0c0c16d82131c523bbc78882031d3e162477f863f039e110477942db84260b6c77743039e22080c14b8e9e855716a44019105104210042e284ef090509a6895830c84cb0aac140826510aa447478882131dde104c77885a91dfe080c74f8269046a38a4884846108863bca155cf1104263bbc2098ef10b523bfc1018e9f052e18dc13489e505b638a2132cf1104263bbc2098ef10b523bfc10185fb1d3d084e1018e9f1e220a5c3e08203a1fe011c1538ead04063aec17382d30426238451142139e2218dc77f42039e220a9c75685ab05563b3c140808d11c24b9c78985830c622e644ab885510ba21643ec87d322d245cc77985ed05a209941ab830280e33fbc3e381af00e1078e10381ff03c506f69ce8874832f395c0dc8ec4823707a44ce40cd841a0d344c040638c0623cc471405da4320d2a02dc05b038a4b142ba8af100ba46d406692c7055607440ec81c912ce028c100803900c6047c08d81bd0ee2130a031d2170a160064996938300162d1c03140cd80b607140ed85a1258e03340e881c90146080401c81bd073d016e21381d103b2072402d92c5236a4b1c100803904260aac153819723a21ae40eb80c50e6e080c86a834912c1084e21380c503a207242d0820104264aac005841a8427109c96381db0b42033601c89f30975016e01c805b0b5a051202dd1b5277a4b1c02d80cd15224aca066cb470d720a941bc82e70d69016e06281d1236a168410092ab019a1cdc129805b083508061cc83a304260804045810c87470f641e98b9487331cec2f44317889e002217ac58916d617ea0f2c0ab05e9067e56780ab11e102863b29234806308bc0f281e9237602840cf803112050b1625784fe83571fd40448674815b02b40bd818f010608bc056817b031a1cc435c91c3041a06ac88083170ebe43bc16287890c790c5e11780ad0e6205ec35c91c3031a08340d5818f00a6440404480cd0a9220241dd80bd0daa0c5c1cc8b94862f003c040880b059506ae0d185be82f70dec1be8089008e124c0b240eb89ae2442056c0ad06fa04ec09c817d085a485c044837b119102b609d813903460f5411780eb073e12440bd80ad013e06ac90a868d062e11a435c859d0b2e116a0d5c3d5034608bc09c813b073e0e8c0d54491874608bc1ea81a3027204ec1cf90e103571ae48e191bd03550e8e11783d5034604e409d839f01d6028c05382c1058a47543228491047e0eec35c870b0daa0caa1cfc20311ed03ae0d181dd01d6470c1d190e70d71098e0d18661073d03ae09d813903460f54117808904c619142e5921701d623548e1936485c311c417084728b7f02541d3413d823a04f2159c2b3047d169e1748f16809f28e451a804f146115e649a891e89bf470c88085be826704cc26f454183fe08340c644f38552))))) (q (q (q (ReplayFast.packedGroup 6 0x4d429380db08ca29ea1acc14b0156011c1ac881f224d0e8635691a1028219dc6ba801c82970d4c1868a350742052c514430d928e022446541bf8ea206fc1d0425382fa060c129405381560c5a028c05300a20c3223dc58300024572179c02905e619221c9c3930051119e5368856849f00ac56f824e888b112c0044429811a1072213c08b161d109600c849d0ed9100e2d082b685c31e041704105811205d401980390209080696985bd0401100624d873d0afe471c2f743fb808e08521f9c0470e262e5209bc3f3026e25fc00e43f3826e1c9c00e84b71e010cce0a08028840308041994175840205d21bac20110010dbe100854a8267080409943698402137a1a1c201068508de1008236849b0804126435f840212920eac20103a90d361008696860b08041824345840216d2156c2010559048e1008122865b08044d141f3840207ca195c2010bd5038610080e0860f080437f42cf84020b3a17cc20112390b8e10087f885c3080440242a38402234a146c2010b95002e100800a8517080429c4287840212f2128c20104a1090e1008344845308041b4421584020cb2108c2010655071e100910c836f080410a40b7840202da036c20100d901ae100806a818f20ac06341b592ce25020c3c127240503ce5eb80eb86f602241be8164815b0dd43468bf3015a082407540ad905a03cc056862b078d03ce31583c081d702240b28bed1729034e10093f701e605d2039c0730fd100c629480d2800711340184001850206d4075800121fe1f9a000c281036a084445e81c700020dbc07581870006132c328418785023bac8d78a5c81d70fc40754003850206d438b8281036a01141088113038e02248f48187036e0a1c99580030e0a4bbc92882290aa6090a001c281036a011404481b7050e4cac108811323d2071c00183b50f060a2c14682a306990a3636d824305f213a435e428b8c361fea121c35f0db506de10881b5022647a41408045000602242849191036e02bc4874187842206d40898281008a01e401b818706de1a741458243243e4442121c281036a011404482870c464bbc121428ba5b64f1a143c2811af9084614082870bb903b610880ec80030a040da8003000210a42ee4001850206d40228089000206de02382e71af90006100828b052e0a3407581b51e3a0a040228089000238ac25f8003269602bc2278a910c7e243a075c2810e2e06d2000c0eb01660a3414b829f050206d417082e30b4e0c1c08991af240200040db8ea5098e0072000cf9309920002183cf85036e3a82170c2e101d60a3414f8281036a011404481850bba4e447c592371f221ae434f863f060d0ba6117842485c70a040da829f052e0a3405980eb05d243fc02282e31e290ba61468297036a00cc01a80371d1a0fcc0e342e1851a0a5c14f8281036a0b8478a81c706de3a34174803707e713243f342e985c202cc14b828d01d61a740da8281053e3c541b782e9008a0b8e0c3883913390b861408c0d036903ae0da828105c23034170828d052e0a7c14081b5000601140448f15038e3c6c0c382e31e521c0c1f9844b076a3c7479185631e3e1e0c07d855301d50fce1468297036a0a0414f8f15008a022400442e3850206d40e38297051a0a7c78a836f09963a32170c28d052e0a7c14081b505163c540e3836f1d1a0b842658f2885c306d414582811022071c146829700063c6c14f8f1506de3a3426487e70c620b8c34d82e085c716a42c185c510b245a42fc86d9076a12cc78f42e1a3621314791428b85020a1e87f81b5836a25f4140828705420a2c1708ea9246e11ec2638fba85c313247dd4287836a25f414382e11bae132470842e1850248dc23d84c71c210a1e0da897d05020a341438dcf246e11ec2638dea850f13246f541b592fa0a040da82a1051646bc7d041b592fa0a040da828d235e37a20dac97d050246bc70140afa6c217b417040299dba000676b80af1d2600046e98bdd015e000432e80291dbe374c749862f0f6244145a0856d049500060578e9300023b440148edf1dae0a1c21f844d1daa387466a885f223e104c0da8bae850f0a1c76b8edb00023b4476c855308263b4c0148edf0c5e02bc7498cc31692387442d8443104e177c76a4287815e0a5c74940af80021684768400187e202bc6e98001050e0a9c38b42879dba212c749420f8c5e0a1a000c0291dbe3b743188ea3051a16340008eb11732215488b87d9041d000676e8ea30b5600a476f8631051a16345cc87c90f46215442c8e1d00021f648b4911917860b4405cc5cf15e102be0148edf00463b72014ced7015e1144222844b1c3a3b54768802901f6026405c87930ffe298476e41b588c23b4a057c0af036a022c5e641b5815e3b6c76b81b51ba6104c7698047089e110470e8ed505b311c407d8530836b03f4227844103d2267429085270a56235c46c858111bd02be76881891d7a02bc749859b036a0b646e941b5836a3b5c07e81891d7a0a740238ed11dba161c31b88e511b6059c95784930fb906d676881891d7a02bc43e8e9283130c4c00441018116104c00440e7840206d203bc0770311038e07392c701c5039e963810103420b8a071c20103fe00ec9c6811f01c6040407380e5040e16848d983f30ae60cac8aa91ac87e704048da849505690f6696a8418850b0084142855487af) (ReplayFast.packedGroup 6 0x80e22781d7831a396481180fb15b240ca092c43f2061021e8198087206a408c317818d0c7e50da043c2031f16019481180871cb203e40c6841f083a110403085bb000a075c46c83f7089640c44988124810f0194043420384ba0194101418d831a022c15b82351cb2075c8d94235811628020c6c08b047d04363bf89af05fe15ba04ec7f7013900165488005021a06342b0875b01b506360868445000b22940b0800518b60994050c08d04f100160868a9101421ae41f780050486107a002c6090bc21e3c0948235000a112c228852d082a099411d808d010621ec0c691f3074509960868a9101421ae41f78268800b043454880a10d720fbc0024243889600166fa8004846b04341f7889c8143165c0508161040608d43718ce91876159c3b28cef0c2a1aec30b844b278a07f418e8ae0846b0584094823501422db4133423590264d22050c161046a4ba4153841d083e0184050844b11722b5211ac71100aa028409482350ec24d2211ac38b0bc2165c19b85610bfa0cb422581ff15aa108c20a40a18b2e1b8c67485670eca028412189fb0abe07f432d8690821b099437540dd810e0424004812914e2112c22086dd068622240ff8565121d036e004844b01b64e2c14140db84f20024225844f1102037406d810d06ee0dac1bc8663063103760048881133a011c22780dd255e3cfa06ec0470012112c5ca84930529036e004844f00121104892899d008e17c41a9810d0cc6234446f80db01ba243c336849311b9043613c8281008e00242208599117a0234279810105ce1b843c7926309264acc852810d217a39fc1b6802704690a561a9855723960a5427a82a101f639fa150c50311a10a562ab91cb09ea4292141c009089622e44528df504d32b54002c3c70009067e33690c0832342fc860858b050503d60c8909f096242ba05cc4f91215026612289451cfa009c85887c30f62441485986310b1e09a2022c5ff0f11008e4168044800f3b1404c80070c6e3b2a003c0231ba2001c76683f104f20a043e88e91054e02e47654023800e3b340118eca800f001c70d819f1ba24ef414a80f4800f3b2c003819f05b23b32003cdd101f20a8400342d985b2008c6e842d98be2022c169c63f19d502e675f862f1d4216ac05c8e1b00021f2205ccea10b563afc317800108f61ea442c82d105a645a475780b917850aae155880c852f1be4036419f833e026604c8ebe833f09e414092e701eb1f447484099813237447628ecb0826022c7608ec701ea067c766844f0882386c761804705b1067e31b8b490092216c7618827087e110c7648e1b0aa61b9207acecb05020a5c8d78e908133026431f8ecb1d8a03f431b80f511b502667658ec501fa0a8431b844f0882386c76180990d6e01bc3c69105104215a424484fb1d8d03d67658ec50c6e022c084841f1d8e3b1407a844d1d921bac2a9819e803b050400e427993ae015e13c850900ad09e669e80ab04f20224022916100af015c52480ab146d06fe09a81bf0a4e48cc52241bf8a4e06fa14ec6af074219bc33891c6852b0a5414e8e9084f31efc51b405da2aa10442db805c84630d4c11889bf048d09b623e83d684a70c3433b423186a61d7c118857d0aee0fec00f423186a6153a0a6c14d0f3107ee0fd87fc8387181c30082e08193032492f41978472055c29f4147860e0012095c03d1b120c340a241278a22051c36a851c820b02240a082310209027e04f82530931048e319837e821b13742918f74820709b41f540e784761912067c47900bd02b604c81c3279e15aca13407f81464d2a008c0150112468400886710b3e039a008c01500fe196c367880f019e0c8c00b92b9063e468400880ad0112039e0458094802301fc32d86cf064600448e7407f832e01fc00a870f011649da04ad0db0e0d01fe03f80150cb61be437880c9024e0cfc1af86930206107203fc65b002a01fc04a8123067a1b3c035839d01ce02241d2804481cf043403fc65b002a01fc095812680ff083432d807f01ce0cac9a7407f819e039403f41978eae4d3a095c679015b46841b9838c802b1c1438180150256107c00ac65b0dfa1c0c37a859d015a168433c81971a3e0c847f78331002a022c2ce865b0e220be430e841c832f196c33c8047052104ae045834708b902b61a387050cb616740568323063e1d4c00b867906aa1162056c0ad0cb616744fd86fd0c8102b632d870504f2047c1dc83950b3a0d1c37e86f5061a04ac1d0867903d61abc0b085ef086626744878197015a0e0443182491ded065e0cb90248257196c1cb870504f204ac0a380170b3a0d1c18485e50e0a116213cc0470e0a196c190859d0dfa1bd4148827913050d1e32d830d0b5a0c8437e86f5068e1194338871e88cb0d1c32d8a1f0cf10d1e18684650b5a196c19083b90dfa1bd4233834710a1119e1dc839510991196186865b0b5a0c8a1aac6fd0dea0a4470585ae822f045c127430d86aa0c342cb86f10df2109c8d186050c0207ac428442b855e0adc02a873c87fb05f41f543a18dfa1bd4036430d808e10ac1864249849222121acc2b705620be43a043558a760c342338605061b468c2138bce824b146446b40ad93ae28b409283fd06aa02b451440e381c6016a0a5c7210eb2313206dc8cb061a04d40b3814b03620d4c05583590d5a0e8495983a9146a)) (q (ReplayFast.packedGroup 6 0x4c973802500261104225844f0006104c01b800500561ae488091c308e202840808c3f110a4fe482e90490c1a415c28685008057001401580a1028100ae0d8802b256601e40af402b805a417c73290490c1a3d1c01382990159004e00185a1009a004c0b48e2c8027014402485a1006e011401280030826022c2218013057618fc015931901462a440ab84390e720c3a015c2bb0b061734047802b0bee0a6435386c710c1023e2c18f411e8a1fdc04e862f0555014602680490b420114001841307e23d34805904720a639a41cf858905321a9c5bd84430aa6216c825882708c20aec241404d809216840228003082601440268f45208605440f8802721e901467a6900b208e0a64013814a809b0124045862f05a5012604590510092399c15d82d280930284012844d0886012403d814120ca2a44062830d039210e428789188093022c01b91ef00a2023a022c0030826417c016829f20be418482690450b0623e442c91691906412442d88270f22036421f844320ba39940e985f90dbe03ec2e980bb04321222015d003201640247ff8049200100962d0804d0826000c01b81e7004a167433b816100560114220844325a6164c092819308ee102c2a0835719160a04443404585e211cc32c865b043900ae001802503ce01142098029005619dc0b08125061a07f2015d04d02a200aa022ca130ced0096014800308261a6c880804d117200ac012844f088211c4022810c804b104c00180290d3600ac02688b9006e1ae42ce91c32202022c9d08025088611c40bf81ab061a49bc45780c1200e05bc82e402ba0a23d1482181f1005643d20bfc08b03fa18e409a88af00f21c544978a92804b44049d088b90d721a6c22c8025021a11dc3f68433040e08346c2824108d104360f48029011618e409a88530c5a06ec4578299011a06ca012d0511e8a410c0f8802521e9000e0018bc5000605fc0148475011609e404683790219063e1678608809b112c0c74003806e013402a84f30a26000c174404d861a22f434e8205041e0aec31f85d10099083e227806303d1013610288bd0d3a05fc2d1841305760134014877b187e0c3c822905f09aa3d1a026c2bb117a1a740bf8413006e319c3f181f7061e4134822905f1e8e3fc483088871f2e0db482b85890ca601341a484432091081645e869d061a05fc2d184130116112c15d863f13f202341bc8217040a1f8c0ed820e842f0ed4226820f83ee0c3c44342058c7e2d1c5ca82eb089a1cba101c47f163d05fe01b8413117a05fc101808b040a1f8c67b93f709320504289873905021b341b6904d20be0bd47a34205882622f40bf82030052083c2ce92eb254204cc6458204841f00a420988bd02fe080c51c882f0df64acc015904520be16a4638420380ca00148c88383057618fc605874e82ff022c046817f24da0c2a0bfc2030b3a104c0bf84e5030a00a445e804b040b4134822905f1e8e16a40158c70840701e40c28413011600dc51c882f040a080c31f844b0725081651c882f0776243c1c9843f089608ac1c84203921e0fd460b82f30726113421f801905d2128417841fd8116416431c41f1a0a23d1414c900283cf1afc37341d78c7204d445741d3a09a411482f92a320c1063e15d83e282d3399c72a829902d2104c7328e610d4e06362d485c882d31f4472f4157818a4aaa01ac035007a063a0a8d0030d4e41420a5c6a721e9005632d80150cf504ae9ad90ec824b167495041218242196409540dd8d4243d2069c6f1052d032e0ab8d1e815f01e404186d680c7037403181850839018e0578009007e037403185990282110424c812905e21e3c065812503a6034c4488513083904962f990dd04660fca031c0af001200fc06e841d030a319c371851300c633844f9866708ea19da080c1fd041a438c12840dd815e0024002810118661664092878f151a0cdc53880dd10ce09e415882db059601843b5834281bb02bc0048599024a0cdc094878f019600fc220840d040a47cc27191410e46085c06e814b030600242cc878f081e29c462681e701b5052e1bb827881bb02bc00484410b3204943c7803f01960814094840d23e6138c39183312282103c19b8005020230cc0a882b104ba03743db92b316a9049628485ff015e002408080cb186600fc2cc844104f20ac40308125243210bc27e912500b215340ff87b9029617cc0a04125856216ec2bf86e3093e0c6c24c817d03061d0c1b792172495032e18b80af81961a4a043c8630282001a017c141005d016e0f881690cd500be4318247000d00b68119033031a00bc8098125206a18bc0438f8b041e3cec31f81d70002016c3d1802d000d021e13c80871bf20a9c0574125810e37e411a824504f202be01782810b6100be057802f204618fc07d8202815f06348118125015e243a101c44f1cb102be0438df9082602bc7e79361203a08ec1019034847700bc81990230c5e175c51182ef254504960438df9082606348c8812526c22e52092d0232066001481a862f010e37e4209901d14c60584548846114fa267480f852b024900be11d802f202606348199023008e18dc46d92af0c8633843b2875911b2110415088df133a112c818926f0a36235a017c02f0477408c81990350c5e063431f88da805f021c6fc802f046b4b9c79d402f805e091481982bd0799) (q (ReplayFast.packedGroup 6 0x1c64085403980863cfa001c0c1000607643f940038006030401c806318ce0744029868900d608a403985bb024501ce0e881c900c6042420e406b841a05d2029c0c100c600e402980a913e60cc2029c1c903b2076c9c9800300a60bb403980c1168e07440e4806300060424076806b10e20baa039c1d10392018c0018109018200e418686d50d5e27cc0ba93f706fe05741a8827b05ba125c20e40038182076c0e88063007227cc0ba809f0286038c24380c5061a1b5403980e5062e000c20a845315c1000e01c806318ce07642ce80030da62a2a072c0c103a200e40318175018a0c3436a89f30286121c07280eda30e1072072c0c103a200e4031817501c6031418686d503920c12039c1c903a201cc0728304818b027c06280730341036607a8806818b014c5e740c180c600e44f980530072018c63386c103b2076c0e481d1018205d404f83890706038c34380d9061a031428793410c6609ac218830281b3027c0398253034103060ec81db0392030407693930d82018c1c2868703b2074401c817501c6014c63380d881db018c0ec803903b603c2060c1d90072018c04f81db01da0304078c0a10e424882076c073061a189a060c0630d8200e463380530182322c0ec81d102ea038c06cc1db03920c34062c67712324294487831701e20b1c0c840c183b200e443f815c80a7014c31f40a9818a43ca048c1a50cf9018e13c8139027604340be806303aa485c0c280910b4203fc20e4091821a0df41868677027204ec0be8063039a2d140548377030a0dc4140822f02ce106c00583452556098c0488a8b1aea39ac0378dfe80c7043406080d90c0a018a06cc63f018304341bb8089172a04340be8139027608bc90b83fd020603b2054c11b027204ec08680d9242e072c0ee817d030a0df4548822f061a0ac407f80c1051a15ec6f292ab23ba02a433e8677009624646ba90c08237043406c81cb030a08bc08d80a92556002c20e411b83ba0764678410d88520234117917b011a2d6415a81390276486444f93d8815b168c05640b3811a107a015c0b30055042e276814c80ef055403b405980b21cfa084c7e9050d015e1408056820b1ccc2fa41018d721fba07fc743056d03660c1823681a31f2c13685da81931e1c5e740af815e46da060c22f16b2084205dc3c1061a0efa05bc44b00c502b64098140814f0d641d0403d806609e401e82b1014e00fc42740a7806600f438840a5861a0502051c3f5082902865e5894f0ed902760be818300d501fe0a0830d017901962b9857b0d1211a2026c623078e004a018ca570156234200ec8630039002651c8a35001221e44228c99128d00261a9804d00ca00c44ce802f0012232a018c03114590026026804704f20e0c13582e700120d4c02182b9013a32943a681ff040e034403f80a10166062c5898517044e0ac2050c1e107820e5404ec163009d01fe13c826b1aea4acc354867f06a200cc01e82b080cb1d3413c804d0706002402182b901a209ac017810b06a6296c4ad88df02da13ec64c83a90c46210c3ca807f016603fc0328b13056101fe01788df12b607fc10381e1025e339433b8d7500ca0e62026c509008709e4021800906f20ddc1b58a3b146a28a451c8049865e251a021c02f179d0026017800925de2f3a007c3bf0dae02dc2a186ee801309e4023837906d60ddc004800f04ba21b400dc947145228e451a86c5146d003e13c836b008e003c004837706f200bc17382eb2656029c09f82cd008e0c3413c886d121e006c22b81c500fe0ac200dc2790b420ac4032829280131d740238301005e00242cc875d04f2011c13786cb00da097c13c837706f21a3c027400f8eba09e40238215001e1c0c2cb83ed051207fc1378448801f011c13c837706f21d741b5830d06a600bc02183ed051207fc27982a50e26003c5f585ad21ca0ce497582cc801f011c3ae8215005e0c3443688cb25aa003c00d80fb01ee218c0a0804c801f00bc18688cb0db209e4140800f002e10dc44f8dc1121e218c02480f7009b0b546eb86311bb101267128e271c3e18c417e401b87b60c3401782d110c605047128e271c32006c31881a880871c1402383b90eba085413c837900864b5497581b480870c34023875d042a1bd4382886d07522674017827906ee086c1bc8cdb06d60d4c389924905ce081c487825d008608b420083f52566218c22d80b3091e06fc521827714ed010e13c804705ce0a941bb84f30eba08541bc8cdb06d6010c221884e8087011c1d0827905ce09bc34c871301d2492418687050dea050433c92eb07ea10f40218424805f09e40238089103e0f7c026802f09e62752017c04d01120124412830d005d0136023925f04f20f7c137804901160134047c893056d01360d0832b08bd012613c928f009209e4023881f01120e0c024804d008e09e440f896d05360224028d2b300590136044894680930134044829b12aa256c2928279270a253405589570e8a0124023808b1a4a04244ce877d016601444a888850f3a484c052895310820664418894b02a6122c2234051811225540288d2f079101464ce88630c3d0136072810504f2011c40f80c9011634948c9899d026a09e49c28d45015629d452b8a7d03ca13dc0fc4049808e09e440f8a28808b46d46538494805704bc28b81b9023500960f488768027) (ReplayFast.packedGroup 6 0x30cc00190b30c7e026431881d9001627e2040c00300df00e40804017800642c405184b12141002e1578bc50561000e001800b0839000e01f859d1186028c001806f0b423ce40c28080801700fc2ce88c30146000c03780971e72020401c806303060514865824d002e0474005837d0766035477d40978b3a4b12037c3530b423c7479b8f650652041c0578f5c8007028c2ce803f1186000c03780e70826034c04b909281cf0d4c12282b281a716ac35385c880df167401f808100c6051400b811d00de06140c1809d083a05ec005406f848a01bc057c413056501be813858901464084037901b2362135c34d83408103028c2ce803f027a05043b9807f191a12640ec8b9f024e0c940db8c8b061a19ec32b806f00720be422c846d0bc9000e051859d007e3ec40408f89007202bc09e8773028201fc6468499024e000c5cf8325036e390c22c8af3004e10f4961846b189d02be01c8fb31f62028c2ce803f030a018c0c1841d028a432c1268017023a002c1be83b301aa18c44fc400b8cee0afc33c83d10dfa002c10a4081807e3ec405183530d4e28e48e180ad0102018c86580af087e01d465940af9f5612b47d74081815a028c2ce803f027a05043b98127061a24647d740778062015c03b8080812f42841e78ff68103020401f90a71f5a00b4855859d0146230c84e8ff506520f3c08c90910fae104c3de8b8d1c09020601c90a7015e42a203bc03100ee30cc04080a30072429c7d68ff51ece42a42c285ab0c9a025c6028e0517ba1ebc3d685d5087e425a04bc66901b10206051909d01021dcc25b90a4810300fc031814e80ef19a4080406f805a40842569024806303c483e80c504f203d407382a71c0203c483e859b0102011c018849304f203d407382a71c0203c483e859b0072403c1408077172a09bc13593bd1212151c7378fd702ce025c0374077806209e407a80e7054e03c483e8039201e20b40748894806309e407a80e7054e03c483e8039201e41ec01880c500ee03dc46e89ad258e0f840698261112903de078907d04f203d407382a71c02166c040c0f7236639ba03bc0f120fa00c4062827901ea039c1538e010072403c5ca826b277a0202018c27901ea039c1538e0100ee03c483e8039201e011c31492af0c862c4c3ac8e6f01ee00c41ee83c7207d03a660380d281cf039c13c80f120fa00e415b900f20f603d4023808b011a41e435380e9255e2584135855681d3006c17240e784f203c483e8039056e03d41408047092603a42dd808b0d72165c15185e101ce2f3a074c69b1ea641ec0c6907080ef03c483e8039201e03d402381b101f603f4249823102ce018c1178ee301d23d4c0e78077022e093c83b81150cca3fca074c0ab201e09e41538b131c022bd4040ce6f01ee1f6a03bc27901e241f401c900f01fa08c4031822f00ee3b8c0b38047092602ac07d830d03620adc7a981cf0102045c12792db20ee04441ea9349094e18840e380e90aad03f607d802f805e2f3a07dc30d01e241f401c8279137e1e1c56a8621147103d613c80f120fa00e40bb40f18be241ec057c63f277d000636d81b3121600041b1827d015e00b2077c21d104502161e18084805f02ac017912681c7000415789d6817b02f43c48068809f450402740db8afa10cc36e40d39c0205ac77140bb82b2136a05bc223077200e48ed40b186f2266a01cc189089e034c186844b04f202dc0f48b8503c600e41bb842d017500e606980ef0312113c06d8039061a112c05b81e3016207a407185a104f233842848383017631342a290cd012903be220818881c711d401c40db81b600e42ff82c926ae034c18680ab031202dc2a4922281b7062406d844f04f2034c031822f06ee038c05d81a312b9038e031834a81b7036c2cc80390c36034c186827901c60e0c15c826b03fe08343709131016e113c4e0922481c7377401c40db9bee00e2069c03901a602ac06d40d38c0a00e2065c1eb01a500e60628005007102be27580e281471bb4031815a811f101c0354085875e004a041c0ef037901f612c86cf0c4501763ab87aa8037142400d9191018a00e200ec7df026d006e00e914d0ece1d8c062919100ba01f4359808f25ce1acc133825d1e7e463400d407d870209e202ec01d229a1d9c00f8129151a1c8439183e700ba018c1e280af00fa0e9c3c78c5b0fd6028a03ec07d0196047c1a7902d0c8a0234041921c80bb00741f38c07229a1d8c3b3801f02521c8c06291910d66220c0478085028207742d28bb900ba11042cc82af0f1e13c4078405d8d66021403d86b302ee1054078879f26ba0172078c25d0035007611c86b3011e07fc00f801d01e217fc3c4867681e3165c56a81f311121d8c19a8bb10855007611c8233003e1ae400e401fa3220c343038601051e1d7400f914d047205049598863079500766ba801c81db01843b38643227248d402e855e81cf1d8c011914d00f607fc20a86bb2202108a00fc763003d002e005846f0821039610381ff0a820a2a071cc8b0112095416b820315f9037e03181aa806700cc1ab8375129d026604c8f6e818b022c06f4035806a4b92060c11f191a018c0a240a9815203dc07e917d239902a609a819502e603ec3cd87a12399027e1db853480e71104035c04708e1014e8db841701cd00663868865006e015400c4043862a)))) (q (q (ReplayFast.packedGroup 6 0x3604480ab0ade0cca005c42104e9001613c80050809001e336868109d6077a002c5a10625000e31f800180060004973841e800709e42ff803900361e2415b808d0006091c0164003800a4aca000c4750002113c2258605088217fc01c80050006001c93185a10026002c38e83af24de438c04886d11091002e2209263004a01c454590cf032e013a000c4410bfe02ac01c87890b42000400b87ee80071424225860508820fc405582790502003403d85a1011a009c00780010006002a007c279001a0a0403d85a1011a009c22084130ef21b8c010844b0c0a02ac01c80151916002c01682310281001e0038278801b00e420140078bfe00e40028789056e00d41c78039056e2c4c15a85ff0c0a180c05585a104b6301c20c800d0b7615fc003800f0e3a377407690d90e55003e1e38623005216cc3ee900700563952003c5ff0c0600e415a82b70b4210642dd857f04b600345898455180e18140f489bf0782001c21887f1271d001e01c82b70b422c4c0d88231000e0e1c30280ab0d09001e72d9025202a19cc81c4001802e00e407180390002001c1fb85ff0f120014225800f0e221b8c670801b082624bc3bc80151232024c025819f06cd0056188933701a20142005c01d0049001e3028001800201cc2098039047e00e42d0800126b601ca000c5a1000e1c94399804d02c200e400584130d76242c000808d115e02e40168365003e1b6a000c00b036600e400f80d700f20002005c039056e184c0d9400787ee001c2cc825a800f013430085990196002c00383f70181001e026816108821e2c01b83f7009a1804225844f088205842cc8039040e08340f192550fbe001c20980e508e213841c0818f0c72322c09b801509a5001e30080390c9e001c2bd82e30cbe070c0a340078072193c2bf8409115e075c0038055056e1b6c1b081b280ab07fc01c875d103a476c05b91c10dee07bc18f404d80aa00140264055889e112c2cc8609066e110401c80550d2a036c2389121000a104c20b80c700d21ae4645802d217a430473f8e0f0d4203e445a4055800a243a026c59907ee096c2cc833707ee113c225844100d2243c21a8083023e002e002803700721ae405180c508961664220800b121e01ac4b891210826105c0a0830d00a9002e220803700721ae4051844b0b3218142ff805500c627241a6800b083a0604636804c80ab28e40a092b30cfa00b448c8462806f015c22080c5007200dc0028101121e015403540578c0a009613c8025006e00e402b86b9000a0e0402c8767009a08c40284059899e009202bc0390e210096227844b0b321e3c0948a71088200dc06283f7000a0094047898901dd0096487802500ae3134139891900b242bc4c48d750162275a02cc90f067500de01b805f00b201a202fc037088203148928f3e80b300dc06287010e06113c0b0890f004900de01c871104f20a041c0807b004f00e438886e317e600dc2258ce1082600142cc84410c0a113c49793c5004e00b411880c7217a426473f8f751066429202ac4130e2100fe06488628067015c1d54031806200cc01f875f007218f201fc0eb006100ce5a380330e5a00c41bd859d087e204c1fb80df007e0ed436a853d035e01d43088085219646ea01fc73301e500ce01880390c7d00c635c91010062018c21f8279011a10a420b912124ca048403290cb07661042018c6b9006214cc21f91c303f60ed428a4031a2021ae422593a101be0e044098089196608240b2402799162d4c099402180de008406280390c0a3c0c5e740218b3200e433d865502522fcc33b400b88260acc00785bb2432449413f40038062015c001800b004200e460485131ece381485490a70b06191c59e824b0f6215b44af40218062015c001800b214e003c01085a108263d9c84885a9004e42a4019859d002a028c7fa909d0ca6033c2e4805f064e1a6c3d780970956157c16f8fde8067429c84885a91ece01dc2e440278016424401690a7002e42ac06e8027089e39d2010c03100ae000c005803f0202167400a8ff5239e002c051909d083a38148538f6700421f0c3d7810f02320c9c095400f80aa018420e400b8066002c34d803f00b2003c96a80a31029003e01f8063029e028c865835b22821f840c18377001d016601f803300c6053c005869b028a047403f92190102025c3f0809d08d6016204bc6770dfa0ab2040d21900c6432c05a846f013a041203fc03300161a6c03b91b11bea10a412b4077883a144c3f0403380161a6c01f8033236219dc96a814127ee27cc24c8c11102a1b32019c00b0d4600fc2898076801700fc0058033014602040318183028a432c1268a3900fe1072040c03f001600cc03bc0a302824fdc0a18077036e1074959807f8b76121c8c3827a80ef07745cf4033801600cc51c86b90b3a10748e1807f258a01da03fc0a3007e05043b9807f191a028424c81d908b206dc235843c80ef005490a8130806700e4373801780721c0c05e867680170154289800b147200cc35c836900c606042ce80150e46093403280cc8017028c289800b082607dc04680ad1109002e0808677011a0292001c057006201dc00580031f6a028c2588faa801730cc051800b002e12c47b24017802e002c34f80a31866000c04082850202025c0c2877301b1025e31f82b10c9627e2005c081002e) (ReplayFast.packedGroup 5 0xc54246819d005e008404f80268017136c21d8407041a122c0058472801f001c00e80190426210441884f70056000c51c8a2d05f6005402593610c4a014463e83f90099001e28f80031472464440985a3145a005c00786350051000e0168039003e000c0b080250d362a448c8800f006a28b410f83ad000e0bec00b835307a6026c0294039805a000c0b080250e962a448c8800f006a28b429583ad002e37d491f852d0e4600348df819b091618d4305402d805a000a01bd191145900b68c882ff145900664b48017090200b2001c003003100ce0018a368063000c022402f800600da015c003005500b6001896a802700140094029844a1b0c3a483b1026a0702009c00100261cd464f4023800600ba00cca3500aa0042009c005002600e417b883a80270014000805c800b09e43388019000a004c1588b31083900660028013003209e4165841c803300a400280010eae1c3c009829d0e21004e338825b000200a4020803b08b900160029101000a19bc33889fb238e449c1bc8022800b0004014866f0ce20c343ab800505f21bd4367802d0026104c01f82a900320824019402d800a0be41868bc5022600a436484cd04160b140d688b3279a069a002c27900ae0584186808d02821d5c0008005146e092405f40298cde19c40f68279005a1c04382830d0062050401482bb0add00c601880b2805b011c38286f305f200b43ab83e8805b1bcc3ab806d0e0a00b43388d85052219bc0c382c3009500b629b86f305f21d5c036868b061a20641488517112e13a401683dd0a6607d202bc66f0ce207b2028c37307fd0026004803d807a00e431f8279007a0ddc017403d800600f4028802e807b00bc9c88057008e09e40468381082e00f40318713078e0f14160848480af09e402593a3008901562408a3680a31d748cf401b8a4e016c05440018002006c017404f8006037a01fc59304010016002803e8033001400c404d800a05c2025c005244501160028f3e806f00143c24035800a14ba015c005121d009e00288e8804b001447a4021800a239a00fc00511d9007600288f0802f001444c4015800a22ea008c0051195003e00288aa801b23bc002c427001a022c002827903421a4c022800f078e1bd400880c30112156415886ef0bb2029a007c005011606840559161270a38541f282db01c20f62006c69309ce0014022808b04f20684006823d22c24e141b591a10ab20ac44f48210801b1a4c002808b04f2068401c8313089a0054358800f0576003200ac0050d2601140458089012a0c4c0028693008a022c13c82b10ab217040d08089024a0e0c09682710735003e311807d0e1d)) (q (ReplayFast.packedGroup 3 0x149c2ae883f0f42251c27b801a800b000c3e28a388007000c51482790046211c0184003864e28d427a869b044200cc00085270aba21044398031000a00f400140058d060c9c34d803306ba275c2e189b28007002426c4001805a000c51c8001000e00940b080050eae004c015801d114e14ec3a8800d005e002c00f84db017622840a4801906a6378a005c161003a13a449d8841107a20c441a848d008600843158016800f000c51c8007001a1ba4003800d005649a40184007800628e4003802b003a002c05d801f0f3a013c017400b800e0074015851f0d86000c51c8019042613dc420883d106220d4007800b003e) (q (ReplayFast.packedGroup 2 0xbfc51683bd0f0e0edc51d8d75233a28aa001c003143a00044ce8a35000a28b43c391a3108e28e451d8261009228a2002c03305fe0042001c2d1006100060118001000628e44168011000628e40d88a3500661d44043894706f205e403389d68003008c0018a39105a0d4c00283a9002228d411080330002) (ReplayFast.packedGroup 0 0x40028036800309e40088001133a00cc51a80030752)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32023 : (runProg 6 (evenMask 217) (s32023,get4 s32023 0) p32023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u42 := (R (R (R (R (R Z5333 u22 22) u26 26) u86 86) u90 90) u106 106)
  have good : Claims4 f s32023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7635,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z5245,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6168,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u102 Z2787 102),(R Z6841 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z181,Z3874,(R Z7754 u108 108),Z181⟩,⟨Z970,(R (R Z5419 u26 26) u90 90),Z970,Z970⟩,⟨Z2050,(R Z6322 u104 104),Z2050,Z2050⟩,⟨(R u63 Z3024 63),(R (R Z7028 u108 108) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z380,Z4856,Z380,Z380⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5826,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2300,(R Z6551 u108 108),Z2300,Z2300⟩,⟨Z3220,(R Z7158 u108 108),Z3220,Z3220⟩⟩,⟨⟨Z602,Z5030,Z602,Z602⟩,⟨(R Z1442 u90 90),Z6036,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2541,Z6660,Z2541,Z2541⟩,⟨Z3352,(R Z7291 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z7667 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z762 15),(R (R Z5323 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R Z6208 u104 104),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z6894 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4745,(R (R Z7820 u104 104) u116 116),(R u65 Z225 65)⟩,⟨(R u24 Z989 24),(R (R Z5515 u26 26) u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2128,Z6414,Z2128,Z2128⟩,⟨Z3086,Z7056,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4899,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5858,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u42 Z2355 42),Z6571,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3248 127),(R Z7183 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5080 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,(R Z6076 u104 104),Z1495,Z1495⟩,⟨(R u113 Z2577 113),(R Z6687 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3452,(R Z7359 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,Z7695,(R u65 Z71 65)⟩,⟨(R u79 Z794 79),(R (R Z5346 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1956 102),Z6242,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6922,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z275,Z4778,(R Z7845 u108 108),Z275⟩,⟨Z1063,(R (R Z5565 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u42 Z2147 42),Z6460,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3126 63),Z7109,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4934,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1375,Z5962,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6600,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,Z7239,Z3264,Z3264⟩⟩,⟨⟨Z694,Z5167,Z694,Z694⟩,⟨(R (R Z1548 u86 86) u90 90),Z6104,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2658,Z6713,Z2658,Z2658⟩,⟨Z3505,(R Z7392 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R Z7725 u108 108),(R u65 Z130 65)⟩,⟨Z934,(R (R Z5393 u22 22) u86 86),Z934,Z934⟩,⟨Z1978,Z6280,Z1978,Z1978⟩,⟨(R u113 Z2955 113),Z6983,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4802,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1171,Z5700,Z1171,Z1171⟩,⟨(R Z2237 u108 108),Z6520,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3195,Z7127,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4966 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1411,(R Z6010 u108 108),Z1411,Z1411⟩,⟨(R (R Z2501 u104 104) u108 108),Z6628,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3296 127),(R Z7265 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z718,(R (R Z5202 u22 22) u86 86),Z718,Z718⟩,⟨Z1629,(R Z6144 u104 104),Z1629,Z1629⟩,⟨(R u113 Z2732 113),(R Z6757 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,(R (R Z7471 u104 104) u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7640 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),Z5266,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1797 100),Z6176,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2801 u86 86),(R (R Z6866 u104 104) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u100 Z185 100),Z3880,(R Z7761 u108 108),(R u100 Z185 100)⟩,⟨(R u24 Z975 24),(R (R Z5430 u26 26) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6331 u108 108),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3049 127),(R Z7034 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4880,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1235,Z5830,Z1235,Z1235⟩,⟨Z2326,Z6556,Z2326,Z2326⟩,⟨Z3224,(R (R Z7164 u108 108) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z612,Z5042,Z612,Z612⟩,⟨(R Z1446 u90 90),Z6054,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2545 49),Z6670,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R Z7336 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R Z7671 u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z766 15),(R (R (R (R Z5327 u22 22) u26 26) u86 86) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6215 u108 108),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2859,Z6900,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4752 u22 22) u86 86),(R (R Z7825 u104 104) u108 108),(R u65 Z233 65)⟩,⟨Z1004,(R (R Z5521 u26 26) u90 90),Z1004,Z1004⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6430 u108 108),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3094,(R Z7065 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),Z4903,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z5865,Z1343,Z1343⟩,⟨Z2364,Z6580,Z2364,Z2364⟩,⟨(R u127 Z3252 127),Z7187,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5087 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,(R Z6084 u108 108),Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z6695,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R Z7365 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7707 u108 108),(R u1 Z91 1)⟩,⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R Z5352 u22 22) u86 86),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨(R u102 Z1960 102),Z6250,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2917 49),Z6930,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4784 u22 22) u86 86),(R Z7852 u116 116),(R u102 Z286 102)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5577 u26 26) u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u42 Z2151 42),(R Z6474 u108 108),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3151 127),Z7114,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R (R Z4939 u22 22) u86 86),Z512,Z512⟩,⟨Z1388,Z5970,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6608,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),Z7244,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z702,Z5178,Z702,Z702⟩,⟨Z1553,Z6112,Z1553,Z1553⟩,⟨(R Z2671 u36 36),(R Z6726 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3524,(R Z7396 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,Z7729,(R Z163 u36 36)⟩,⟨(R Z941 u17 17),(R (R Z5404 u22 22) u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2003,Z6288,Z2003,Z2003⟩,⟨Z2965,Z6990,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4814 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),Z5729,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2243 42),Z6532,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3200,Z7133,Z3200,Z3200⟩⟩,⟨⟨Z568,(R (R Z4975 u26 26) u90 90),Z568,Z568⟩,⟨(R Z1415 u26 26),Z6016,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2509 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),(R Z7274 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z722,(R (R Z5207 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1654 u88 88),(R Z6151 u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2743 113),Z6769,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R (R Z7480 u108 108) u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,Z7646,(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z5301,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1817 u97 97),Z6195,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z2821 63),(R (R Z6875 u108 108) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z194,Z3885,(R (R Z7777 u104 104) u108 108),Z194⟩,⟨Z980,Z5462,Z980,Z980⟩,⟨(R u42 Z2089 42),(R Z6338 u116 116),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3057 127),Z7041,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4890,Z406,Z406⟩,⟨(R (R Z1259 u17 17) u26 26),Z5834,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2344,(R Z6560 u116 116),Z2344,Z2344⟩,⟨Z3228,(R Z7171 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R Z616 u108 108),Z5047,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1465,Z6063,Z1465,Z1465⟩,⟨(R u49 Z2549 49),(R Z6675 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,Z7342,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R Z7678 u108 108),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5334 u22 22) u26 26) u86 86) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),Z6220,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u24 Z2872 24),Z6909,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z244,Z4764,(R (R Z7831 u104 104) u116 116),Z244⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5536 u26 26) u90 90),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u42 Z2139 42),(R Z6440 u116 116),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3110,Z7071,Z3110,Z3110⟩⟩,⟨⟨Z460,Z4913,Z460,Z460⟩,⟨Z1355,Z5890,Z1355,Z1355⟩,⟨Z2378,Z6587,Z2378,Z2378⟩,⟨(R u127 Z3256 127),(R Z7197 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R (R Z5109 u26 26) u90 90),Z671,Z671⟩,⟨Z1516,(R Z6092 u116 116),Z1516,Z1516⟩,⟨(R u49 Z2610 49),(R Z6702 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R (R Z7380 u104 104) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R (R Z7715 u104 104) u116 116),(R u65 Z115 65)⟩,⟨Z906,(R (R Z5367 u22 22) u86 86),Z906,Z906⟩,⟨(R u102 Z1970 102),Z6264,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2930 49),(R Z6941 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,(R (R Z4788 u22 22) u86 86),Z300,Z300⟩,⟨Z1129,(R (R Z5583 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u42 Z2155 42),Z6488,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3162 127),Z7118,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4946 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,Z5992,Z1393,Z1393⟩,⟨Z2454,Z6615,Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z7249,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,Z5187,Z708,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6130,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2701 49),Z6736,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3550,Z7433,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3858,(R Z7734 u104 104),(R Z167 u36 36)⟩,⟨Z951,(R (R Z5410 u22 22) u86 86),Z951,Z951⟩,⟨(R Z2024 u104 104),Z6302,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3002,(R Z6998 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4822 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1189 24),Z5740,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2249,Z6538,Z2249,Z2249⟩,⟨Z3208,Z7144,Z3208,Z3208⟩⟩,⟨⟨Z585,Z4983,Z585,Z585⟩,⟨Z1428,Z6023,Z1428,Z1428⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z6644 u104 104) u116 116),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3320,(R Z7278 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),Z5219,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z6156,Z1712,Z1712⟩,⟨Z2753,Z6778,Z2753,Z2753⟩,⟨Z3618,(R Z7583 u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3684,Z7651,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z758,Z5310,Z758,Z758⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6202,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u127 Z2840 127),Z6884,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4737 u26 26) u90 90),(R Z7808 u108 108),(R u1 Z201 1)⟩,⟨Z985,Z5503,Z985,Z985⟩,⟨(R Z2109 u33 33),Z6346,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z3068,Z7047,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),Z4895,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1277,Z5854,Z1277,Z1277⟩,⟨(R u42 Z2349 42),Z6566,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3237 63),Z7178,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5059 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,Z6070,Z1481,Z1481⟩,⟨(R u113 Z2573 113),(R Z6682 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3432,(R Z7350 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R Z7682 u116 116),(R u65 Z66 65)⟩,⟨(R u79 Z790 79),(R (R (R (R Z5338 u22 22) u26 26) u86 86) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1906 102),Z6228,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2880,Z6913,Z2880,Z2880⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4769,Z7839,(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5541 u26 26) u90 90),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u42 Z2143 42),Z6447,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7080,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z486,Z4924,Z486,Z486⟩,⟨Z1366,Z5954,Z1366,Z1366⟩,⟨(R u102 Z2389 102),Z6594,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3260 127),(R Z7231 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,(R (R Z5114 u26 26) u90 90),Z689,Z689⟩,⟨Z1530,Z6098,Z1530,Z1530⟩,⟨(R u113 Z2635 113),(R Z6707 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,Z7387,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,Z7719,(R u65 Z126 65)⟩,⟨(R (R Z914 u81 81) u90 90),(R (R Z5371 u22 22) u86 86),(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6272,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2946 113),(R Z6977 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4795 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1142,Z5606,Z1142,Z1142⟩,⟨Z2212,Z6502,Z2212,Z2212⟩,⟨Z3177,(R Z7123 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4950 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1401,Z6000,Z1401,Z1401⟩,⟨Z2476,Z6622,Z2476,Z2476⟩,⟨(R u127 Z3292 127),(R Z7254 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z714,(R (R Z5195 u22 22) u86 86),Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6138,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2717 49),Z6746,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3557,(R Z7448 u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3863,(R (R Z7749 u104 104) u108 108),(R u100 Z176 100)⟩,⟨(R Z965 u81 81),(R (R Z5414 u22 22) u86 86),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2029,Z6312,Z2029,Z2029⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7019 u104 104) u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z366,Z4835,Z366,Z366⟩,⟨(R u24 Z1199 24),Z5750,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u42 Z2258 42),(R Z6544 u104 104),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3214,(R Z7154 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z591,Z5006,Z591,Z591⟩,⟨Z1438,Z6028,Z1438,Z1438⟩,⟨(R u113 Z2530 113),(R Z6654 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z7285 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5232 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6824 u108 108),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3633,(R Z7616 u104 104),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7636 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z5260,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6170,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u102 Z2791 102),(R Z6845 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u100 Z182 100),Z3875,Z7755,(R u100 Z182 100)⟩,⟨(R u24 Z971 24),(R (R Z5423 u26 26) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6324 u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),(R Z7029 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,Z4857,Z390,Z390⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5827,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2315,(R Z6552 u108 108),Z2315,Z2315⟩,⟨Z3221,Z7159,Z3221,Z3221⟩⟩,⟨⟨Z603,Z5031,Z603,Z603⟩,⟨(R Z1443 u90 90),Z6038,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2542 49),(R Z6663 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,Z7297,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R (R Z7668 u104 104) u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),(R (R Z5324 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,Z6210,Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z6896 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4747,(R Z7822 u104 104),(R u65 Z226 65)⟩,⟨Z990,(R (R Z5518 u26 26) u90 90),Z990,Z990⟩,⟨(R (R Z2130 u97 97) u106 106),Z6416,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3087,Z7057,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z446 65),Z4900,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5859,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2358,Z6572,Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7184,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5084 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,Z6080,Z1496,Z1496⟩,⟨(R Z2593 u116 116),(R Z6688 u108 108),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3456,Z7360,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3761,(R Z7698 u104 104),Z87⟩,⟨Z810,(R (R Z5348 u22 22) u86 86),Z810,Z810⟩,⟨(R u102 Z1957 102),Z6244,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6925 u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u102 Z277 102),Z4780,(R (R Z7846 u108 108) u116 116),(R u102 Z277 102)⟩,⟨Z1064,(R (R Z5572 u26 26) u90 90),Z1064,Z1064⟩,⟨(R u42 Z2148 42),Z6464,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3127 63),Z7110,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4935,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1376,Z5964,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6602 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7240,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,Z5168,Z695,Z695⟩,⟨(R Z1549 u90 90),Z6106,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2665,Z6714,Z2665,Z2665⟩,⟨Z3517,Z7393,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R Z7726 u108 108),Z139⟩,⟨Z935,(R (R Z5394 u22 22) u86 86),Z935,Z935⟩,⟨Z1998,(R Z6282 u116 116),Z1998,Z1998⟩,⟨(R u113 Z2956 113),(R Z6985 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4810,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1174,Z5726,Z1174,Z1174⟩,⟨(R Z2238 u108 108),(R Z6522 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3196,(R Z7130 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4968 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,(R Z6011 u108 108),Z1412,Z1412⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6630 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3297 127),(R Z7267 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z719,(R (R Z5204 u22 22) u86 86),Z719,Z719⟩,⟨Z1644,Z6146,Z1644,Z1644⟩,⟨(R u113 Z2733 113),(R Z6759 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,(R Z7472 u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3661,Z7641,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z750 79),Z5288,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1798 100),Z6182,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,(R Z6867 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u100 Z186 100),Z3881,(R Z7762 u108 108),(R u100 Z186 100)⟩,⟨(R u24 Z976 24),Z5456,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2083,(R Z6332 u108 108),Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z7036,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4881,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1247,Z5831,Z1247,Z1247⟩,⟨Z2338,(R Z6557 u116 116),Z2338,Z2338⟩,⟨Z3225,(R Z7165 u108 108),Z3225,Z3225⟩⟩,⟨⟨(R Z613 u108 108),Z5043,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1447,Z6056,Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z6671,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R Z7338 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R Z7672 u104 104),(R u1 Z43 1)⟩,⟨(R u15 Z767 15),(R (R (R (R Z5328 u22 22) u26 26) u86 86) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6216 u108 108),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2860,Z6901,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4754 u26 26) u90 90),(R (R Z7826 u104 104) u108 108),(R u65 Z237 65)⟩,⟨Z1010,(R (R Z5526 u26 26) u90 90),Z1010,Z1010⟩,⟨(R Z2135 u97 97),Z6434,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3096,Z7066,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4905 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,Z5869,Z1344,Z1344⟩,⟨(R u42 Z2367 42),(R Z6583 u108 108),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3253 127),Z7191,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5102 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1503,Z6087,Z1503,Z1503⟩,⟨(R u49 Z2598 49),Z6696,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z7377 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,Z7710,(R u1 Z92 1)⟩,⟨(R (R Z887 u17 17) u22 22),(R (R Z5359 u22 22) u86 86),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u102 Z1967 102),Z6254,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2920 49),Z6931,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5578 u26 26) u90 90),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u42 Z2152 42),(R Z6476 u108 108),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3152 127),(R Z7115 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4940 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1389,Z5982,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6610 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7245 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z703,Z5179,Z703,Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6118,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2672 u36 36),Z6727,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3536,Z7397,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3829,(R Z7730 u116 116),(R Z164 u36 36)⟩,⟨Z948,(R (R Z5405 u22 22) u86 86),Z948,Z948⟩,⟨Z2016,Z6290,Z2016,Z2016⟩,⟨(R u42 Z2968 42),Z6991,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4815 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),Z5730,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2245 42),Z6534,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3201,(R Z7134 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z579,(R (R Z4976 u26 26) u90 90),Z579,Z579⟩,⟨Z1425,(R Z6018 u116 116),Z1425,Z1425⟩,⟨(R u49 Z2510 49),(R Z6638 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3316,(R (R Z7275 u104 104) u116 116),Z3316,Z3316⟩⟩,⟨⟨Z723,(R (R Z5208 u26 26) u90 90),Z723,Z723⟩,⟨Z1655,(R Z6152 u108 108),Z1655,Z1655⟩,⟨(R u113 Z2744 113),(R Z6774 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z7482 u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7647 u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z5303,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),Z6196,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2826 63),(R Z6877 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R (R Z7779 u104 104) u116 116),(R u1 Z195 1)⟩,⟨(R u24 Z981 24),Z5485,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u42 Z2093 42),(R Z6340 u116 116),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u127 Z3061 127),Z7042,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4891,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5835,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2345,Z6562,Z2345,Z2345⟩,⟨Z3229,Z7172,Z3229,Z3229⟩⟩,⟨⟨(R Z617 u108 108),Z5052,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1466,Z6064,Z1466,Z1466⟩,⟨(R u49 Z2550 49),(R Z6676 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,Z7343,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R (R Z7679 u108 108) u116 116),(R u65 Z63 65)⟩,⟨(R u79 Z787 79),(R (R (R (R Z5335 u22 22) u26 26) u86 86) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1900 102),(R Z6222 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u24 Z2874 24),(R Z6910 u104 104),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z247,Z4765,(R Z7832 u104 104),Z247⟩,⟨(R Z1020 u116 116),(R (R Z5537 u26 26) u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u42 Z2140 42),Z6442,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7075 u104 104),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u42 Z463 42),Z4919,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1362,Z5915,Z1362,Z1362⟩,⟨(R u102 Z2382 102),Z6588,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3257 127),Z7198,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z682,(R (R Z5110 u26 26) u90 90),Z682,Z682⟩,⟨(R (R Z1522 u22 22) u26 26),Z6094,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),(R Z6703 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7381 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z7716 u104 104),(R u65 Z116 65)⟩,⟨(R (R (R Z911 u81 81) u86 86) u90 90),(R (R Z5368 u22 22) u86 86),(R (R (R Z911 u81 81) u86 86) u90 90),(R (R (R Z911 u81 81) u86 86) u90 90)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6266 u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2932 49),(R Z6943 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4791 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1130 24),(R (R Z5585 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2156 42),Z6492,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3163 127),Z7119,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4947 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1394,Z5994,Z1394,Z1394⟩,⟨Z2465,Z6616,Z2465,Z2465⟩,⟨(R u63 Z3273 63),(R Z7250 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z709,Z5189,Z709,Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6131,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2705 49),Z6737,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3551,Z7436,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z173,Z3860,(R Z7741 u104 104),Z173⟩,⟨Z960,(R (R Z5411 u22 22) u86 86),Z960,Z960⟩,⟨(R Z2025 u104 104),Z6306,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3012 u106 106),Z6999,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z349,(R (R Z4823 u26 26) u90 90),Z349,Z349⟩,⟨(R u24 Z1190 24),Z5744,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2252,Z6539,Z2252,Z2252⟩,⟨Z3209,Z7151,Z3209,Z3209⟩⟩,⟨⟨Z587,Z4987,Z587,Z587⟩,⟨Z1429,Z6024,Z1429,Z1429⟩,⟨(R u113 Z2525 113),(R Z6646 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R Z7280 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5222 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6158 u116 116),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R Z2774 u38 38),(R Z6786 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3619,(R Z7590 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3686,(R Z7653 u104 104),Z35⟩,⟨(R u15 Z759 15),Z5311,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6203,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u127 Z2841 127),Z6889,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4738,(R (R Z7809 u108 108) u116 116),(R u1 Z211 1)⟩,⟨Z986,Z5506,Z986,Z986⟩,⟨Z2121,Z6348,Z2121,Z2121⟩,⟨Z3071,(R Z7048 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),Z4896,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1280,Z5855,Z1280,Z1280⟩,⟨Z2351,Z6567,Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z7179,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5070,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1482,Z6071,Z1482,Z1482⟩,⟨(R u113 Z2574 113),(R Z6683 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3433,Z7354,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z7685 u116 116),(R u65 Z67 65)⟩,⟨(R u79 Z791 79),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1917,Z6231,Z1917,Z1917⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6914 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4770 u26 26) u90 90),(R Z7840 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5561 u26 26) u90 90),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u42 Z2144 42),Z6448,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z3122 u108 108) u116 116),Z7081,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z496,Z4926,Z496,Z496⟩,⟨Z1369,Z5956,Z1369,Z1369⟩,⟨(R u102 Z2394 102),Z6595,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),(R Z7233 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z690,Z5125,Z690,Z690⟩,⟨Z1536,Z6099,Z1536,Z1536⟩,⟨(R u113 Z2636 113),(R Z6708 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R (R Z7389 u108 108) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,Z7722,(R u65 Z127 65)⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R (R Z5372 u22 22) u86 86),(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨(R u102 Z1975 102),(R Z6274 u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2947 113),Z6978,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4796 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1155,Z5630,Z1155,Z1155⟩,⟨Z2214,Z6504,Z2214,Z2214⟩,⟨Z3182,Z7124,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4951 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,(R Z6002 u104 104),Z1402,Z1402⟩,⟨Z2477,Z6623,Z2477,Z2477⟩,⟨(R u127 Z3293 127),Z7255,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z715,(R (R Z5196 u22 22) u86 86),Z715,Z715⟩,⟨Z1606,Z6139,Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z6747,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3561,(R Z7450 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3864,(R (R Z7751 u104 104) u116 116),(R u100 Z177 100)⟩,⟨(R Z966 u81 81),(R (R Z5415 u22 22) u86 86),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2038,Z6314,Z2038,Z2038⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7020 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z369 24),Z4836,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1200 24),Z5823,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2261,Z6547,Z2261,Z2261⟩,⟨Z3215,(R (R Z7155 u104 104) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z593,Z5008,Z593,Z593⟩,⟨Z1439,Z6030,Z1439,Z1439⟩,⟨(R u113 Z2531 113),(R Z6655 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z7286 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z5236,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,Z6164,Z1782,Z1782⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6826 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3635,(R Z7623 u108 108),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7638 u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z5264,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6172,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u102 Z2793 102),(R (R Z6864 u104 104) u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u100 Z183 100),Z3878,Z7758,(R u100 Z183 100)⟩,⟨Z973,(R (R Z5427 u26 26) u90 90),Z973,Z973⟩,⟨(R (R Z2052 u36 36) u38 38),Z6328,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),(R Z7030 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4877,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5828,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2316,Z6554,Z2316,Z2316⟩,⟨Z3222,Z7162,Z3222,Z3222⟩⟩,⟨⟨Z605,Z5033,Z605,Z605⟩,⟨(R Z1444 u90 90),Z6040,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2543 49),(R Z6664 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,Z7332,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R Z7669 u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),(R (R Z5325 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1886,Z6212,Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R Z6898 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4748,(R (R Z7823 u104 104) u108 108),(R u65 Z227 65)⟩,⟨Z998,(R (R Z5519 u26 26) u90 90),Z998,Z998⟩,⟨(R (R Z2131 u97 97) u106 106),Z6418,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3089,Z7058,Z3089,Z3089⟩⟩,⟨⟨(R u65 Z447 65),Z4901,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1287 u81 81),Z5863,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2360 42),(R Z6574 u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3250 127),(R Z7185 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5085 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,(R Z6082 u108 108),Z1497,Z1497⟩,⟨Z2594,(R Z6690 u116 116),Z2594,Z2594⟩,⟨Z3458,Z7361,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z7700 u108 108),Z88⟩,⟨Z864,(R (R Z5349 u22 22) u86 86),Z864,Z864⟩,⟨(R u102 Z1958 102),Z6246,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6927 u108 108),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u102 Z282 102),Z4781,(R (R Z7847 u108 108) u116 116),(R u102 Z282 102)⟩,⟨Z1069,(R (R Z5573 u26 26) u90 90),Z1069,Z1069⟩,⟨(R u42 Z2149 42),(R Z6468 u104 104),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3128 63),(R Z7111 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4937 u22 22) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1381,Z5966,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6604 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7241 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z696,Z5169,Z696,Z696⟩,⟨(R (R Z1551 u86 86) u90 90),Z6108,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2668 u36 36),Z6719,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3519,Z7394,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R Z7727 u116 116),Z141⟩,⟨(R Z939 u17 17),(R (R Z5395 u22 22) u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2001,(R Z6284 u116 116),Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z6987 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4811,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),Z5727,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2240 u108 108),(R Z6524 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3197,Z7131,Z3197,Z3197⟩⟩,⟨⟨Z562,(R (R Z4971 u26 26) u90 90),Z562,Z562⟩,⟨Z1413,(R Z6012 u108 108),Z1413,Z1413⟩,⟨(R Z2504 u104 104),(R Z6632 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),(R Z7272 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z720,(R (R Z5205 u22 22) u86 86),Z720,Z720⟩,⟨Z1645,Z6148,Z1645,Z1645⟩,⟨(R u113 Z2738 113),(R Z6761 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,(R Z7473 u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,Z7642,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z5289,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1799 100),Z6190,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),(R Z6868 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z187 100),Z3882,Z7765,(R u100 Z187 100)⟩,⟨(R u24 Z977 24),Z5460,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u42 Z2084 42),Z6334,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3051 127),Z7037,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4882,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1248,Z5832,Z1248,Z1248⟩,⟨Z2342,(R Z6558 u116 116),Z2342,Z2342⟩,⟨Z3226,(R Z7166 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R Z614 u108 108),Z5044,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1452,Z6058,Z1452,Z1452⟩,⟨(R u49 Z2547 49),Z6672,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,(R Z7340 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7673 u108 108),(R u1 Z44 1)⟩,⟨(R u15 Z768 15),(R (R (R (R Z5329 u22 22) u26 26) u86 86) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6218,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2870,Z6906,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z238 65),Z4760,(R Z7828 u104 104),(R u65 Z238 65)⟩,⟨(R Z1017 u88 88),(R (R Z5529 u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u42 Z2137 42),Z6436,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3097,Z7067,Z3097,Z3097⟩⟩,⟨⟨Z455,Z4908,Z455,Z455⟩,⟨Z1349,Z5870,Z1349,Z1349⟩,⟨(R u102 Z2376 102),(R Z6584 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3254 127),Z7192,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5103 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1504,Z6088,Z1504,Z1504⟩,⟨(R u49 Z2607 49),Z6699,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3465,(R (R Z7378 u104 104) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R (R Z7713 u104 104) u108 108),(R u1 Z104 1)⟩,⟨(R (R Z888 u17 17) u26 26),(R (R Z5360 u22 22) u86 86),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u102 Z1968 102),Z6256,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2921 49),Z6936,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4786 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5580 u26 26) u90 90),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u42 Z2153 42),(R Z6482 u116 116),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3153 127),Z7116,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4941 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1390,Z5990,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6611 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),Z7246,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z704,Z5183,Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6120,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2673 u36 36),Z6731,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3546,(R Z7427 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3830,(R Z7731 u116 116),(R Z165 u36 36)⟩,⟨Z949,(R (R Z5406 u22 22) u86 86),Z949,Z949⟩,⟨Z2019,Z6292,Z2019,Z2019⟩,⟨(R u42 Z2977 42),Z6993,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4820 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1187 24),Z5738,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 Z2246 42),Z6535,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3202,Z7135,Z3202,Z3202⟩⟩,⟨⟨Z580,(R (R Z4977 u26 26) u90 90),Z580,Z580⟩,⟨Z1426,(R Z6020 u116 116),Z1426,Z1426⟩,⟨(R u49 Z2514 49),(R Z6640 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7276 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),Z5211,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),Z6154,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6776 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z7486 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,Z7648,(R u65 Z25 65)⟩,⟨(R u79 Z755 79),Z5307,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z6198,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6881 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4735 u22 22) u86 86),(R (R Z7788 u108 108) u116 116),(R u1 Z199 1)⟩,⟨(R u24 Z982 24),Z5496,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2095,Z6342,Z2095,Z2095⟩,⟨(R u127 Z3062 127),Z7043,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4892,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1273,Z5836,Z1273,Z1273⟩,⟨Z2347,Z6563,Z2347,Z2347⟩,⟨(R u63 Z3232 63),Z7176,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,Z5054,Z618,Z618⟩,⟨Z1478,Z6066,Z1478,Z1478⟩,⟨(R u49 Z2551 49),(R (R Z6679 u108 108) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z7346 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R Z7680 u108 108),(R u65 Z64 65)⟩,⟨(R u79 Z788 79),(R (R (R (R Z5336 u22 22) u26 26) u86 86) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1901 102),(R Z6224 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u24 Z2875 24),Z6911,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z268 u22 22),Z4766,(R Z7833 u108 108),(R Z268 u22 22)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5539 u26 26) u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u42 Z2141 42),Z6444,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3119 u116 116),(R Z7077 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4921 u22 22) u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1363,Z5918,Z1363,Z1363⟩,⟨(R u102 Z2383 102),(R Z6590 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3258 127),Z7200,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z683,(R (R Z5111 u26 26) u90 90),Z683,Z683⟩,⟨(R (R Z1525 u22 22) u26 26),Z6095,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2633 113),(R Z6704 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z7382 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R Z7717 u104 104),(R u65 Z117 65)⟩,⟨(R (R (R Z912 u81 81) u86 86) u90 90),(R (R Z5369 u22 22) u86 86),(R (R (R Z912 u81 81) u86 86) u90 90),(R (R (R Z912 u81 81) u86 86) u90 90)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6268 u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2940 113),Z6971,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4793 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1136 24),Z5600,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,⟨(R u127 Z3164 127),Z7120,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4948 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1399,Z5996,Z1399,Z1399⟩,⟨Z2471,(R Z6618 u116 116),Z2471,Z2471⟩,⟨(R u63 Z3274 63),Z7251,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z710,(R (R Z5193 u22 22) u86 86),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6132,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6743 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3553,Z7445,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3861,(R Z7743 u108 108),(R u100 Z174 100)⟩,⟨Z961,(R (R Z5412 u22 22) u86 86),Z961,Z961⟩,⟨(R Z2027 u104 104),Z6309,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3013 u90 90),(R (R Z7017 u104 104) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z353,(R (R Z4825 u26 26) u90 90),Z353,Z353⟩,⟨(R u24 Z1191 24),Z5747,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u42 Z2254 42),Z6540,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3210,(R Z7152 u104 104),Z3210,Z3210⟩⟩,⟨⟨Z588,Z4989,Z588,Z588⟩,⟨Z1430,Z6026,Z1430,Z1430⟩,⟨(R u113 Z2526 113),(R Z6648 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3322,(R Z7283 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5223 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6159 u116 116),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2775 u22 22),(R Z6811 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3620,(R (R Z7613 u104 104) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3688,(R Z7655 u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6204,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2846 127),Z6890,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4740,(R (R Z7818 u104 104) u108 108),(R u1 Z213 1)⟩,⟨(R u24 Z987 24),(R (R Z5509 u26 26) u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2122,Z6410,Z2122,Z2122⟩,⟨Z3082,(R Z7050 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),Z4897,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5856,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2352,Z6568,Z2352,Z2352⟩,⟨(R u63 Z3242 63),(R Z7181 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5074 u22 22) u26 26) u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,Z6072,Z1490,Z1490⟩,⟨(R u113 Z2575 113),(R Z6684 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z7355 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,Z7687,(R u65 Z69 65)⟩,⟨(R u79 Z792 79),(R (R Z5341 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1923 u97 97),Z6232,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6915,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4773,(R (R Z7843 u108 108) u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5562 u26 26) u90 90),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u42 Z2145 42),Z6454,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7107,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z506 u90 90),Z4929,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1370,Z5958,Z1370,Z1370⟩,⟨(R Z2397 u106 106),Z6596,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3262 127),(R Z7235 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z691,Z5140,Z691,Z691⟩,⟨Z1542,Z6100,Z1542,Z1542⟩,⟨(R Z2645 u116 116),Z6711,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3500,(R Z7390 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R Z7723 u108 108),(R u65 Z128 65)⟩,⟨Z917,(R (R Z5391 u22 22) u86 86),Z917,Z917⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6276 u108 108),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2952 113),Z6981,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4797 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1167,Z5643,Z1167,Z1167⟩,⟨Z2230,(R Z6514 u108 108),Z2230,Z2230⟩,⟨Z3188,(R Z7125 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z551 79),Z4955,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,(R Z6004 u104 104),Z1403,Z1403⟩,⟨Z2478,Z6624,Z2478,Z2478⟩,⟨(R u127 Z3294 127),(R Z7258 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z716,(R (R Z5197 u22 22) u86 86),Z716,Z716⟩,⟨(R u24 Z1617 24),Z6140,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2727 113),Z6748,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,Z7451,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z179,Z3866,(R Z7752 u104 104),Z179⟩,⟨(R Z967 u81 81),(R (R Z5416 u22 22) u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2039,Z6316,Z2039,Z2039⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7021 u104 104),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z372 24),Z4851,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1201 24),Z5824,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2267 u36 36),Z6548,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3216,(R Z7156 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z594,Z5009,Z594,Z594⟩,⟨Z1440,Z6032,Z1440,Z1440⟩,⟨(R u113 Z2534 113),(R Z6656 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3345,(R Z7287 u116 116),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z743 79),Z5239,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,Z6166,Z1783,Z1783⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6832 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3639,(R Z7630 u116 116),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7639,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z5265,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1796 100),Z6174,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 Z2796 102),(R Z6865 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z184,Z3879,(R Z7759 u108 108),Z184⟩,⟨Z974,(R (R Z5428 u26 26) u90 90),Z974,Z974⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6330 u108 108),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3045 127),(R Z7031 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4878,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z5829,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2318,Z6555,Z2318,Z2318⟩,⟨Z3223,(R Z7163 u108 108),Z3223,Z3223⟩⟩,⟨⟨Z608,Z5034,Z608,Z608⟩,⟨Z1445,Z6042,Z1445,Z1445⟩,⟨(R u49 Z2544 49),Z6668,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,Z7333,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R (R Z7670 u104 104) u116 116),(R u1 Z41 1)⟩,⟨(R u15 Z765 15),(R (R Z5326 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1887,(R Z6214 u108 108),Z1887,Z1887⟩,⟨Z2855,Z6899,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z4749,(R (R (R Z7824 u104 104) u108 108) u116 116),(R u65 Z232 65)⟩,⟨Z999,(R (R Z5520 u26 26) u90 90),Z999,Z999⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6422 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3091,(R Z7063 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z449 65),Z4902,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z5864,Z1341,Z1341⟩,⟨(R u42 Z2361 42),(R Z6576 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3251 127),Z7186,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5086 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R Z6083 u108 108),Z1499,Z1499⟩,⟨(R u49 Z2596 49),(R Z6692 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R Z7363 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,Z7703,(R u1 Z89 1)⟩,⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z5350 u22 22) u86 86),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨(R u102 Z1959 102),Z6248,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2912,(R Z6929 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z284,Z4782,(R Z7849 u116 116),Z284⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5574 u26 26) u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u42 Z2150 42),Z6472,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3140 63),(R Z7113 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R (R (R Z4938 u22 22) u26 26) u86 86) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1382,Z5968,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6607,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7243 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z697,Z5170,Z697,Z697⟩,⟨(R (R Z1552 u86 86) u90 90),Z6110,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2670 u36 36),Z6720,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3521,(R Z7395 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3817,Z7728,Z158⟩,⟨(R Z940 u17 17),(R (R Z5396 u22 22) u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2002,Z6286,Z2002,Z2002⟩,⟨Z2961,(R Z6989 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4813 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),Z5728,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,Z6528,Z2241,Z2241⟩,⟨Z3198,(R Z7132 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z565,(R (R Z4973 u26 26) u90 90),Z565,Z565⟩,⟨Z1414,Z6015,Z1414,Z1414⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6634 u104 104) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3299 127),(R (R Z7273 u104 104) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z721,(R (R Z5206 u22 22) u86 86),Z721,Z721⟩,⟨(R Z1653 u88 88),(R Z6150 u108 108),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2739 113),Z6768,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3602,(R Z7479 u108 108),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z7645 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z5299,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1800 100),Z6194,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2815 63),(R Z6874 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z188,Z3884,(R Z7766 u116 116),Z188⟩,⟨Z979,Z5461,Z979,Z979⟩,⟨(R u42 Z2086 42),Z6336,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3056 127),Z7038,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4889,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5833,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2343,(R Z6559 u116 116),Z2343,Z2343⟩,⟨Z3227,(R Z7170 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R Z615 u108 108),Z5045,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1454,Z6062,Z1454,Z1454⟩,⟨(R u49 Z2548 49),(R Z6674 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,Z7341,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7677,(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6219,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2871,Z6907,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z239 65),Z4763,(R Z7829 u104 104),(R u65 Z239 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5531 u26 26) u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u42 Z2138 42),(R Z6438 u116 116),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3101,Z7070,Z3101,Z3101⟩⟩,⟨⟨Z459,Z4910,Z459,Z459⟩,⟨Z1350,Z5882,Z1350,Z1350⟩,⟨Z2377,Z6586,Z2377,Z2377⟩,⟨(R u127 Z3255 127),(R Z7195 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5104 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,(R Z6090 u116 116),Z1510,Z1510⟩,⟨(R u49 Z2609 49),Z6700,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,(R Z7379 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z113,Z3769,(R Z7714 u104 104),Z113⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5365 u22 22) u86 86),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u102 Z1969 102),Z6260,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2927 49),(R Z6939 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4787 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1075 u81 81),(R (R Z5581 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2154 42),Z6486,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3154 127),Z7117,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4944 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1392,Z5991,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6612 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),Z7247,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z705,Z5186,Z705,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6126,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,Z6732,Z2700,Z2700⟩,⟨Z3547,(R Z7429 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3854,Z7732,(R Z166 u36 36)⟩,⟨Z950,(R (R Z5409 u22 22) u86 86),Z950,Z950⟩,⟨Z2022,Z6298,Z2022,Z2022⟩,⟨Z2992,(R Z6994 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4821 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1188 24),Z5739,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2248,Z6536,Z2248,Z2248⟩,⟨Z3203,Z7136,Z3203,Z3203⟩⟩,⟨⟨Z581,Z4980,Z581,Z581⟩,⟨Z1427,Z6022,Z1427,Z1427⟩,⟨(R u49 Z2518 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7277 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),Z5218,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),Z6155,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2750,Z6777,Z2750,Z2750⟩,⟨Z3616,(R Z7573 u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,Z7650,(R u65 Z28 65)⟩,⟨(R u79 Z757 79),Z5308,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6200,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),(R Z6882 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4736,(R (R Z7798 u104 104) u108 108),(R u1 Z200 1)⟩,⟨(R u24 Z983 24),Z5499,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2102,Z6344,Z2102,Z2102⟩,⟨(R u127 Z3063 127),(R Z7046 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4894,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1274,Z5853,Z1274,Z1274⟩,⟨Z2348,Z6564,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z7177,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5057 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1479,Z6068,Z1479,Z1479⟩,⟨(R u113 Z2572 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,(R Z7348 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7681 u108 108),(R u65 Z65 65)⟩,⟨(R u79 Z789 79),(R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1905 102),Z6226,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u24 Z2878 24),(R Z6912 u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4768 u22 22) u86 86),(R Z7836 u108 108),(R Z269 u38 38)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z5540 u26 26) u90 90),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u42 Z2142 42),Z6446,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3120 u108 108),(R Z7079 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4923 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1364,(R Z5935 u108 108),Z1364,Z1364⟩,⟨(R u102 Z2388 102),(R Z6592 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3259 127),(R Z7220 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,(R (R Z5112 u26 26) u90 90),Z688,Z688⟩,⟨Z1529,Z6096,Z1529,Z1529⟩,⟨(R u113 Z2634 113),(R Z6706 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,Z7386,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R Z7718 u108 108),(R u65 Z118 65)⟩,⟨(R (R Z913 u81 81) u86 86),(R (R Z5370 u22 22) u86 86),(R (R Z913 u81 81) u86 86),(R (R Z913 u81 81) u86 86)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6270,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2943 113),(R Z6975 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4794 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1141,Z5604,Z1141,Z1141⟩,⟨Z2191,Z6495,Z2191,Z2191⟩,⟨(R u127 Z3166 127),(R Z7121 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4949 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1400,Z5998,Z1400,Z1400⟩,⟨Z2475,(R Z6620 u116 116),Z2475,Z2475⟩,⟨(R u127 Z3291 127),(R Z7252 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z711,(R (R (R (R Z5194 u22 22) u26 26) u86 86) u90 90),Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6136,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6745 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3555,(R Z7446 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z175,Z3862,(R Z7748 u104 104),Z175⟩,⟨(R Z964 u81 81),(R (R Z5413 u22 22) u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2028 u104 104),Z6310,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7018 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z365 24),Z4827,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1192 24),Z5748,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u42 Z2255 42),(R Z6542 u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3212,(R (R Z7153 u104 104) u108 108),Z3212,Z3212⟩⟩,⟨⟨Z590,Z5004,Z590,Z590⟩,⟨Z1437,Z6027,Z1437,Z1437⟩,⟨(R u113 Z2527 113),(R Z6652 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R (R Z7284 u108 108) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5224 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6160 u116 116),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6822 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3632,(R (R Z7615 u104 104) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3689,(R Z7662 u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z761 15),(R (R Z5316 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6206 u104 104),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),Z6891,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4743,(R Z7819 u104 104),(R u65 Z221 65)⟩,⟨(R u24 Z988 24),(R (R Z5510 u26 26) u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2125,Z6412,Z2125,Z2125⟩,⟨Z3085,Z7052,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z440 65),Z4898,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5857,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u42 Z2354 42),Z6570,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3247 63),Z7182,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5077 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,(R Z6074 u104 104),Z1494,Z1494⟩,⟨(R u113 Z2576 113),(R Z6686 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3437,(R Z7357 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7690 u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z793 79),(R (R Z5344 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1955 102),Z6234,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6916,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4776,(R Z7844 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5563 u26 26) u90 90),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u42 Z2146 42),Z6456,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3125 63),Z7108,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4933,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1371,Z5960,Z1371,Z1371⟩,⟨Z2401,Z6599,Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7236,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z693,Z5166,Z693,Z693⟩,⟨(R (R Z1547 u86 86) u90 90),Z6102,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2652,Z6712,Z2652,Z2652⟩,⟨Z3501,(R Z7391 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R (R Z7724 u108 108) u116 116),(R u65 Z129 65)⟩,⟨Z922,(R (R Z5392 u22 22) u86 86),Z922,Z922⟩,⟨Z1977,Z6278,Z1977,Z1977⟩,⟨(R u113 Z2953 113),Z6982,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4798 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,Z5648,Z1168,Z1168⟩,⟨(R Z2236 u108 108),Z6518,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3194,Z7126,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4963,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,Z6008,Z1404,Z1404⟩,⟨Z2479,Z6627,Z2479,Z2479⟩,⟨(R u127 Z3295 127),(R Z7260 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z717,(R (R Z5200 u22 22) u86 86),Z717,Z717⟩,⟨(R u24 Z1624 24),(R Z6142 u104 104),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2731 113),Z6752,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R (R Z7469 u104 104) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3868,(R Z7753 u104 104),(R u100 Z180 100)⟩,⟨(R Z969 u81 81),(R (R Z5418 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2040,Z6318,Z2040,Z2040⟩,⟨Z3018,(R Z7027 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z375,Z4855,Z375,Z375⟩,⟨(R u24 Z1202 24),Z5825,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2295,(R Z6550 u108 108),Z2295,Z2295⟩,⟨Z3218,(R Z7157 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z599,Z5010,Z599,Z599⟩,⟨(R Z1441 u90 90),Z6034,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6659,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3351,(R Z7290 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),Z5243,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1785,Z6167,Z1785,Z1785⟩,⟨(R u102 Z2782 102),Z6838,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3641,Z7634,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32023 ok32023)
