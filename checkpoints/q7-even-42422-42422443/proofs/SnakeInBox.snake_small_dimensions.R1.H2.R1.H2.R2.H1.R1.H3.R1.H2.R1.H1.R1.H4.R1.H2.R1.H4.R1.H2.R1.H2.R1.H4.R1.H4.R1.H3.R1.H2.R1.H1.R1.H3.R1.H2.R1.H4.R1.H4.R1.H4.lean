import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s34425 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13086818358) (lf 155653) (lf 155653)) (node (lf 15637733513) (lf 9297942734051098345516) (lf 15637733513) (lf 15637733513)) (node (lf 138003407855771) (lf 7453115184498247565320) (lf 138003407855771) (lf 138003407855771)) (node (lf 3440913) (lf 7748542328248197529636) (lf 3440913) (lf 3440913))) (node (node (lf 9740205143287027277830) (lf 7895909104260166680592) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941189365777) (lf 954858786567913518) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003074085041038983332) (lf 945830694713180168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 1098971775352143914) (lf 3440955) (lf 3440955))) (node (node (lf 26939175837705) (lf 85766739034136) (lf 26939175837705) (lf 26939175837705)) (node (lf 1613893) (lf 1135024762163740744) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 8707664920497642422284) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 1098986069003305028) (lf 3441009) (lf 3441009))) (node (node (lf 10537361555) (lf 131949449314328) (lf 10537361555) (lf 10537361555)) (node (lf 13893165199) (lf 1098959680724000788) (lf 13893165199) (lf 13893165199)) (node (lf 1693419988264583272) (lf 8560172037099036901396) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 131954482479128))) (node (node (node (lf 1597579) (lf 116561319460936) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 927836086473392172) (lf 129204361732267) (lf 129204361732267)) (node (lf 8389369885) (lf 6272631650169745866760) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 1062940778772693030) (lf 3522845) (lf 3522845))) (node (node (lf 13624254603) (lf 783705503623921680) (lf 13624254603) (lf 13624254603)) (node (lf 3422855189) (lf 116553870278710) (lf 3422855189) (lf 3422855189)) (node (lf 66528037642343) (lf 7453151215494289850380) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342663) (lf 108857825738800) (lf 3342663) (lf 3342663))) (node (node (lf 10403094675) (lf 1080958476085461016) (lf 10403094675) (lf 10403094675)) (node (lf 98530627489893313900199942) (lf 8855419056655101018196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 111225898279995991999184944) (lf 945832893736435724) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3391869) (lf 1044946171204436042) (lf 3391869) (lf 3391869))) (node (node (lf 10478164982626875768844) (lf 783712101901647900) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 120410819158163) (lf 1062940778773078054) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315707) (lf 1062930883168403476) (lf 16846315707) (lf 16846315707)) (lf 107212853280796))) (node (node (node (lf 10000343173) (lf 1080980471888609364) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964941) (lf 8855401020266358947884) (lf 59926403964941) (lf 59926403964941)) (node (lf 1876131) (lf 765686709618032648) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 9002956955159259398182) (lf 3309863) (lf 3309863))) (node (node (lf 80999653353768227677749252) (lf 1134986279256506384) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11585104751532957909018) (lf 131949449314358) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181262891) (lf 8707601870102859120652) (lf 7181262891) (lf 7181262891)) (node (lf 3195219) (lf 7305793456577180106802) (lf 3195219) (lf 3195219))) (node (node (lf 1946329093) (lf 131948911968280) (lf 1946329093) (lf 1946329093)) (node (lf 6107553867) (lf 747672311309844488) (lf 6107553867) (lf 6107553867)) (node (lf 16577880275) (lf 8707601874500905631764) (lf 16577880275) (lf 16577880275)) (lf 774708755769425936)) (node (node (lf 1269911) (lf 7822257242551085383708) (lf 1269911) (lf 1269911)) (node (lf 51132995510293) (lf 945863680263340100) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056891) (lf 7748398213060121411620) (lf 1056891) (lf 1056891)) (lf 837764099630121004))) (node (node (node (lf 10134560903) (lf 79168461275152) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 837765193034842158) (lf 15906218125) (lf 15906218125)) (node (lf 7852630117) (lf 8707664918298619166728) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 8707664936990316838954) (lf 3244337) (lf 3244337))) (node (node (lf 5301723147) (lf 927820696129224720) (lf 5301723147) (lf 5301723147)) (node (lf 1417373) (lf 963872582892437562) (lf 1417373) (lf 1417373)) (node (lf 110016824881924623630630956) (lf 8707628891700623392780) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244381) (lf 1098976173398655026) (lf 3244381) (lf 3244381))) (node (node (lf 117657878806662) (lf 138546787188760) (lf 117657878806662) (lf 117657878806662)) (node (lf 7315480589) (lf 909804096918732812) (lf 7315480589) (lf 7315480589)) (node (lf 138554908754148) (lf 909808493555744788) (lf 138554908754148) (lf 138554908754148)) (lf 107212048367632)) (node (node (lf 11611185285) (lf 9298113862040845713436) (lf 11611185285) (lf 11611185285)) (node (lf 12618104422856248573974) (lf 1044950569250971730) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 7453286336677250744356) (lf 3187075) (lf 3187075)) (lf 94568939716652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908873) (lf 963864884029079596) (lf 1908873) (lf 1908873)) (node (lf 137453652033690) (lf 9002641686692668473352) (lf 137453652033690) (lf 137453652033690)) (node (lf 3375385) (lf 9002920925262728740900) (lf 3375385) (lf 3375385))) (node (node (lf 79174032212100) (lf 9297861653864642740240) (lf 79174032212100) (lf 79174032212100)) (node (lf 1369121227842879504) (lf 9298122879135705120814) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7986798631) (lf 1062924286098636808) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 882803388063301680) (lf 3350935) (lf 3350935))) (node (node (lf 10035244966473436872712) (lf 981870486713761816) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 97926681115941660810297348) (lf 131949449314376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194343) (lf 882782498953134092) (lf 16175194343) (lf 16175194343)) (node (lf 3539313) (lf 909835982554611782) (lf 3539313) (lf 3539313))) (node (node (lf 12550627475) (lf 774704901438930972) (lf 12550627475) (lf 12550627475)) (node (lf 1974479) (lf 882795693293994020) (lf 1974479) (lf 1974479)) (node (lf 8389615731) (lf 8560181044298291658772) (lf 8389615731) (lf 8389615731)) (lf 138551552344088))) (node (node (node (lf 1089541) (lf 13087211592) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 1080958476085690412) (lf 129205167055019) (lf 129205167055019)) (node (lf 778319) (lf 7305649318299359805448) (lf 778319) (lf 778319)) (node (lf 3473695) (lf 7305793449980110340134) (lf 3473695) (lf 3473695))) (node (node (lf 13624369291) (lf 7822203192758487072784) (lf 13624369291) (lf 13624369291)) (node (lf 169328146415636) (lf 8053653558) (lf 169328146415636) (lf 169328146415636)) (node (lf 66528037642313) (lf 8707529812508821061644) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195211) (lf 111056849027120) (lf 3195211) (lf 3195211))) (node (node (lf 14161207443) (lf 837765192095219736) (lf 14161207443) (lf 14161207443)) (node (lf 1035945575865442498) (lf 1135023662652391508) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194345) (lf 1098955282677727244) (lf 16175194345) (lf 16175194345)) (node (lf 3506557) (lf 9003056054142271029322) (lf 3506557) (lf 3506557))) (node (node (lf 10537312397) (lf 8855220867485170778140) (lf 10537312397) (lf 10537312397)) (node (lf 133605361344659) (lf 1098971775352168490) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298289549712696230074) (lf 9003074038853966594068) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 963859940924637212))) (node (node (node (lf 11074117765) (lf 1080983770423492698) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 9298140892434703007788) (lf 59926403915789) (lf 59926403915789)) (node (lf 1892515) (lf 801715503818473480) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 9003056034351061729318) (lf 3244331) (lf 3244331))) (node (node (lf 95117487743109) (lf 8043618164838932889616) (lf 95117487743109) (lf 95117487743109)) (node (lf 16845856947) (lf 954865381221662778) (lf 16845856947) (lf 16845856947)) (node (lf 15906726059) (lf 6567788564747913576460) (lf 15906726059) (lf 15906726059)) (node (lf 3342675) (lf 8707746006181656166450) (lf 3342675) (lf 3342675))) (node (node (lf 85771907383428) (lf 927843783054671896) (lf 85771907383428) (lf 85771907383428)) (node (lf 99740291233317385788735498) (lf 909801897895477256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 7748380189865518874644) (lf 16309182643) (lf 16309182643)) (lf 89619861782544)) (node (node (lf 2214830105) (lf 9297996768450533867548) (lf 2214830105) (lf 2214830105)) (node (lf 14295916741) (lf 1098986069003329604) (lf 14295916741) (lf 14295916741)) (node (lf 1007711) (lf 9002776810074652622884) (lf 1007711) (lf 1007711)) (lf 94562832375852))) (node (node (node (lf 13355835527) (lf 954842291477086224) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060971) (lf 837765196256067630) (lf 61026184060971) (lf 61026184060971)) (node (lf 7852564517) (lf 7748515291257270468616) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 882798991627550762) (lf 3391797) (lf 3391797))) (node (node (lf 9731956871) (lf 9298113855443775946768) (lf 9731956871) (lf 9731956871)) (node (lf 516155) (lf 1080966173204283450) (lf 516155) (lf 516155)) (node (lf 139104396091621) (lf 891789696731316236) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195235) (lf 891820484533469252) (lf 3195235) (lf 3195235))) (node (node (lf 1261025489527685140) (lf 113257751363608) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7315628045) (lf 1062926485121916940) (lf 7315628045) (lf 7315628045)) (node (lf 138554908639444) (lf 1062930883168043028) (lf 138554908639444) (lf 138554908639444)) (lf 94560953065496)) (node (node (lf 1368103) (lf 9298122869240100470812) (lf 1368103) (lf 1368103)) (node (lf 16577650887) (lf 129749620613212) (lf 16577650887) (lf 16577650887)) (node (lf 3260675) (lf 9002812838871671652388) (lf 3260675) (lf 3260675)) (lf 1135014320024813612)))) (node (node (node (node (lf 1335429) (lf 954870335869190202) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 1135001672419295276) (lf 58827831894059) (lf 58827831894059)) (node (lf 68725718605909) (lf 6567707497755597504520) (lf 68725718605909) (lf 68725718605909)) (node (lf 3490073) (lf 1062939679261425700) (lf 3490073) (lf 3490073))) (node (node (lf 5033271307) (lf 774698305577123856) (lf 5033271307) (lf 5033271307)) (node (lf 1369155862660481040) (lf 1135002771931463726) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15638257863) (lf 9003074032256896827400) (lf 15638257863) (lf 15638257863)) (node (lf 3260741) (lf 1098976173398310960) (lf 3260741) (lf 3260741))) (node (node (lf 9731940489) (lf 783720896249823256) (lf 9731940489) (lf 9731940489)) (node (lf 1026937276495052932) (lf 8855392031758801862734) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 891789698207891468) (lf 16040911023) (lf 16040911023)) (node (lf 3424633) (lf 1062958370959097926) (lf 3424633) (lf 3424633))) (node (node (lf 14698373275) (lf 7822194192156302082076) (lf 14698373275) (lf 14698373275)) (node (lf 1728595) (lf 90166329573412) (lf 1728595) (lf 1728595)) (node (lf 8255266907) (lf 909808494763917332) (lf 8255266907) (lf 8255266907)) (lf 783715955829489692))) (node (node (node (lf 4630585349) (lf 138551552344136) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 7896134299634698403884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 876647) (lf 8707601867903835865096) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 8560172046994641551398) (lf 3195173) (lf 3195173))) (node (node (lf 1946263563) (lf 9297942718657935556624) (lf 1946263563) (lf 1946263563)) (node (lf 11437260579116744491030) (lf 1135020364117164086) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 13282196226605860028488) (lf 738667307924226060) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457357) (lf 1062964968028782640) (lf 3457357) (lf 3457357))) (node (node (lf 7748434236364146507923) (lf 963865983540641816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8486466157489704943750) (lf 9298239994716249522262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679251) (lf 6272631656766815633428) (lf 7852679251) (lf 7852679251)) (node (lf 3408255) (lf 1098993765584699474) (lf 3408255) (lf 3408255))) (node (node (lf 270351) (lf 927827290380222492) (lf 270351) (lf 270351)) (node (lf 1744981) (lf 6376095792) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227619420) (lf 747687704271306788) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1080971123422527516))) (node (node (node (lf 13221798021) (lf 131952335061104) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 837765192095285294) (lf 95119232770189) (lf 95119232770189)) (node (lf 1990851) (lf 74772965097480) (lf 1990851) (lf 1990851)) (node (lf 3457325) (lf 891806189405732906) (lf 3457325) (lf 3457325))) (node (node (lf 774698310208405636) (lf 927820693310603280) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 138001260044443) (lf 102262635036730) (lf 138001260044443) (lf 138001260044443)) (node (lf 16846250155) (lf 8560036924712169029644) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 8707755013380910923826) (lf 3424599) (lf 3424599))) (node (node (lf 954848892909928580) (lf 102262634922008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1053955576127045770) (lf 1062924286098661384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867093) (lf 6567806583544469602324) (lf 68727597867093) (lf 68727597867093)) (lf 107212047974416)) (node (node (lf 319523) (lf 1080949679992668188) (lf 319523) (lf 319523)) (node (lf 16443416773) (lf 1062958370959122502) (lf 16443416773) (lf 16443416773)) (node (lf 2056439) (lf 909817289648767012) (lf 2056439) (lf 2056439)) (lf 954857684640227372))) (node (node (node (lf 1122313) (lf 1134986279256260624) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 981880382318772270) (lf 131403384971431) (lf 131403384971431)) (node (lf 15638241477) (lf 9002893888271801679880) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 891806190882308138) (lf 3359031) (lf 3359031))) (node (node (lf 13892706443) (lf 9298140877041540218896) (lf 13892706443) (lf 13892706443)) (node (lf 565315) (lf 1080977167783411784) (lf 565315) (lf 565315)) (node (lf 1135039063399416036) (lf 1044912086343614476) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178857) (lf 8560199085085080240196) (lf 3178857) (lf 3178857))) (node (node (lf 1269787) (lf 116556286296088) (lf 1269787) (lf 1269787)) (node (lf 43435743043599) (lf 801722103908155412) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 801722103706828820) (lf 7986667575) (lf 7986667575)) (lf 95668450738200)) (node (node (lf 11745419399) (lf 1134992876326813724) (lf 11745419399) (lf 11745419399)) (node (lf 1108003719927611542) (lf 1099008059235991647) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3350935) (lf 882795693092667428) (lf 3350935) (lf 3350935)) (lf 107214061240366)))) (node (node (node (node (lf 1335431) (lf 102265521111098) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8043618180232095678508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68725718605853) (lf 666607517815701512) (lf 68725718605853) (lf 68725718605853)) (node (lf 3391773) (lf 9003074047650059616292) (lf 3391773) (lf 3391773))) (node (node (lf 5033517067) (lf 8043555114444149587984) (lf 5033517067) (lf 5033517067)) (node (lf 102266595197074) (lf 1080966172666970166) (lf 102266595197074) (lf 102266595197074)) (node (lf 16577781927) (lf 666609713886167052) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 107758314094640) (lf 3211591) (lf 3211591))) (node (node (lf 3422724115) (lf 927836086473162776) (lf 3422724115) (lf 3422724115)) (node (lf 56630151028807) (lf 1080977168320561230) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856946281) (lf 909804096717406220) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539321) (lf 9003074066341757288518) (lf 3539321) (lf 3539321))) (node (node (lf 10477894764999764770828) (lf 774704905868115996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 102158438002440724053245970) (lf 882796792805621798) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599019) (lf 945837291782946836) (lf 16980599019) (lf 16980599019)) (lf 837759151358033948))) (node (node (node (lf 2483200005) (lf 113262784872526) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 9298086849239174463532) (lf 26941055131661) (lf 26941055131661)) (node (lf 1892581) (lf 8707610875103090622472) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 8707755006783841157158) (lf 3326245) (lf 3326245))) (node (node (lf 1946296333) (lf 963849490866290704) (lf 1946296333) (lf 1946296333)) (node (lf 1531963) (lf 1080981565829988406) (lf 1531963) (lf 1531963)) (node (lf 1925227) (lf 7453223273088327909388) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 134148203970608) (lf 3457359) (lf 3457359))) (node (node (lf 1946361877) (lf 4832280600) (lf 1946361877) (lf 1946361877)) (node (lf 57729259970569) (lf 1135039055815180400) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 7453223277486374420500) (lf 16577896691) (lf 16577896691)) (node (lf 3539327) (lf 1099005860212703324) (lf 3539327) (lf 3539327))) (node (node (lf 778267) (lf 85769960472604) (lf 778267) (lf 778267)) (node (lf 64327135158341) (lf 882803389875388466) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599029) (lf 6567806592340562624548) (lf 16980599029) (lf 16980599029)) (lf 783720904101576748))) (node (node (node (lf 4764803079) (lf 138551552344184) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 963865983540707374) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315726437) (lf 7231925392399170682888) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1098971775351783466) (lf 3457327) (lf 3457327))) (node (node (lf 1171471) (lf 1080943082922901520) (lf 1171471) (lf 1171471)) (node (lf 2072763) (lf 9298086856935755857978) (lf 2072763) (lf 2072763)) (node (lf 8389533805) (lf 6567806579146423091212) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 945853784457363506) (lf 3391835) (lf 3391835))) (node (node (lf 5838675991) (lf 117653516124184) (lf 5838675991) (lf 5838675991)) (node (lf 7315480645) (lf 747674510333100044) (lf 7315480645) (lf 7315480645)) (node (lf 8389566549) (lf 9002776801278559600660) (lf 8389566549) (lf 8389566549)) (lf 981874338628845584)) (node (node (lf 1400995) (lf 927827293198991388) (lf 1400995) (lf 1400995)) (node (lf 1098995421161226388) (lf 1044946171204460618) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658067577) (lf 1062939679261065252) (lf 8658067577) (lf 8658067577)) (lf 1080958476085461027))) (node (node (node (lf 40133852274697) (lf 6862891436130552741904) (lf 40133852274697) (lf 40133852274697)) (node (lf 130853629149350) (lf 7822347324439237607470) (lf 130853629149350) (lf 130853629149350)) (node (lf 15906676901) (lf 909801897694150664) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 8707773023381373927466) (lf 3506487) (lf 3506487))) (node (node (lf 7600842263877932630150) (lf 774704900767711256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1614019) (lf 116556286296136) (lf 1614019) (lf 1614019)) (node (lf 1135037413930598572) (lf 7305712370893166362636) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178861) (lf 8560235113882099269700) (lf 3178861) (lf 3178861))) (node (node (lf 6107144219) (lf 1135024762163740696) (lf 6107144219) (lf 6107144219)) (node (lf 13893198023) (lf 945837291984273428) (lf 13893198023) (lf 13893198023)) (node (lf 70926621122665) (lf 7305793440084505690132) (lf 70926621122665) (lf 70926621122665)) (lf 4832387096)) (node (node (lf 11208532105) (lf 7600842279266732589100) (lf 11208532105) (lf 11208532105)) (node (lf 51133398278219) (lf 630578717843881992) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326217) (lf 891802892347424804) (lf 3326217) (lf 3326217)) (lf 95668451344430))))) (node (node (node (node (node (lf 90119) (lf 116561319460918) (lf 90119) (lf 90119)) (node (lf 1351817) (lf 94562832269356) (lf 1351817) (lf 1351817)) (node (lf 138003407790235) (lf 630578720796672008) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457297) (lf 909817290856939556) (lf 3457297) (lf 3457297))) (node (node (lf 9740205143287027277828) (lf 8043483056850111528976) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 62125695688749) (lf 9298113871936450363438) (lf 62125695688749) (lf 62125695688749)) (node (lf 1892455) (lf 8707809033486695284744) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 8707908131370195288106) (lf 3473723) (lf 3473723))) (node (node (lf 26940249612297) (lf 927827290380009496) (lf 26940249612297) (lf 26940249612297)) (node (lf 5704851525) (lf 1080983764853276744) (lf 5704851525) (lf 5704851525)) (node (lf 7449960495) (lf 9002812825677532119052) (lf 7449960495) (lf 7449960495)) (node (lf 3457393) (lf 8707908145663846449220) (lf 3457393) (lf 3457393))) (node (node (lf 10537361547) (lf 1135039055815114776) (lf 10537361547) (lf 10537361547)) (node (lf 16040714383) (lf 1098959680724262932) (lf 16040714383) (lf 16040714383)) (node (lf 1693423836756623464) (lf 8707745989688981749780) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 10939727896))) (node (node (node (lf 1335443) (lf 119859854393416) (lf 1335443) (lf 1335443)) (node (lf 102815948431499) (lf 954857684640268332) (lf 102815948431499) (lf 102815948431499)) (node (lf 12839492372788973043740) (lf 738665108900970504) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3359007) (lf 801731999311478822) (lf 3359007) (lf 3359007))) (node (node (lf 11476787339) (lf 6862972500923845558288) (lf 11476787339) (lf 11476787339)) (node (lf 7852154917) (lf 117653516124214) (lf 7852154917) (lf 7852154917)) (node (lf 66527500755017) (lf 7748299120674179547148) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424585) (lf 1044943972181000240) (lf 3424585) (lf 3424585))) (node (node (lf 12013707411) (lf 94566053412888) (lf 12013707411) (lf 12013707411)) (node (lf 98531217785703672605851654) (lf 9298140914424935563348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577380161132323242032) (lf 9002956940865608237068) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3416479) (lf 1062960569982353482) (lf 3416479) (lf 3416479))) (node (node (lf 86322065875085) (lf 7600842270470639566876) (lf 86322065875085) (lf 86322065875085)) (node (lf 133605361377491) (lf 1098969576328912934) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 1098959680724238356) (lf 16846250203) (lf 16846250203)) (lf 927831143905607708))) (node (node (node (lf 11074084997) (lf 116561319755860) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 963864886311043116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925351) (lf 8560054936911655288840) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 1062940778773053478) (lf 3326247) (lf 3326247))) (node (node (lf 86321394720907) (lf 837748700360425488) (lf 86321394720907) (lf 86321394720907)) (node (lf 11585104751532957843482) (lf 1135039055815114806) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040960235) (lf 9002749775282748817420) (lf 16040960235) (lf 16040960235)) (node (lf 3227987) (lf 7453367409167124955186) (lf 3227987) (lf 3227987))) (node (node (lf 5704491029) (lf 8053506072) (lf 5704491029) (lf 5704491029)) (node (lf 7181295691) (lf 74773166424072) (lf 7181295691) (lf 7181295691)) (node (lf 16577880243) (lf 9002749779680795328532) (lf 16577880243) (lf 16577880243)) (lf 774698305241579536)) (node (node (lf 1269903) (lf 7896044218846057807900) (lf 1269903) (lf 1269903)) (node (lf 64327672045589) (lf 107758515617860) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056887) (lf 765702102780821540) (lf 1056887) (lf 1056887)) (lf 878304193461829676))) (node (node (node (lf 11208302727) (lf 837748699420622864) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 7822257252446690033710) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7315693637) (lf 9002812823478508863496) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 9002812842170206535722) (lf 3309873) (lf 3309873))) (node (node (lf 5301723143) (lf 9298086833846011674640) (lf 5301723143) (lf 5301723143)) (node (lf 2072749) (lf 9298122885732774887482) (lf 2072749) (lf 2072749)) (node (lf 139104396091627) (lf 9002776796880513089548) (lf 139104396091627) (lf 139104396091627)) (node (lf 3318163) (lf 8707908135768241799218) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 954876376337989656) (lf 13745439023113) (lf 13745439023113)) (node (lf 7315628101) (lf 945832893937762316) (lf 7315628101) (lf 7315628101)) (node (lf 138554908754132) (lf 945837291111579668) (lf 138554908754132) (lf 138554908754132)) (lf 1134996725959720976)) (node (node (lf 15369347237) (lf 8043744272225569259548) (lf 15369347237) (lf 15369347237)) (node (lf 14430134471) (lf 1062964968028889170) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 801730899799851044) (lf 3195139) (lf 3195139)) (lf 107213927415852)))) (node (node (node (node (lf 1106053) (lf 102259413696547) (lf 1106053) (lf 1106053)) (node (lf 127554490237064) (lf 981879282806997036) (lf 127554490237064) (lf 127554490237064)) (node (lf 137453651968154) (lf 6051198663690790535176) (lf 137453651968154) (lf 137453651968154)) (node (lf 3408153) (lf 945846087875969060) (lf 3408153) (lf 3408153))) (node (node (lf 1138699) (lf 6420241635954756255760) (lf 1138699) (lf 1138699)) (node (lf 1369155862660497452) (lf 981880384332185646) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6912794663) (lf 1098953083654471688) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 97862709297200) (lf 3547567) (lf 3547567))) (node (node (lf 10035244966473436856328) (lf 1080949679992307736) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 125358554259650) (lf 1135039055815114824) (lf 125358554259650) (lf 125358554259650)) (node (lf 16175194319) (lf 8560172032700990390284) (lf 16175194319) (lf 16175194319)) (node (lf 3252619) (lf 8560199086184591867974) (lf 3252619) (lf 3252619))) (node (node (lf 14698111123) (lf 6862963500321660567580) (lf 14698111123) (lf 14698111123)) (node (lf 1695889) (lf 891802892548751396) (lf 1695889) (lf 1695889)) (node (lf 8389615723) (lf 8707754996888236507156) (lf 8389615723) (lf 8389615723)) (lf 774704900767768604))) (node (node (node (lf 872488965) (lf 138546787188771) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 94566053642284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 843877) (lf 7453223270889304653832) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 7453367402570055188518) (lf 3490079) (lf 3490079))) (node (node (lf 13624500363) (lf 8043564121643404345360) (lf 13624500363) (lf 13624500363)) (node (lf 169332575715364) (lf 138546787188790) (lf 169332575715364) (lf 169332575715364)) (node (lf 13282160193960349040712) (lf 9002677717688710758412) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244363) (lf 1062960569982206000) (lf 3244363) (lf 3244363))) (node (node (lf 12013756563) (lf 95662343831576) (lf 12013756563) (lf 12013756563)) (node (lf 963883583311200390) (lf 981902374564741206) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177961) (lf 8707908114877520871436) (lf 16175177961) (lf 16175177961)) (node (lf 3539325) (lf 9003074068540780544074) (lf 3539325) (lf 3539325))) (node (node (lf 86321998758028) (lf 783712105122873372) (lf 86321998758028) (lf 86321998758028)) (node (lf 8929188018558074372242) (lf 107758515421232) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2072701) (lf 747687701318516772) (lf 2072701) (lf 2072701)) (lf 981874339434151964))) (node (node (node (lf 13221601413) (lf 119859854639194) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 1080958476622889004) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1990891) (lf 882780298319101960) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 9003074048749571244070) (lf 3309867) (lf 3309867))) (node (node (lf 95118293082253) (lf 8855274904083629555728) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550758555) (lf 963872580610621498) (lf 12550758555) (lf 12550758555)) (node (lf 16040943819) (lf 7231871351402665394188) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 9002893911361545863218) (lf 3391829) (lf 3391829))) (node (node (lf 954848892909928580) (lf 954865381221548056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 129207314800843) (lf 945830694914506760) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 747678908178284564) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212047826960)) (node (node (lf 2214830097) (lf 954848888547246108) (lf 2214830097) (lf 2214830097)) (node (lf 16443416787) (lf 945864779774967878) (lf 16443416787) (lf 16443416787)) (node (lf 974959) (lf 801730896981262372) (lf 974959) (lf 974959)) (lf 107213927022636))) (node (node (node (lf 11208417415) (lf 963849490866044944) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 9297996778346138517550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6778560549) (lf 882780299929878536) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 8560172049193664806954) (lf 3424565) (lf 3424565))) (node (node (lf 11745239183) (lf 8855401004873196158992) (lf 11745239183) (lf 11745239183)) (node (lf 516151) (lf 9298239979323086733370) (lf 516151) (lf 516151)) (node (lf 132507057823917) (lf 909804095509233676) (lf 132507057823917) (lf 132507057823917)) (node (lf 3228003) (lf 8707755023276515573828) (lf 3228003) (lf 3228003))) (node (node (lf 1261021641035644936) (lf 963886874261880856) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1495254456089526284) (lf 1098955282677751820) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2023543) (lf 1098959680723877908) (lf 2023543) (lf 2023543)) (lf 94568939094040)) (node (node (lf 56628540203047) (lf 981870488727535644) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036119) (lf 134148203995228) (lf 14430036119) (lf 14430036119)) (node (lf 3285391) (lf 7305793448880598712356) (lf 3285391) (lf 3285391)) (lf 95668450803758)))) (node (node (node (node (lf 1597573) (lf 981891933633462330) (lf 1597573) (lf 1597573)) (node (lf 58827026554891) (lf 837764093523214380) (lf 58827026554891) (lf 58827026554891)) (node (lf 51133398294557) (lf 7231790284410349322248) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522841) (lf 1098968476817260580) (lf 3522841) (lf 3522841))) (node (node (lf 2885804043) (lf 7600833256674315042832) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 102259413696566) (lf 1466419) (lf 1466419)) (node (lf 16040911047) (lf 6051198665889813790732) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 891820483057057840) (lf 3293509) (lf 3293509))) (node (node (lf 79724123619464) (lf 94561624227864) (lf 79724123619464) (lf 79724123619464)) (node (lf 1026937276495052932) (lf 8043744299713359953998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040714415) (lf 8560181039900245147660) (lf 16040714415) (lf 16040714415)) (node (lf 3449251) (lf 1098987168514932806) (lf 3449251) (lf 3449251))) (node (node (lf 8043618171440365453450) (lf 7895981168451274506268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033618214931) (lf 1044925280483532836) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255266875) (lf 8560199058696801173524) (lf 8255266875) (lf 8255266875)) (lf 878297595318222876))) (node (node (node (lf 1409392645) (lf 954876383787122766) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 8043708252224643252268) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 942183) (lf 9002749773083725561864) (lf 942183) (lf 942183)) (node (lf 3227941) (lf 8707745999584586399782) (lf 3227941) (lf 3227941))) (node (node (lf 3020005387) (lf 837748699420868624) (lf 3020005387) (lf 3020005387)) (node (lf 11437512784544503578662) (lf 1080980466318344246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16175145191) (lf 6567779557548658819084) (lf 16175145191) (lf 16175145191)) (node (lf 3359055) (lf 1098993765584617520) (lf 3359055) (lf 3359055))) (node (node (lf 1220629) (lf 1080959575597105176) (lf 1220629) (lf 1220629)) (node (lf 57729259987013) (lf 1135024762164019286) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852679219) (lf 738671705970737172) (lf 7852679219) (lf 7852679219)) (node (lf 3441023) (lf 9003056058540317540434) (lf 3441023) (lf 3441023))) (node (node (lf 778273) (lf 954848888547098652) (lf 778273) (lf 778273)) (node (lf 51132995625029) (lf 127550328922160) (lf 51132995625029) (lf 51132995625029)) (node (lf 14020102025499227553884) (lf 8560036937906308562980) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 107212853674012))) (node (node (node (lf 7231862348606289805445) (lf 131954482544752) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 95662343897134) (lf 130303739125925) (lf 130303739125925)) (node (lf 1990819) (lf 1044909887320358920) (lf 1990819) (lf 1990819)) (node (lf 3359023) (lf 93464662769706) (lf 3359023) (lf 3359023))) (node (node (lf 774704907479523466) (lf 954842291477479440) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1126002723126591642) (lf 1135009369000837178) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15772246187) (lf 8707610877302113878028) (lf 15772246187) (lf 15772246187)) (node (lf 3473751) (lf 9002902918560800620594) (lf 3473751) (lf 3473751))) (node (node (lf 116558702747780) (lf 1135009369000722456) (lf 116558702747780) (lf 116558702747780)) (node (lf 1053962173196812426) (lf 1098953083654496264) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389599349) (lf 7231889370199221420052) (lf 8389599349) (lf 8389599349)) (lf 927831143100301328)) (node (node (lf 352291) (lf 85769960620060) (lf 352291) (lf 352291)) (node (lf 14295802005) (lf 1098987168514957382) (lf 14295802005) (lf 14295802005)) (node (lf 2056431) (lf 945846087204601892) (lf 2056431) (lf 2056431)) (lf 954870334929666092))) (node (node (node (lf 13745036271623) (lf 6346382602065745772560) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384971407) (lf 1080959575597318190) (lf 131403384971407) (lf 131403384971407)) (node (lf 15638241445) (lf 7453376393276635529224) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 8560181056392919564330) (lf 3408183) (lf 3408183))) (node (node (lf 11745222791) (lf 1080943083460100112) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 1135020364117164104) (lf 581699) (lf 581699)) (node (lf 9298240007368016167084) (lf 1062926485121531916) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211625) (lf 8707773037675025088580) (lf 3211625) (lf 3211625))) (node (node (lf 1946378259) (lf 1135023662652096536) (lf 1946378259) (lf 1946378259)) (node (lf 12322920488879339946054) (lf 882786897200971796) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880279) (lf 8560090972305744085012) (lf 16577880279) (lf 16577880279)) (lf 13086670872)) (node (node (lf 15503581351) (lf 783720896786710572) (lf 15503581351) (lf 15503581351)) (node (lf 1761493) (lf 5460866824533992112136) (lf 1761493) (lf 1761493)) (node (lf 3178761) (lf 8560172045895129923620) (lf 3178761) (lf 3178761)) (lf 927848737299611694)))) (node (node (node (node (lf 1597575) (lf 107214866939962) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 8855274919476792344620) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8389369941) (lf 8559955857719852957704) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 8707628905994274553894) (lf 3440925) (lf 3440925))) (node (node (lf 9597722763) (lf 8855211853688846254096) (lf 9597722763) (lf 9597722763)) (node (lf 133053390676130) (lf 102262634922038) (lf 133053390676130) (lf 133053390676130)) (node (lf 15503777959) (lf 6567707499954620760076) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 1044942872669356080) (lf 3227975) (lf 3227975))) (node (node (lf 5570207763) (lf 954857684640038936) (lf 5570207763) (lf 5570207763)) (node (lf 43435608825863) (lf 9298239990318203011150) (lf 43435608825863) (lf 43435608825863)) (node (lf 62129722695729) (lf 8560199054298754662412) (lf 62129722695729) (lf 62129722695729)) (node (lf 3187075) (lf 945866978596896842) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875818004) (lf 9297933718055750565916) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 102158438020455122562727954) (lf 891803992060379174) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599003) (lf 8707809040083765051412) (lf 16980599003) (lf 16980599003)) (lf 837755297094647836))) (node (node (node (lf 4630683653) (lf 1135020366734786638) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416811) (lf 8855392013067104190508) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925349) (lf 765686706665242632) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 8560199068592405823526) (lf 3162407) (lf 3162407))) (node (node (lf 3020038157) (lf 981863889644208144) (lf 3020038157) (lf 3020038157)) (node (lf 67623924883483) (lf 117655797940278) (lf 67623924883483) (lf 67623924883483)) (node (lf 8255283307) (lf 7748371178268217606156) (lf 8255283307) (lf 8255283307)) (node (lf 3490127) (lf 1062977062656868400) (lf 3490127) (lf 3490127))) (node (node (lf 46731190542357) (lf 113254932594712) (lf 46731190542357) (lf 46731190542357)) (node (lf 1477237857281687620) (lf 630578720997998600) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16846332147) (lf 7748371182666264117268) (lf 16846332147) (lf 16846332147)) (node (lf 734172510832263184) (lf 1099008059235991644) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 188431) (lf 1134992876326273052) (lf 188431) (lf 188431)) (node (lf 46734814781461) (lf 97862910967858) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599021) (lf 7231889378995314442276) (lf 16980599021) (lf 16980599021)) (lf 783720897659125804))) (node (node (node (lf 2617368583) (lf 702640708586242064) (lf 2617368583) (lf 2617368583)) (node (lf 11611185293) (lf 1080959575597170734) (lf 11611185293) (lf 11611185293)) (node (lf 7852597349) (lf 7305712368694143107080) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 7453286339975785627690) (lf 3506479) (lf 3506479))) (node (node (lf 1140973579) (lf 79172890853392) (lf 1140973579) (lf 1140973579)) (node (lf 12550774941) (lf 8855392020763685584954) (lf 12550774941) (lf 12550774941)) (node (lf 68727060930605) (lf 7231889365801174908940) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 9002956961756329164850) (lf 3490139) (lf 3490139))) (node (node (lf 5838921751) (lf 119852807815192) (lf 5838921751) (lf 5838921751)) (node (lf 5033730061) (lf 76972189679628) (lf 5033730061) (lf 5033730061)) (node (lf 139104664576213) (lf 801722100888240148) (lf 139104664576213) (lf 139104664576213)) (lf 981891930814890000)) (node (node (lf 1466531) (lf 9298086840443081441308) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1062960569982378058) (lf 1761367) (lf 1761367)) (node (lf 8658067569) (lf 1098968476816900132) (lf 8658067569) (lf 8658067569)) (lf 1080958479508570156))) (node (node (node (lf 9739988966106397196292) (lf 702640711539064848) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130853629149326) (lf 927837188803641390) (lf 130853629149326) (lf 130853629149326)) (node (lf 16443547845) (lf 8560199052099731406856) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 9002920928561263624234) (lf 3522871) (lf 3522871))) (node (node (lf 1187857) (lf 783712100156669976) (lf 1187857) (lf 1187857)) (node (lf 1630403) (lf 1135023662652096584) (lf 1630403) (lf 1630403)) (node (lf 1135039063399366828) (lf 7453286323483111211020) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3244397) (lf 9002956971651933814852) (lf 3244397) (lf 3244397))) (node (node (lf 3959644179) (lf 1080983764853276696) (lf 3959644179) (lf 3959644179)) (node (lf 16040714443) (lf 81370236551188) (lf 16040714443) (lf 16040714443)) (node (lf 13872528070710259515496) (lf 7453367392674450538516) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 13086818328)) (node (node (lf 15637733541) (lf 7822203208151649861676) (lf 15637733541) (lf 15637733541)) (node (lf 104576584825608357357895706) (lf 6567671468958578475016) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 8560181053094384680996) (lf 3178765) (lf 3178765)) (lf 1135002774548742190))))) (node (node (node (node (node (lf 155655) (lf 131952334995510) (lf 155655) (lf 155655)) (node (lf 1908901) (lf 927836086473244716) (lf 1908901) (lf 1908901)) (node (lf 137453652033738) (lf 8559919828922833928200) (lf 137453652033738) (lf 137453652033738)) (node (lf 3490065) (lf 8560199067492894195748) (lf 3490065) (lf 3490065))) (node (node (lf 9731907719) (lf 8855139796094808195088) (lf 9731907719) (lf 9731907719)) (node (lf 62125695688721) (lf 8855401021365870575662) (lf 62125695688721) (lf 62125695688721)) (node (lf 7047274567) (lf 9002956938666584981512) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 9003056036550084984874) (lf 3506491) (lf 3506491))) (node (node (lf 10035172900632860393480) (lf 954848888546885656) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 6778691653) (lf 119854821228616) (lf 6778691653) (lf 6778691653)) (node (lf 7449731119) (lf 7305793435686459179020) (lf 7449731119) (lf 7449731119)) (node (lf 3482023) (lf 9003056050843736145988) (lf 3482023) (lf 3482023))) (node (node (lf 12550643867) (lf 138546787581976) (lf 12550643867) (lf 12550643867)) (node (lf 113813078204559) (lf 765702102982148132) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693423836756607080) (lf 9002893894868871446548) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 13087211544))) (node (node (node (lf 1597587) (lf 131952334995528) (lf 1597587) (lf 1597587)) (node (lf 129204227498123) (lf 963864884029227052) (lf 129204227498123) (lf 129204227498123)) (node (lf 778331) (lf 6567779555349635563528) (lf 778331) (lf 778331)) (node (lf 3408159) (lf 8707664934791293583398) (lf 3408159) (lf 3408159))) (node (node (lf 13624270987) (lf 783705504831881232) (lf 13624270987) (lf 13624270987)) (node (lf 7852154901) (lf 119852807815222) (lf 7852154901) (lf 7852154901)) (node (lf 66528037642341) (lf 666609716838957068) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490121) (lf 1062958370958917680) (lf 3490121) (lf 3490121))) (node (node (lf 14161191059) (lf 1135001672419213336) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821732469624815622) (lf 1080980466855444564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577380161132323209264) (lf 1044912086343974924) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3441021) (lf 1098989367538188362) (lf 3441021) (lf 3441021))) (node (node (lf 10537361557) (lf 7822203199355556839452) (lf 10537361557) (lf 10537361557)) (node (lf 120410953375891) (lf 882798991828877354) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250171) (lf 8707908119275567382548) (lf 16846250171) (lf 16846250171)) (lf 927848736091652124))) (node (node (node (lf 13221568645) (lf 1135023667417153620) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 9298122878036193493036) (lf 59926672416805) (lf 59926672416805)) (node (lf 1990887) (lf 8707628889501600137224) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 1098969576328888358) (lf 3162411) (lf 3162411))) (node (node (lf 95117487743115) (lf 7600896307069098344464) (lf 95117487743115) (lf 95117487743115)) (node (lf 12550824107) (lf 138546787582006) (lf 12550824107) (lf 12550824107)) (node (lf 16846266603) (lf 6272640659568023879692) (lf 16846266603) (lf 16846266603)) (node (lf 3277139) (lf 882803389674061874) (lf 3277139) (lf 3277139))) (node (node (lf 117108525670547) (lf 138546787041304) (lf 117108525670547) (lf 117108525670547)) (node (lf 58829979639883) (lf 882780300131205128) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315731) (lf 6567788569145960087572) (lf 16846315731) (lf 16846315731)) (lf 878296495001272336)) (node (node (lf 1237135) (lf 8855274910680699322396) (lf 1237135) (lf 1237135)) (node (lf 64327135043605) (lf 1044942872669577284) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007735) (lf 8560054952304818077732) (lf 1007735) (lf 1007735)) (lf 94562832187427))) (node (node (node (lf 13355786375) (lf 79169669234704) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 7896044228741662457902) (lf 1433647) (lf 1433647)) (node (lf 7315693605) (lf 7305793433487435923464) (lf 7315693605) (lf 7315693605)) (node (lf 3326257) (lf 7305793452179133595690) (lf 3326257) (lf 3326257))) (node (node (lf 5301985295) (lf 8855391997673941401616) (lf 5301985295) (lf 5301985295)) (node (lf 2072733) (lf 8855419042361449857082) (lf 2072733) (lf 2072733)) (node (lf 132507057873069) (lf 801717702841729036) (lf 132507057873069) (lf 132507057873069)) (node (lf 3514795) (lf 9003056040948131495986) (lf 3514795) (lf 3514795))) (node (node (lf 18143619751945) (lf 963883575726948376) (lf 18143619751945) (lf 18143619751945)) (node (lf 6241689613) (lf 76972190040076) (lf 6241689613) (lf 6241689613)) (node (lf 134706416615636) (lf 81370034864148) (lf 134706416615636) (lf 134706416615636)) (lf 1135014318145765392)) (node (node (lf 15369281669) (lf 8855401011470265925660) (lf 15369281669) (lf 15369281669)) (node (lf 16577650899) (lf 1098993765584724050) (lf 16577650899) (lf 16577650899)) (node (lf 3219847) (lf 8560090981101837107236) (lf 3219847) (lf 3219847)) (lf 1135001672419213347)))) (node (node (node (node (lf 1138821) (lf 102259413770298) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1080958476085542956) (lf 1400875) (lf 1400875)) (node (lf 1126020317460381850) (lf 6272559592575707807752) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424537) (lf 8707809048879858073636) (lf 3424537) (lf 3424537))) (node (node (lf 1812045835) (lf 774698304369164304) (lf 1812045835) (lf 1812045835)) (node (lf 11216124826914795126800) (lf 1080959576134516782) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040927463) (lf 8707908112678497615880) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 1044932977064558640) (lf 3178821) (lf 3178821))) (node (node (lf 9731956877) (lf 85769960259608) (lf 9731956877) (lf 9731956877)) (node (lf 116561454579844) (lf 138546787582024) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175194287) (lf 8707745985290935238668) (lf 16175194287) (lf 16175194287)) (node (lf 3375481) (lf 8707773038774536716358) (lf 3375481) (lf 3375481))) (node (node (lf 12550627467) (lf 774704902646890524) (lf 12550627467) (lf 12550627467)) (node (lf 1974417) (lf 909817291058266148) (lf 1974417) (lf 1974417)) (node (lf 8389615707) (lf 9002902902068126203924) (lf 8389615707) (lf 8389615707)) (lf 774708756574732316))) (node (node (node (lf 1409359877) (lf 138549404860488) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810658) (lf 1135001672419442732) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 876645) (lf 738665111853760520) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 7748515307749944885286) (lf 3522847) (lf 3522847))) (node (node (lf 1155085) (lf 8855220860888101011472) (lf 1155085) (lf 1155085)) (node (lf 169332575715348) (lf 1080977167783411766) (lf 169332575715348) (lf 169332575715348)) (node (lf 13282196222757368004680) (lf 6125057699778824273932) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342667) (lf 1098989367538040880) (lf 3342667) (lf 3342667))) (node (node (lf 14161240211) (lf 927837185984806936) (lf 14161240211) (lf 14161240211)) (node (lf 1035941177349128326) (lf 9298140915524447191126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507124990184) (lf 9003056020057410568204) (lf 132507124990184) (lf 132507124990184)) (node (lf 3359103) (lf 1044950569250947154) (lf 3359103) (lf 3359103))) (node (node (lf 270363) (lf 9297942725255005323292) (lf 270363) (lf 270363)) (node (lf 8929206032956583854226) (lf 108858027065392) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329366109) (lf 7231871364596804927524) (lf 68727329366109) (lf 68727329366109)) (lf 981891931620196380))) (node (node (node (lf 11074183301) (lf 1135026963804553306) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 9298239971626505338924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1925315) (lf 891787497708060680) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 801734195516145706) (lf 3326251) (lf 3326251))) (node (node (lf 6346382602072256233604) (lf 837748703581650960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16845856939) (lf 981886979388538938) (lf 16845856939) (lf 16845856939)) (node (lf 16040943787) (lf 7453232280287582666764) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 891810588928819250) (lf 3490133) (lf 3490133))) (node (node (lf 116558702747794) (lf 963872580610506776) (lf 116558702747794) (lf 116558702747794)) (node (lf 1053962173398212802) (lf 74773166784520) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 8707610881700160389140) (lf 2007157) (lf 2007157)) (lf 837759150552727568)) (node (node (lf 2214797329) (lf 963856087936204828) (lf 2214797329) (lf 2214797329)) (node (lf 14295916693) (lf 108858027245638) (lf 14295916693) (lf 14295916693)) (node (lf 974943) (lf 882795691481890852) (lf 974943) (lf 974943)) (lf 927848737165393964))) (node (node (node (lf 13355901063) (lf 1080943082922508304) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 927837185985019950) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906709733) (lf 8560172030501967134728) (lf 15906709733) (lf 15906709733)) (node (lf 3506485) (lf 8707746001783609655338) (lf 3506485) (lf 3506485))) (node (node (lf 13892722831) (lf 963849493148254224) (lf 13892722831) (lf 13892722831)) (node (lf 516143) (lf 1135009369001230394) (lf 516143) (lf 516143)) (node (lf 139104396091565) (lf 945832893065068556) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309923) (lf 9002902928456405270596) (lf 3309923) (lf 3309923))) (node (node (lf 1261025489527685128) (lf 981901273039798296) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1495254456089477132) (lf 738671709124853780) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8121147479) (lf 7231925398996240449556) (lf 8121147479) (lf 8121147479)) (lf 94562496643096)) (node (node (lf 10847144907794593103878) (lf 1080949680529866780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16577650839) (lf 1062977062656868447) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 7453367401470543560740) (lf 3293443) (lf 3293443)) (lf 837765199141748782)))) (node (node (node (node (lf 1138823) (lf 1080966176089964602) (lf 1138823) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 7822257251347178405932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8389369947) (lf 7305577260705321746440) (lf 8389369947) (lf 8389369947)) (node (lf 3244315) (lf 8707908128071660404772) (lf 3244315) (lf 3244315))) (node (node (lf 2885902347) (lf 7822194185559232315408) (lf 2885902347) (lf 2885902347)) (node (lf 3959873587) (lf 963872580610506806) (lf 3959873587) (lf 3959873587)) (node (lf 16040911015) (lf 6124985642184786214924) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 909834881834975280) (lf 3342661) (lf 3342661))) (node (node (lf 1204243) (lf 837764092583575576) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 963883578008715342) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 8707754992490189996044) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473785) (lf 8707908146763358076998) (lf 3473785) (lf 3473785))) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 102158438020456222141603906) (lf 1062939679261450276) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255135803) (lf 8707773011286746021908) (lf 8255135803) (lf 8255135803)) (lf 107212853133340))) (node (node (node (lf 2483134469) (lf 1080977171206242382) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8855364991469339918380) (lf 1417261) (lf 1417261)) (node (lf 942187) (lf 7231871349203642138632) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 9002893904764476096550) (lf 3260709) (lf 3260709))) (node (node (lf 1140957189) (lf 79169669480464) (lf 1140957189) (lf 1140957189)) (node (lf 11437512784544503578646) (lf 116556286296118) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16175145189) (lf 7231862344203410636812) (lf 16175145189) (lf 16175145189)) (node (lf 3408207) (lf 127550328897584) (lf 3408207) (lf 3408207))) (node (node (lf 1677893651) (lf 95665565057048) (lf 1677893651) (lf 1677893651)) (node (lf 40136939708425) (lf 1080983765390327898) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255332403) (lf 7231862348601457147924) (lf 8255332403) (lf 8255332403)) (node (lf 3473791) (lf 9003074072938827055186) (lf 3473791) (lf 3473791))) (node (node (lf 221207) (lf 963856087936057372) (lf 221207) (lf 221207)) (node (lf 64327672045651) (lf 129749620351024) (lf 64327672045651) (lf 64327672045651)) (node (lf 14020088513050675347548) (lf 8707610890496253411364) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 1135014318951071772))) (node (node (node (lf 1105927) (lf 1135039058432458864) (lf 1105927) (lf 1105927)) (node (lf 11611234445) (lf 927837185984872494) (lf 11611234445) (lf 11611234445)) (node (lf 8929278100447367282850) (lf 1062924286098276360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408175) (lf 1044928579018031146) (lf 3408175) (lf 3408175))) (node (node (lf 774704907278172292) (lf 963849490866438160) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1532077) (lf 8855364999165921312826) (lf 1532077) (lf 1532077)) (node (lf 9224444023324234301610) (lf 9002758782482003574796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 8707773027779420438578) (lf 3490135) (lf 3490135))) (node (node (lf 1237015) (lf 113254932742168) (lf 1237015) (lf 1237015)) (node (lf 8634058124478159274122) (lf 666609717040283660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121131093) (lf 8560054943508725055508) (lf 8121131093) (lf 8121131093)) (lf 927848735286345744)) (node (node (lf 1351843) (lf 1134992876326420508) (lf 1351843) (lf 1351843)) (node (lf 16443416725) (lf 945866978798223434) (lf 16443416725) (lf 16443416725)) (node (lf 2023663) (lf 90166127886372) (lf 2023663) (lf 2023663)) (lf 963877534184423468))) (node (node (node (lf 40133315338247) (lf 6420169578360718196752) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403384938639) (lf 95665565270062) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 8707755008982864412714) (lf 3424567) (lf 3424567))) (node (node (lf 13892706439) (lf 9298239956233342550032) (lf 13892706439) (lf 13892706439)) (node (lf 614467) (lf 981901273039798344) (lf 614467) (lf 614467)) (node (lf 1080994218402152620) (lf 1098955282677366796) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3309929) (lf 9002920942854914785348) (lf 3309929) (lf 3309929))) (node (node (lf 1946378251) (lf 1080981565829988376) (lf 1946378251) (lf 1946378251)) (node (lf 12322920488879339945998) (lf 891794096455729172) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577781975) (lf 8707664924895688933396) (lf 16577781975) (lf 16577781975)) (lf 107214866432024)) (node (node (lf 1035923583015338118) (lf 6862972516317008347180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1753300) (lf 6051162634893771505672) (lf 1753300) (lf 1753300)) (node (lf 3211529) (lf 8707745998485074772004) (lf 3211529) (lf 3211529)) (lf 954870335063883822)))) (node (node (node (node (lf 1204363) (lf 1135014320964337722) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 837764096744439852) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241820701) (lf 8707529810309797806088) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 882796790993518630) (lf 3473693) (lf 3473693))) (node (node (lf 10403029131) (lf 774698308798349328) (lf 10403029131) (lf 10403029131)) (node (lf 133052920774802) (lf 1135009369000722486) (lf 133052920774802) (lf 133052920774802)) (node (lf 9076870068535266164902) (lf 7231790286609372577804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 1062957271447273520) (lf 3260743) (lf 3260743))) (node (node (lf 5570453523) (lf 963864884028997656) (lf 5570453523) (lf 5570453523)) (node (lf 47834057990151) (lf 1135020364117508174) (lf 47834057990151) (lf 47834057990151)) (node (lf 70926084186161) (lf 8707773006888699510796) (lf 70926084186161) (lf 70926084186161)) (node (lf 3219847) (lf 8707809069770579001418) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875817996) (lf 783712100693688348) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102158438020456222074355730) (lf 91265841201190) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980598971) (lf 9002956945263654748180) (lf 16980598971) (lf 16980598971)) (lf 878304192388087836))) (node (node (node (lf 4630814725) (lf 1135020368882270286) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 954857687056285740) (lf 24741897609229) (lf 24741897609229)) (node (lf 1990885) (lf 7231889363602151653384) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 8707773021182350671910) (lf 3211559) (lf 3211559))) (node (node (lf 3020005381) (lf 1080943082922754064) (lf 3020005381) (lf 3020005381)) (node (lf 11584834533905444192282) (lf 1135024762163740726) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315742795) (lf 738667310877016076) (lf 7315742795) (lf 7315742795)) (node (lf 3539279) (lf 1099005860212703280) (lf 3539279) (lf 3539279))) (node (node (lf 1677893637) (lf 116553870131224) (lf 1677893637) (lf 1677893637)) (node (lf 1477237857281671176) (lf 666607518017028104) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16443662547) (lf 738671708923527188) (lf 16443662547) (lf 16443662547)) (node (lf 878287698908119056) (lf 9003074085033454960744) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 778263) (lf 837755297430192156) (lf 778263) (lf 778263)) (node (lf 64327135158293) (lf 891820484734795844) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549869) (lf 7305676355290286866468) (lf 16980549869) (lf 16980549869)) (lf 94568939175980))) (node (node (node (lf 4765048839) (lf 774698303697911824) (lf 4765048839) (lf 4765048839)) (node (lf 15906218149) (lf 95665565122606) (lf 15906218149) (lf 15906218149)) (node (lf 7047258181) (lf 801715506637062152) (lf 7047258181) (lf 7047258181)) (node (lf 3178801) (lf 7748434245155675324458) (lf 3178801) (lf 3178801))) (node (node (lf 3154255887) (lf 1134986279256653840) (lf 3154255887) (lf 3154255887)) (node (lf 16980074669) (lf 954865383637680186) (lf 16980074669) (lf 16980074669)) (node (lf 7584194605) (lf 7305676342096147333132) (lf 7584194605) (lf 7584194605)) (node (lf 3539291) (lf 1044932977064902706) (lf 3539291) (lf 3539291))) (node (node (lf 14429642899) (lf 131948912115736) (lf 14429642899) (lf 14429642899)) (node (lf 7315628107) (lf 882782499154460684) (lf 7315628107) (lf 7315628107)) (node (lf 139104664461525) (lf 882786895388868628) (lf 139104664461525) (lf 139104664461525)) (lf 1080953530431176720)) (node (node (lf 1351717) (lf 8855392004271011168284) (lf 1351717) (lf 1351717)) (node (lf 65426781003847) (lf 1098989367538212938) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658034801) (lf 7231925407792333471780) (lf 8658034801) (lf 8658034801)) (lf 1080958476085649452))) (node (node (node (lf 9740205138888510980100) (lf 7600761199080276983824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130853629116558) (lf 9298086850338686091310) (lf 130853629116558) (lf 130853629116558)) (node (lf 16443547813) (lf 8707773004689676255240) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 9002956957358282653738) (lf 3359035) (lf 3359035))) (node (node (lf 26939175854093) (lf 85765531074584) (lf 26939175854093) (lf 26939175854093)) (node (lf 1663171) (lf 1080981565829988424) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 801717705660317708) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 1044942872669552708) (lf 3375473) (lf 3375473))) (node (node (lf 6107389979) (lf 119854821228568) (lf 6107389979) (lf 6107389979)) (node (lf 13893197967) (lf 1044916484390510612) (lf 13893197967) (lf 13893197967)) (node (lf 13872528070710259515496) (lf 7748515297854340235284) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 116559171977240)) (node (node (lf 1368201) (lf 7895990184446622285868) (lf 1368201) (lf 1368201)) (node (lf 138003407855819) (lf 7231754255613330292744) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293453) (lf 8707755005684329529380) (lf 3293453) (lf 3293453)) (lf 1135014320159031342))))) (node (node (node (node (node (lf 155659) (lf 13087211574) (lf 155659) (lf 155659)) (node (lf 15637717129) (lf 954857684640120876) (lf 15637717129) (lf 15637717129)) (node (lf 120410617757850) (lf 8707493781512778776584) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522833) (lf 8707773020082839044132) (lf 3522833) (lf 3522833))) (node (node (lf 9731907717) (lf 702640714760290320) (lf 9731907717) (lf 9731907717)) (node (lf 62125695672337) (lf 963865985822670894) (lf 62125695672337) (lf 62125695672337)) (node (lf 7047274535) (lf 1044909887320719368) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 9003074050948594499626) (lf 3522875) (lf 3522875))) (node (node (lf 10035244966473436872716) (lf 963856087935844376) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 5704818693) (lf 1135026961187029064) (lf 5704818693) (lf 5704818693)) (node (lf 16175194347) (lf 7453367388276404027404) (lf 16175194347) (lf 16175194347)) (node (lf 3506545) (lf 9003074065242245660740) (lf 3506545) (lf 3506545))) (node (node (lf 14698127515) (lf 6420241642551826022428) (lf 14698127515) (lf 14698127515)) (node (lf 1071970524325265550) (lf 90166329212964) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056315) (lf 891794096254402580) (lf 2056315) (lf 2056315)) (lf 138549404860440))) (node (node (node (lf 7158066364012550996100) (lf 131954482479176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 981879282807144492) (lf 102816082649227) (lf 102816082649227)) (node (lf 778327) (lf 7231862342004387381256) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 9002812839971183280166) (lf 3440927) (lf 3440927))) (node (node (lf 11476885643) (lf 7600842263873569800208) (lf 11476885643) (lf 11476885643)) (node (lf 7852040213) (lf 131948912115766) (lf 7852040213) (lf 7852040213)) (node (lf 66527500738633) (lf 8559955859918876213260) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162443) (lf 1098987168514752560) (lf 3162443) (lf 3162443))) (node (node (lf 12013723795) (lf 95661135872024) (lf 12013723795) (lf 12013723795)) (node (lf 98531217821735768159698950) (lf 9298239993616737894484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194349) (lf 1062926485121892364) (lf 16175194349) (lf 16175194349)) (node (lf 3473789) (lf 8707908148962381332554) (lf 3473789) (lf 3473789))) (node (node (lf 10537361549) (lf 7895990175650529263644) (lf 10537361549) (lf 10537361549)) (node (lf 133605092909203) (lf 945849386612178986) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846119099) (lf 9003056024455457079316) (lf 16846119099) (lf 16846119099)) (lf 954870333855924252))) (node (node (node (lf 10000375941) (lf 1080983768276009050) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 981879284820557868) (lf 59926672416781) (lf 59926672416781)) (node (lf 1892547) (lf 9002776794681489833992) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 8707908129171172032550) (lf 3195179) (lf 3195179))) (node (node (lf 86321394720901) (lf 7822257235954015617040) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550824091) (lf 927843783054786618) (lf 12550824091) (lf 12550824091)) (node (lf 15906726091) (lf 747674507178983436) (lf 15906726091) (lf 15906726091)) (node (lf 3293523) (lf 8560172053591711318066) (lf 3293523) (lf 3293523))) (node (node (lf 117108525670533) (lf 102259413696536) (lf 117108525670533) (lf 117108525670533)) (node (lf 50033081278475) (lf 891787499385962504) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315699) (lf 7231871355800711905300) (lf 16846315699) (lf 16846315699)) (lf 878297594512916496)) (node (node (lf 10335993998) (lf 837755300651417628) (lf 10335993998) (lf 10335993998)) (node (lf 12544308438262509764628) (lf 1062957271447494724) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007727) (lf 8707628904894762926116) (lf 1007727) (lf 1007727)) (lf 94568939323436))) (node (node (node (lf 11208351879) (lf 927820693310210064) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 8855274920576303972398) (lf 26941189349415) (lf 26941189349415)) (node (lf 7852564549) (lf 7453367386077380771848) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 7453367404769078444074) (lf 3375413) (lf 3375413))) (node (node (lf 9731956875) (lf 954842293893496848) (lf 9731956875) (lf 9731956875)) (node (lf 138550948757660) (lf 981886981401952314) (lf 138550948757660) (lf 138550948757660)) (node (lf 139104127639725) (lf 882782497342357516) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162467) (lf 9003074055346641010738) (lf 3162467) (lf 3162467))) (node (node (lf 10330320810210796666888) (lf 1080977167783411736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7315431437) (lf 1044912086343999500) (lf 7315431437) (lf 7315431437)) (node (lf 1135041812513980628) (lf 1044916484390125588) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 107212852920344)) (node (node (lf 1026915284114751620) (lf 963856090218020892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430134423) (lf 127550328922204) (lf 14430134423) (lf 14430134423)) (node (lf 3227907) (lf 8707664933691781955620) (lf 3227907) (lf 3227907)) (lf 1135001675037114412)))) (node (node (node (node (lf 1204357) (lf 927848738104918074) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 94566053494828) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241869909) (lf 666607514862911496) (lf 6241869909) (lf 6241869909)) (node (lf 3473689) (lf 1044925280483508260) (lf 3473689) (lf 3473689))) (node (node (lf 2885787659) (lf 6862963493724590800912) (lf 2885787659) (lf 2885787659)) (node (lf 1369155862660497424) (lf 9298239972726016966702) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16577798375) (lf 9003056017858387312648) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 1062947375842476080) (lf 3195205) (lf 3195205))) (node (node (lf 9731956873) (lf 1134992876326060056) (lf 9731956873) (lf 9731956873)) (node (lf 125357547602052) (lf 8043735292514105196622) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943791) (lf 9002893890470824935436) (lf 16040943791) (lf 16040943791)) (node (lf 3408249) (lf 945864779573641286) (lf 3408249) (lf 3408249))) (node (node (lf 14698111115) (lf 7600833263271384809500) (lf 14698111115) (lf 14698111115)) (node (lf 16107815056) (lf 945846088077295652) (lf 16107815056) (lf 16107815056)) (node (lf 8389615675) (lf 7748542319452104507412) (lf 8389615675) (lf 8389615675)) (lf 774704902311346204))) (node (node (node (lf 2483101701) (lf 138546787188803) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 7822347323339725979692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 942181) (lf 8560027915313891016712) (lf 942181) (lf 942181)) (node (lf 3178789) (lf 882796792604295206) (lf 3178789) (lf 3178789))) (node (node (lf 1140957195) (lf 783705508053106704) (lf 1140957195) (lf 1140957195)) (node (lf 169332575600660) (lf 113257751363638) (lf 169332575600660) (lf 169332575600660)) (node (lf 13282196226605860044872) (lf 6272631652368769122316) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391821) (lf 115454895603760) (lf 3391821) (lf 3391821))) (node (node (lf 14161436819) (lf 954858784151683096) (lf 14161436819) (lf 14161436819)) (node (lf 1035945575395639430) (lf 1080981566367072342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990771) (lf 9003074034455920082956) (lf 1990771) (lf 1990771)) (node (lf 3383707) (lf 1062964968028864594) (lf 3383707) (lf 3383707))) (node (node (lf 270359) (lf 85766739247132) (lf 270359) (lf 270359)) (node (lf 8929206034056095482002) (lf 115455096930352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227619436) (lf 7453232293481722200100) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1080953531236483100))) (node (node (node (lf 13221666949) (lf 1135026965952036954) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 1135001672419835948) (lf 11611234469) (lf 11611234469)) (node (lf 1925283) (lf 909801896485978120) (lf 1925283) (lf 1925283)) (node (lf 3440941) (lf 882798990016774186) (lf 3440941) (lf 3440941))) (node (node (lf 702640716170477700) (lf 9297996761853464100880) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16845856923) (lf 1080966172667084858) (lf 16845856923) (lf 16845856923)) (node (lf 16846250187) (lf 747674510131773452) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 8560181060790966075442) (lf 3359063) (lf 3359063))) (node (node (lf 116558232961156) (lf 1080966172666970136) (lf 116558232961156) (lf 116558232961156)) (node (lf 981897982089117834) (lf 1044909887320743944) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121131123) (lf 9002758786880050085908) (lf 8121131123) (lf 8121131123)) (lf 89619861930000)) (node (node (lf 303139) (lf 981870486714122268) (lf 303139) (lf 303139)) (node (lf 117112149942421) (lf 1044943972181205062) (lf 117112149942421) (lf 117112149942421)) (node (lf 115457138689183988937637950) (lf 891802890870849572) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 954857684640038947))) (node (node (node (lf 13356032135) (lf 79172890460176) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 954858784151896110) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443580645) (lf 8707745983091911983112) (lf 16443580645) (lf 16443580645)) (node (lf 3522869) (lf 9002893906963499352106) (lf 3522869) (lf 3522869))) (node (node (lf 11745222795) (lf 9298122862643030704144) (lf 11745222795) (lf 11745222795)) (node (lf 1597507) (lf 954876376337989704) (lf 1597507) (lf 1597507)) (node (lf 139104127590573) (lf 76971988353036) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342691) (lf 909834883042984004) (lf 3342691) (lf 3342691))) (node (node (lf 1261025489527668744) (lf 1080980466318344216) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1695823) (lf 81370236190740) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 7305712375291212873748) (lf 8121147447) (lf 8121147447)) (lf 107213926793240)) (node (node (lf 10847144912192639614982) (lf 9298239962830412316700) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804116164759) (lf 1099005860212703327) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 7748515306650433257508) (lf 3326211) (lf 3326211)) (lf 878304193596047406)))) (node (node (node (node (lf 1204359) (lf 1080971125435793466) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622626) (lf 7896044227642150830124) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241869853) (lf 7453151213295266594824) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 9003056033251550101540) (lf 3375389) (lf 3375389))) (node (node (lf 5033385995) (lf 7895981161854204739600) (lf 5033385995) (lf 5033385995)) (node (lf 7717969971) (lf 981886979388424246) (lf 7717969971) (lf 7717969971)) (node (lf 16577781959) (lf 6272559594774731063308) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 945863679390810160) (lf 3162439) (lf 3162439))) (node (node (lf 1812111379) (lf 94562832187416) (lf 1812111379) (lf 1812111379)) (node (lf 47834058006599) (lf 9298140911126400680014) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974385) (lf 9002902897670079692812) (lf 1974385) (lf 1974385)) (node (lf 3506553) (lf 9003056051943247773766) (lf 3506553) (lf 3506553))) (node (node (lf 51129237020685) (lf 8855211860285916020764) (lf 51129237020685) (lf 51129237020685)) (node (lf 102157552558725185994768402) (lf 1098968476817285156) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599027) (lf 9002920916466635718676) (lf 16980599027) (lf 16980599027)) (lf 837755296490479644))) (node (node (node (lf 4630618117) (lf 1080977173353726030) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 927836089292013612) (lf 26941055131685) (lf 26941055131685)) (node (lf 106994141370981130044981282) (lf 7453232278088559411208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 8560181054193896308774) (lf 3309861) (lf 3309861))) (node (node (lf 24740957921293) (lf 954842291477331984) (lf 24740957921293) (lf 24740957921293)) (node (lf 11437512784544503480342) (lf 1135023662652096566) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 131957033582820) (lf 7305649320498383061004) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440975) (lf 129749620588592) (lf 3440975) (lf 3440975))) (node (node (lf 1946329107) (lf 1135002771930857496) (lf 1946329107) (lf 1946329107)) (node (lf 57729259986953) (lf 1135026961187274842) (lf 57729259986953) (lf 57729259986953)) (node (lf 7718199347) (lf 7305649324896429572116) (lf 7718199347) (lf 7718199347)) (node (lf 3506559) (lf 1062977062656868444) (lf 3506559) (lf 3506559))) (node (node (lf 221199) (lf 1080949679992520732) (lf 221199) (lf 221199)) (node (lf 51132995624981) (lf 134148203995184) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025498824900700) (lf 765702099828031524) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 783720896249823267))) (node (node (node (lf 2617319431) (lf 1135039060579942512) (lf 2617319431) (lf 2617319431)) (node (lf 15906218155) (lf 954858784151748654) (lf 15906218155) (lf 15906218155)) (node (lf 1876069) (lf 1098953083654111240) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 1062942977795948586) (lf 3440943) (lf 3440943))) (node (node (lf 774704907479523460) (lf 981863889644355600) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1532061) (lf 927843785873408058) (lf 1532061) (lf 1532061)) (node (lf 1941613) (lf 765688905688498188) (lf 1941613) (lf 1941613)) (node (lf 3539287) (lf 9002920932959310135346) (lf 3539287) (lf 3539287))) (node (node (lf 3691192343) (lf 116553870278680) (lf 3691192343) (lf 3691192343)) (node (lf 6241738821) (lf 738667311078342668) (lf 6241738821) (lf 6241738821)) (node (lf 8389566565) (lf 8707628896098669903892) (lf 8389566565) (lf 8389566565)) (lf 954870333050617872)) (node (node (lf 1368227) (lf 8855364982673246896156) (lf 1368227) (lf 1368227)) (node (lf 134704470204565) (lf 111057050501194) (lf 134704470204565) (lf 134704470204565)) (node (lf 16779231470) (lf 1044925280483147812) (lf 16779231470) (lf 16779231470)) (lf 981891932693938220))) (node (node (node (lf 13745036271621) (lf 702640710331105296) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218677297294) (lf 1135002771931070510) (lf 96218677297294) (lf 96218677297294)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933)) (node (lf 3473719) (lf 8560199070791429079082) (lf 3473719) (lf 3473719))) (node (node (lf 13892968591) (lf 1134986279257047056) (lf 13892968591) (lf 13892968591)) (node (lf 680003) (lf 1080980466318344264) (lf 680003) (lf 680003)) (node (lf 1135039063399415980) (lf 7231925394598193938444) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3342697) (lf 945863680062013508) (lf 3342697) (lf 3342697))) (node (node (lf 3959660571) (lf 117655797940248) (lf 3959660571) (lf 3959660571)) (node (lf 12322920488879339913230) (lf 909808494965243924) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 135805928259798) (lf 9002812830075578630164) (lf 135805928259798) (lf 135805928259798)) (lf 4832124952)) (node (node (lf 1368229) (lf 783720897994670124) (lf 1368229) (lf 1368229)) (node (lf 1794139) (lf 6272523563778688778248) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 9002893903664964468772) (lf 3293449) (lf 3293449)) (lf 981891932828155950)))) (node (node (node (node (lf 1335435) (lf 113262784528456) (lf 1335435) (lf 1335435)) (node (lf 96218878664843) (lf 9297996777246626889772) (lf 96218878664843) (lf 96218878664843)) (node (lf 68725718556701) (lf 9002677715489687502856) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490077) (lf 91265639514150) (lf 3490077) (lf 3490077))) (node (node (lf 11476770955) (lf 9297933711458680799248) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376418857106) (lf 113254932742198) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1908841) (lf 7305577262904345001996) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 1098986069003108400) (lf 3293511) (lf 3293511))) (node (node (lf 10134659219) (lf 981879282806915096) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821735768226848834) (lf 963886876543598676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13577380161132323242088) (lf 9002920912068589207564) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375485) (lf 9002956974950468698186) (lf 3375485) (lf 3375485))) (node (node (lf 10478164980977407000588) (lf 6862972507520915324956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 133605361361107) (lf 1044926379995160614) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315739) (lf 1044916484390486036) (lf 16846315739) (lf 16846315739)) (lf 89620667236380))) (node (node (node (lf 9463472261) (lf 981901280086278228) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 9298113870836938735660) (lf 59926403964965) (lf 59926403964965)) (node (lf 1876163) (lf 7305676339897124077576) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 945847187387596838) (lf 3227943) (lf 3227943))) (node (node (lf 3020136461) (lf 79172890705936) (lf 3020136461) (lf 3020136461)) (node (lf 11585104751532957909034) (lf 119854821228598) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315742763) (lf 8560027917512914272268) (lf 7315742763) (lf 7315742763)) (node (lf 3162451) (lf 1099008059235991600) (lf 3162451) (lf 3162451))) (node (node (lf 5704458261) (lf 117653515976728) (lf 5704458261) (lf 5704458261)) (node (lf 1663051) (lf 738665112055087112) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 8560027921910960783380) (lf 16443662515) (lf 16443662515)) (lf 774698303698001936)) (node (node (lf 86441664369572614215221262) (lf 7600896313666168111132) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 64327672045637) (lf 909834883244310596) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105000128748) (lf 7453250307880231714852) (lf 139105000128748) (lf 139105000128748)) (lf 107213926875180))) (node (node (node (lf 9597689991) (lf 783705503086870544) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 1135002771930923054) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047258149) (lf 8560090965708674318344) (lf 7047258149) (lf 7047258149)) (node (lf 3211569) (lf 801734198334734378) (lf 3211569) (lf 3211569))) (node (node (lf 5301739535) (lf 7822347307946563190800) (lf 5301739535) (lf 5301739535)) (node (lf 16980074653) (lf 8855401027962940342330) (lf 16980074653) (lf 16980074653)) (node (lf 8389500973) (lf 8560054939110678544396) (lf 8389500973) (lf 8389500973)) (node (lf 3178845) (lf 1062947375842820146) (lf 3178845) (lf 3178845))) (node (node (lf 14429642887) (lf 8053653528) (lf 14429642887) (lf 14429642887)) (node (lf 6241738765) (lf 891789698409218060) (lf 6241738765) (lf 6241738765)) (node (lf 1135041812513980628) (lf 891794094777827348) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 89619862323216)) (node (node (lf 10773348923200854310916) (lf 954848890963263516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12618104422856248672278) (lf 115455097012306) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 7305712384087305895972) (lf 3162371) (lf 3162371)) (lf 1080971124496269356))) (node (node (node (lf 9740205143286557491204) (lf 7822122127965194256400) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071952929991475342) (lf 8855392014166615818286) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15369543845) (lf 9002920909869565952008) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 1044928579018391594) (lf 3391803) (lf 3391803))) (node (node (lf 26939175854089) (lf 837755296490422296) (lf 26939175854089) (lf 26939175854089)) (node (lf 1728707) (lf 117655797940296) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 8560090967907697573900) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 1062957271447470148) (lf 3408241) (lf 3408241))) (node (node (lf 85232590957988797898440714) (lf 1135026961187029016) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16040714439) (lf 1062930883168428052) (lf 16040714439) (lf 16040714439)) (node (lf 1693423836756623476) (lf 882786896999645204) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 116561319460888)) (node (node (lf 1908903) (lf 783720901215895596) (lf 1908903) (lf 1908903)) (node (lf 120410684874907) (lf 7305541231908302716936) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375377) (lf 9002902910864219226148) (lf 3375377) (lf 3375377)) (lf 107214866432054))))))
set_option maxRecDepth 524288 in
private def p34425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17f2363c6e30d8d1c0e38287028d731c1435c46598e0a1962328c7050ca119ae389866a8da31c4c36846a38e261a8a385c7230e411b6639186d88d971c8c36546af8e461aba33fc7230cfd19a639186688dd31cbc37445ef8e5e17ba367c72f0d9d1ace39786b28cfb1cbc33e46718e5e19c20bfc70b02fd1b8638586e08d571c2c35546618e16198232fc71d0cbd18b638d862c8bbf1c6c2ef46bf8e361afa2e7c7350b9d1cb639c85ce8ddf1cc42e746ed8e6e173a375c7330b9d1ba639685ce886f1bac21b46e78dd210da316c6e7086d18ae37784368c531bb421b41bf8c5606fa313c629037d188e31681be8c2b189c0df45ef8c4606fa0bfc61502fd00262f780088bdb17b400445e98bd200222f3c5e70011178e2f180088bbf177c00442bd85d20af2160c2e905810b0e17482c287bf109c1ef43e1884e0f821b9c42906e50dde214837687370bdc1cd431385f20c4a188c2f906213d0617c8f40a00b07648024fcf88e23f3a7f4c1d51fd13f0e17e8fc29f8b0bf47e24fbb85fa3eea7cec0651f393ed61748fb49f7f0bf47df4fad85e63eb2187c2f9061d409e0258f629ed311c47b4464388fe190a7bac04f1ee908ae0ec822a845f0764117422d83b208b2186c2f906190c2e17c830a86ab0bf41aa434f85fa0d3a1a6c2fd06993d5e0ed8f5683eb075c0fa423183b208c214cc1db05310a760ed829c875f0bfc1d7432f85f60cba14dc1db05350a7e0ed829e84670764119433185f60cc2196c2fb06590ca617d832886570bec195435185fa0d421a9c2fd06a50eb617f83ac9e930bf47a44ffd83b23ff27d8c1db1f6140960258f6e87af013c1eb460d8e261832811c50d04f5189631281bea04300ec184501f888a158280ec6790dab1b9436a46758e2619d280dc067038d3906286852c9a933524720431388ee0c4a80cc4e309d2115280bc18f02a538b607980ef004d0c2617883089a93405c6a483c51c59405e1de83b91a8d40560758f8ea02705dc0cd5011877a3bda77cc3c5077a3be2807c18f1bdf039c0e346218d16188269dcd3b1bde34d41db8df086230114188500d8a12141c22a47118e261c42805cda31e020eec79850098ba216fa720cd4f1c820eec71a50079d3e35ac1dd8eb2a00b0bf426984548c9b1a243265003893212542eb4d3ba00634ec1d98d3ca0070f041dd8e0a87570bfc1d550018dea17de37185f69fff0bec248832c9ffb134c05582309ff717642a985b083cf075423e81e69fe7023c25f80c11fe634727fcc2791fef144428784549a3b074c047821a9a0f341c68e8d0906b2349a68ecd071a3a0d5c6864ff5867211741844d1d86ba341e68e8d1906c6341a7f9c6450bf53fc602681489fdf0d7c1ad8efe9fdb075412d8fe88d271b8c3494feb88fa15827f4c04903cd3f9e1ea814d05ca158a7f2c4750b7a15827f1cc8119160ee46354fe186c60d946034fdf9fbe0f0c1db8c849fbf32041de8c8a9fbb10ec21e85a89fb7050c0cd4fd98a020bb414280dd04d53f5e2ed858d09b210542d985231fab1c8439186fe9fa7140426d85229fa319143174fcf88e611b46fa4fcd813208627e5cfcb08d211947834fcb9bea11846fb42b585d60ad27e4c5f50d1d3f1e17d806901ee0cc27e2c0a1069d3f0e0c38183069d3f0627d80270302071a329c72f0ca51866391861881af16642cb845481a7034c00680d69f7f02841a84fbd899e0d441a6801f0b3e11527ddc0a106a53ee62cf839f08113ede23684c709e93ed62ca817d058116962d28fb38a0e175a187c04f061d3ec62a4812f05393ebe07581129f5b122c02e83249f57077c7d4c07d1f4f18c42fac71d0be93e962ce85d69f471b3c39786089f4317843464f9f846e077a7cec43f08720cb27cdc2cb038d3e667b286f88df71c2c37d4f9782b215b40b68f958b063e4e30886e50e2d3e461ea814c9f1f143413e4f8d85d6055c2b782b70b063e2e338872f0e19054e2cd8408829b054c007814c9f133e241228243180d3e265fa824718613e1e04f80cc9f070bf47c14f859eee05227c1c4d301560d427bbc121023e071a31dcf770c753e0628983869eff01b40134f4b83b63d2a7bec4fb038d190e239847d1e0917c62f886429ef7190434fc6e30d3d1a9e2e785250e5a1cbc37e46978e361a9a2f0c5e10d2d3de634b8f778e361bc2358c7050d610f5e17c83d68c8b1c6c32246a98d321aa2733c35d1d311b1625f84bd1ccd17ae2f586c48de7121419145e58bca1bca34cc5e50d313dd617c83d306193dce17c847f061d18f638e863c9ee311cc23f84791e050f5e23d83d69edf0be4238830e87af0f5c1884f6d8c7a1c743234f6b8bba15fa7b4c3d31ecf0be41884f658e3618ea7b1c2f9061d192638586489ec307540f34f5f890e12b2301c7050c053d7606381aa89f705740af802689ef13ec21d84f6874303b407480270742102420384cf06a13d6e0c384089eb319f4397871e9eaf048c14e4f55810a021c0134569843e09ea2b1c569087a158a7a9cce119ae092472b4ce1848a090c11b8ce09ea332c46ec82411b6d3d3e70c8ddb048e330a7a6c249048a33d27a5c1230a7e0a727a4c183030e0d4a0efc1cf03bd3d1e0eb844503e93d160338f4380d6071a7a0c04b06253cfe79f8f41005600bc6494f419e7e302c01a8bf29e7f00b4019803917e9) (ReplayFast.packedGroup 6 0x17bc07f81668c972b840c5829882172a6c325810aa17311d42b050b784ae13da855c38f20b3144c85c503584ae437276fc07902d92b867d890db0535192e16b85ab09b23b7c81a841b082a0b8427b90ab017633cc0d481a71ad2192c56e83f315c22b444a8815900f2073482c464b8b5613dc7fa90c3216e2a2c52e864b2179430e2b18ab51d7e0a541538e8f1bb20a6c21e8feca16f0fcc1c785ed01ee027c861800f01a142ae50e8a3d07e6290c515892302b201e40e6816d0c1219c485b8a0ea1071344118503589b216ac1708fb589ee3ada76fc4d90b560a1c76f841b082a0b8427b8a1d219a28f4523864b141e248c1f98295215628ac28980f700f209f40fe8c609dbf0a1c2ed82e1143a43342c785b3141e1c7c14a90ee82172a6c16b8ae90b1e3b7c20d8b2505c20fcc5259083165e2c244c080bb02b201e40e6816d0c12183c33e8603021604141408a8d0a2640d276fc5ab05c213dc52584df1d6e2ba42d582e109ee292c26f8ac1052a163c1408a8d1302055c87885b30b6a170c2ac82b5164a19cc33f8edf1f6a192c59a50f18e3e43be33e82bf041a43762f6838e953716ac86e8a9b110e136421090ef119a0b5406984f7113a02fc69350ef884213642ed858f02ee16cc38f867d05820a5445f50eb827207240cd4a9ba1ba16ac54d82d501a613dc87582871332136405c84211a4d43b62c685b2a1d743ac4cc84d9017633ca875c4d9017233ca54dd0dd153610844e3890d1372106c0e68157052a277c1f989e713a615c403c82b521d305b4873c6110cf12a6e2ed8a9b138e24344dc84d90b1e07340ab85b30e4a18340b6807913a52a6e2ed81cb09b202e48228951153604e40ab9047a08e0682872c139052a438e2c7817705824386851819aa1bf0a8c62b50dd8b5623cc4f680b90842437457482d501a613dc52584df1a4d437621080b9039605dc2c7819d0c2e19f416082951581436e2a38408a1b3010404450d79f56022286ac181028a06aa869c2951f69434614a82c0a197056c86550cf82460a62866c285050e27fa865c42705d215c414a82b5219319ec39650c781be037453d50c5875e0f62861c1c702c200540f8905aa157248c5218a2b146e07340ac807901be42aa841c981165e2c2458c81cd02b201e418b80df02da182435986cf21060dda860c1f104f942fe716827ca17b0a5474750bb85fe0bf420350b981ee09f2850c20f1fb2428416150b7852a42d62b882b4a1670224858c017029142be2ac81431b4542b68148198a15705b4855902a8d6f418435b50ab8c261af2854d05702cd429e2c7858d15cd4296395819ca147187c34250a18cfe1952822c1770b1e41140ce509f82de415c082509d82ce426e81481a0a133183430a509780ae121c7cf4ff3808e0332325c29b053204ac7dc421d843a17b607b8ff282e717b43254137826e05ca84ac0ab045d424e022830ca12310ec2258564a11f010c846c4791ec1422e26c87089f83031c7e0508980e205b2843c1810306009a842c15702d9420e2e583e08c4f180c31350818db21ad283fc6fd0a45042682b8108a0fb158c2a5507b99de339c1ab8ceaa0f30d6c74e50778ae6175a83ac34120e714141ba45438a86175a838c50504d541be0268f60a0db1794318506b80ca0222834d06906ca0d7c74a50699d320d6c754470981ba1404384506784b2034a832c1770b1e0b0a831c4c90459418636883e0a0b34164085505f80f2042281ac0d9036e40d2829c0b720a54176025830ca0b709dc13e850f046141660b690578c1a180282ac6390d29414e14380dd041e041c7ec86530bfd0fee2ca834107f54146072837682e705cc0cd504f89d61152826c0c9018a009a825c047019d41267d882d2a07313642ed842102f216341a085b320720fea823c61b0c1a05a2312c6190c4941162d9872b8c421caa821c1dd041a098a820c477061540fe30c81a0a07b061c205503b89360cba81cc6a50e513fd62c7871b0a02083c37e86530cfa3fd413550378322169c20550358586083413d503381d609ea818c0eb204540be0bb819ca05b166c205502b89fe0c5c1bb50298c32182a7fac1b70585181e30381089fe7144c13d4fef88e20c2a7e9c6030c391a462f586909f9b3f542d94fbd8e161bba7d9c00f07553eae02f8061038d3e7e2f686288e13041c29186078c0e1c2239cc0df02111cde1dc8d5c8e6b302c1de8c328e6703bc13b47318a1a09e2397c67d05811c8e0978549053d0e8607383a08e4300bc7d5471d84823fca38dc5db1fa51c4e1b08fee8e0b00c47fa46f38b323eca372c4c11f991b8e17986f28db70bf47de468b88be3e7a135c2ed04d5085e0e982168437074c10d421983a608621a4c2f506910c7e179831e864b0bcc19242b785d60ada0f7c1d103dd07b60e881ec84db0bb413642b385d60aca158c2eb05610afe17482be842b074c10a439985ee0e62190c2f306410c8e1798322864f0bcc193439585ee0e521cec2f707390e5e17b839687f710941fd437588520dd2311c68b0c451a1e34586868cf71a2c33d466f8d1619ba309c68b0c25181e3458606837f1b940df46cd8dca1b3230fc6e50c3d1aee37286ba8d4b1b9436d46058dca1812344c6e50d491846372861080131a2400446658d12199231cc6890c7117e634485f88bdb1b8c2f645fd8dc6)) (q (ReplayFast.packedGroup 6 0x17f6025804500a2013c014800f001a115c21e847b08ee11c40028c9f077a030464887351fa23022060c00d001e00a464f80c1077a0edc69440c1801a003c0148c9f076e0ef4709800d001e00a464f80c10bf935561508ee68bfb0ef41db8f3a818300340078029193e0ef46aa84570492077c31786370bc217dc2fe83bd076e10ec8e0835106de476c8e4813f028601ec00180c0a39304048df8ea6a3830d847924d55887a470264fc43d08ae35548e7843d0876115c64f91d9239247746a18d9704920d440ef836f0c5e17848ed83791b19477621d845723ba0ed469e51dda3ba0ed46c851df830e10328eec3510492077c31785e106de476c1da83791b0d47266d48d411b2a47241a8862f06de17848ed83791b1547661b08da9076a36828e4d1d923870a8c6ba4c9f99560ed465240058876115c21c8029001e003400582f7238647248e780051952324c65581cf0a62477431785e10d7e477c65084bd0c5a121464f832f07b60e541fc8ca4a3bf0d4c1a883f706de0e548ed83db065e327a8eec43d08ae0a8c0ef8c9b047e471c64b4005887a00146d48d4105460a746ba51d983be08f46ab91c7858a0a7a002c43b08ae10e400291c6a3ab0d8469c51c786d234f2002c24903be18bc2f0800506c2365c1a8837906de476c6c64005800a0d841b48d90800b14c412481df0c5e1afc2f0835306a20fdc1b7839b072a00141ed832f238e0da46c351cf9816307c21e82a3053a30428e4c43d0876003c006811b239214c48e782a718622fd48ea86c90c9a0a94612829f05720b148e98c20a3ab0e6c1fb835306c230aa8e7c43d239e475415385310236475c152843b23b21b0434c83611bc20d441bc836f1bbe476e242833700b20c8a8ecc39b07ee0d4c1b08de0a3af0a946f351d5887a0a728e9c4bf048234728e7c29d239d47462f8862aa39f0a941538cb2a39310f400791c919860a741508d02a39b121419b84aca39310f400791c91c320a8414e8ee6a39718f42f151c9887a115c014800f239230cc7e8c2490542318c14f82b9058a3f4462351c9887a10ec22b843923920da470951c9823600a4007800d0016073c12481df0c5e1afc15091c900b2473419783db072e0fdc1a983612395473614e8ed2a3970a7476b51c98d7e1784014800f05ee177c048829d001a002c76b835306a20fdc1b7839707b60cbc76991c7866e1b8a8e2c4d915ed470e21e84570052003c6aa91c32383385c00791c0a387003c21e82a7054a0a746f24d559b4a369c69f8ca704920a8c6b9829f05720b146aa8fd1897e077c7e88d1ca3830a8414e8ee4a37f10ec21c8379065a46f600a8350a37700d40178bfca37307b414691b78cc218fa8dac01d01a946ce3868582a363007406851af88de46b629e8564a35316f413091a8a357047429b839aa35311d426384f8a34f0a140f651a59eca07b28d1c01501a1456e01f915aa343003c00e80cea31b11b48c6519f803a0a628cec267051545fe032917ea337112c14d51998492077a8cbc33722ed465603e90010955188e31186d707bd464e24284aaa323018c86c518f8a7a0eaa7e4c03106123f2403e518d8a5612da8c5c3cb075518a634f8628a313110c27c515f845a457c11551878cea18528c2c44309e1460e35c86d2a30311d42af844b09e145fe08890d8a2fb056487e917b9f2605a28bcc4c71f7d45de02c807ea2eb112c2b045fb8bf603028b9c29b0532111400b81f4a2e3134c0558232a2df146c25546ed8daa1bb28b6c4bf0c5945ae2218350a2d3046c2988398a2cf0e648b2c5eb0d39458e7d381de8d8f1b1c31b5161893601bc0fa515f888600540fa515d898e3eea8adc08922b30054067515786f23e0a18fc485063d45561f1915380ca0cba8a8c47b0615453e33c914d8c2205a28a5c4c709e14526238912e9ed3013c7b446fb8df613828a3c05108fe3d9a8a2c53f0535450e23c825f1fd145062378564a27f027c115513d866e121489dc05906490c4623d8310a2730f8c89bc491065d44d629b811d073144ce092814ea26311ec1e88310a25f01147b1512d85d2163c3745055a0aa077a895cdbb066636f21d3c445065a0e9a894c1d903ae09e21d3c3a707e1150e2a38542a24f15bc14a82b2a24b163c2d94569804e38b42b451238172072c0ce512188f6409a88fc55b0aba3fda88ec27b04fa08840f98454a23715b42bd5119899213c2839c0e520e5445e2ea852c9eff071c0948f7ea22b06442d3840882eb039c0748026816302c40ba819ca22705dc2c782c0a22315c40ad82b6a21f0b5c82d43df82b215b41ef510d8cea1a02822c4212089442e87780d4a21319fc3774ea39d460cd474d510788d60c22882c1570ade0ada881d1030492091c6eb510399e2091465f51019c2a3aec1218d2aa1ff136c2db50fd8ada15fa87dc15702b2282287ccd070e263bbc1b38f22825304b409481c6a1ef137426c8a4ea1eb091c70850f393da02fc5254ae58b1e163457250f18016005406a50ef830a071a842c079210942d60ad90b4a1b7027c866c4c9045d430e29f8564882705e42098fdaa1431654850508b8396176c05c908aa0ff1ba483f50bd82b615c40df86790569189e3138106953700fc0664109839604e403c810902dd03f60bb82e903962a6c0cc80fd02022b8630a860d02cd2a6e30d86170c1a) (q (ReplayFast.packedGroup 6 0x11f479e843d0ba649ec6958101113a154c2df889ea4f73cf494f8da5253a0a947714715a4f61c5294ec29b053a0b5c94e52b1a56a144c958528fa51e4a6e0e28112a5274a6c94952b9866e0ce47755001a00201f2949ca4b257611f410181f708fe174c94992bd25714a4e23e847f087610e42e9851504ca4a4c95ec5530b7e293295dca4b08fa489494c92ad8aa6293294dc43b0872080c94d92ad1f5e044c1c18514a5730dec93752b7850a27da95ac89d25670a144ff52b1913a248c5078a372556055c21482e505b2266494a8a1ca55b080c0fb847d08fe10ec21c922525564ab428a837b24de154c957ca01050a227a956c47d244a4aac23f843d0ba613f413285132526154c44f8a391422249421480df05d6055c0e692ad05ae266c09c81690c121acc2f7837502e205e419f840b14914ab6508829b143e0a5463081011a014aae527810b11394a6e94d81e503ee4a9e21d8439254e4aa61c58514a54f10ec952d27d2547489c04f82d701a94a8651f855314794a6e23e922525324a8494d889ea54311f491292992542293c2548a2ca543154c085529f8352052494ec01d01994a6e2a9889ca53311f423f843b1e0e3cec1ab92691e55411e0e49046a52f04a41d74f23882a0d047915295827203f2949cf071c9634bc648810124114a4609f8990a51f10ec21c9271022648b40758514a51b15bc2c1528ba51637c41ae8deca5170d641b18e02a2173ffc005806d22154a260328ffea50f0cd46fe52858bba4a0e2b792818a3e160c93fc7110e0149f60758276a4f71c0c28f5279813e034293bc015011149d63498704a4e715642aa8a4ea4e3070c089526f9e0e3cac1ad8d2e8e6710ec21c837b1ffa14543998350a41300c419c805723ee482403e526d822249ae01f80d0a4d30dec7df526780ca0cb2932c37f1f39498e386857ea34f015c34686950d1e3d942fc85e5234d498614284aaa4bf005411743a183860e82918c02f246115a68948568a23b3fdc88e50bd884e42f2860c0f321811c261428708a4bb132c1a9516f88b245ba880d103220143fe2ed90fea10b073484250af883e42ba921c48d2485466601a9198a4471174911507581ca41d21fdc17d07f51c6e141871aa4af090492b525b805e3f428ddc03d23751c1617887048dcb074c37250db84b2436a92cc0110026403292bc08f097e086292ac041029d494e246848f0bad49462b782b4a49f027c04d827aa49b17542e9854b2019492e223843f096d4926036832aa48f07040d543a7802e05741d3524589960d52921c4c308da1152920c493065948fe03481c6a47b03a40e3523b877e0f146cf5239890e07b291bd23705460a846c652379ade0a9c7695235a46a3b941538d72a46b0a8c1508da6a4673bb41518ec09c6f0ce419a8e36a463458c03d522f8a860a7a916c0ed038d48ae486813f13bd48a614a82ac9f4f00d408091991f4e01ea913c09f046148962e985bea4470ccc810522184b2034290fc1a9013e3fce12a8ff2a43b1c442bf521b8a7e0a7290cc53f0ac147c68f890fca42f0f7c87e92158d9e1c32909c47d0ac9484634f86369e8311ec7a0520f83523fca906c421166d482e23f9026a4133d942f95207808e06a40a45205889610f427c51d9813e4762901c09f045d48062fc86a0a2db074c22c916ca3ff0a7416951fd8aaa2c9a8fdc0570e4147e601a845f0486077a8fbc48700ae07b21c9c4c904610c761c9831d0bbd47d622e8339095945368a6866c8627013c18951f382460a7a8f8c7110dd547be02e848b064517a62f585e8a3db096c8f45189887246228f5c477204d3dce29f829e81c701447b940e181c2038c2ef51e988fa3fa28f3c04f07a6053a838c0e520e1079e02681e6a3c7165488490d2a3c3027c26484f705b208c28eec26703d9469e25591a700f946ae12e918b88f241ba83dc4c7069941a6032832aa07709840694f47a0d241ea615c06f20753036094918a8c9b0114028804f001e003432691ab181a302c14c8c2d072244541a9835f1855305e7a3829c981b19341538c0c982301740f64c0d8c9a0114028804f18160034027804523563034608864d08d214c42fe83b10052077c31786bf07360fdc1a98c1707f23062608c11b009e01148d5800d023a3044007839118320d7c60b8353222a0a7c2a1837b06a1303611a823d23b230328d5d1ab0c99474e33f82c0a357003c0278051008a46ac605d1d305460a9460551d398220a9c61251ab88960a72326c04500a200a4619864d1922092423291c1008a013c60f811b00a230cc2fe83b10c9a32448f38c7f001e003432286bf0542318c8d5835307ee0e6c29791e0a357112c269829f188e0ae48e9464d808a479c63f80511866013c60f811b0bfa0ec4007800d0722131c1a983f70c9a191435f839b235610d42978c6323ba478c6238d1d05720a7a326c5fd001a01148f38c7f098e0d4c1fb80511866013c60f811b076200a400783910c5e0a8463191e323ba077c623842d085e0e6c364864d1a3a0ae414c51e7808a0d7c64551e58a5613c4221918ca3c30a7c15c82c523c1478e11a8249047a324462384c923b147868e98c46a2cb45941ca51dd8992095c88a8230a3b30b1411845fd8bfa0c2a8e7c59b08094726264825709f1470631781de9fa3117c0ef4c9f898e0d4239ac4d306a5) (ReplayFast.packedGroup 6 0x242c4c190af12dd4b66335861a86634b6419853018cde1c62970c1431aed079630686750e2207927e3c58f21950cc628983311f8e005497041e5a4a205a4152857e81ff01dc0f281f7087610e4980928f071603fa980c283050e11cc23e847f25c62294457885f11421774254930102ae15bc2c188b10e1a0b6433888a326070a54928530189b6154c69d8c911c96482478352d98a260fac920801501e64b6297fcd812476369a97ec13f0aaa369c28d8da8a5f704fc2aa82ae9a77136c2a98f3c80ef34ec03b807125f32484943ca0d1496055c27e927b02da05ac0e4813f132e28ec17282d7149a286c1f985d90b1e432c520527b8ade182430886710e2e0ad414a8a1b05b22934895c5d90aa615fa03bcd3b00ee10ec21c912b08de07fc4908a4b14524a1c44d807924f630ca895c20b1242292c50681e9220a19c438686730cd219e4308843d087610e4514908511360a44947865d021a4b4c0818643225614548b6c1f5001601ac97c512b88724b4c514856f0fba09c497d854d08f60aac2c08297094645b489552fb8ba6120402592cb05a649ec50d82951bd14be6965922ca5ef38546fe83331be94bd632f8646a5e71aec38b529f834e03326d9c047253d34ee6d982091a754b9e26c899a9a7736cc03b843b087207fc69d928f25e64a1e97392a89f9f3f3c9438c30a5cf4a3c23892e7087649a494552e79f9e30c419a92e71bf94bce21d843914564aa4237843b24fa489c16c8a2d0aa6136470c4d3b88e210ec21c92b125ca34ec971851506f64a2a978c285210a2442977c28500f22442976d12d0e194bae0e4813922f94b9e2898fff002a03cc970c06d25b3416c7cd82769a771774238849f087610e427e8fcf18620cd428f8dfd0e020dfc7ff83290e2214540058015002e03cc1f183f30b06443c0a48d3b0ade281a96bc00b259536ce03b843b08724b9c0fe926525b2146c6fd8db300ba122c97580fb022232fc96b826525c14bae03b92e703fa4b64932851b1bf636cc245805d087610e493b92e30a2a08bc1bd8dc51c0a099c3728f6d9eda07b2974c6410d3e3eb296cc07725ce49940fe843b087238546fe8db5090a4ba425492b125b24aa2974c05d087610e497280fb0716145413292d7a5ae07b2973c43b041607a4973851b25d24a3c9348e0506ba383a974c51b0a3a4ac41c7851325263e3495252e78872082c96981e9087a190c48b8a0314564414339866925ca4a3c08681031bce0a5450982d905ae28b44c6855302720aba972d1b925c7144c1c752e18a2a0dec1b08e04a5b74b6c70352df821a10ec21c83351bf60dfc96983290a2a49f41f58f9b244d4b7626c8a2ca5b70d7c70852d9a4ca37f40fe8db500ba03ec132923925af18fc96ac66105114b4e1bf806f06594b2e04e81a701a94b1e005830ca54f0fcc19446439c2a190c61852a590ba4a761428910a52727cc142888ca4ef003493b51b9a56e224231ec0591f9112ee31e84bb0dcd3dc616580a720b5392616582308c870cdc6fe4077a37201dc23e8473149607dc10181e50c86248423e927b251e11cc23e8c8f1c92043409f92bb1b4d190e44d864324f60382321c92111364a4c96540e19a5a040464740779ee246e4070807682070a7414d82c7024e071a070c20303ca07dc07040ffa54a1452070d2a7251d01de0f2820308e611f423f8077191e31b421e80e106ce3012070d29f253a306c1528c5e80ef4ac428e807710ba244c14280ff0ade2444289891908fa174c27e85830e2e1aec1ba80e10aa616fc49240e186b2190a03bd2b103ca1474239847d087a01dc96987170e1a1c3c30886710cd2038415785550aa64b1c08181c910e60b9444f52c782d205640ab8d7394120fcc50340e182c604e40708101111a21cc96a925081c304cc69692c70aa60a9414d925105b2284203bc473087a13f494f929d1ae6038421d92030a3a11cc23e92d30e2e1c34308867100ee0a1444681571f1a49440b48267054a3a1203bc077111503862398d7309fa099428980e09ae7040c0b281c9111a35cc43992d5852a0b5c44740e18a3a4b4c38b86110d7601dc3a1873f111a0a2444981571f1a19740b480571eca00b409a81ed01c2122c1bb4077a5a61c5c308870d00f201cc03b8a030ce211cc23e843b08ae0bac2b781571f1a05a492881d1027e04d415282950c862fbc17883090dd21a3425d86450bbe085c0458e85019a0b5c11852d38b0615bc446807914054b0604f82769c9303ec239847d0876115c21c86431c92043402b8fc9066a4b0478b52d1862e0f82967c2d9053d4b1e6968ca7054a33fa95ec169036a06628dccf710a3611f423f85d303ee080c0f28a4b258e03ec94791b9257a31c4966c363191546e628d82910cca1bdc2e992bd0a3610ec22b91b9067212ac1b184871c894b1e28d847d08fe4b1c965851b0ba64af4604836718e14b2e5068921087a49ec94f929d183e318c09c82952593265c16b8a1aa58f146c44d929312414b1617280d2a37338d424380572372099413392031cdd4a4e03c8a289ee34a4c7b852c38c8a1b9293dc5d325793dc62398203191a07940fb847d1e7a3dc493d928f01f6391c02b843b08ae10e408692bb1b4a0f147e483351e2a4b061bf832d0a2a0054036927d1f36416a95fc1a902994aee0d48f84a4f711cc1018c8d03ca)))) (q (q (ReplayFast.packedGroup 6 0xe0c1bd92b50bba147c3808711252615bc081857d05463b241ad8ed4987310ec21c851504ca0a240ff8331020231d46088c389c77301c686838f0a260dfc8dc83351a29334621d84571f4e49dc723851b19a246643178645071e144c1bd8361045e39dc92b826703fa38ea668c51b087a33441bd8d1b238211ec0228d2d0112005c14e82a319fd47061ac8d0a99a34994689843b08ae10e428a826503fa33440bf805d09163eac0f680891eca00a48e04e479f4e49dc21d845726ee34ac01a81df0c5e19147b292ab0a260dec1178f2726b63a0c02286e50112099c0318e46a557499478a843b0872145413281fd1822391a7d3c1dd0876115c21c820b03d24dec28e851b26d218bc31986450cc24aac972851503ea4a4c95a805506c2146c28e845706f63e347d38c7aa5cb0994138828924ae040462152ab83d23014972838f0a264aaa9bdc1dd041607a49bb8c8d1a56040442e888d113a4de62ee8f8ca6ef4b9497184a925694dd669782a3054e34047ab933ca6e70ce444851a5a34a18ba9b8c01701110c6e18d831903d94dbe932936aa6db3a0c73683331ce94dae6958d0d066634529b4c1df233200bc602506182b60c5c830534f9a56301c19b8d14a50701dc21d843924d64a0c9b48245046e4dac9718515240631141bf934ea6d74b8c9855369a5064d9e44d8a2912424a1e03c9286a5e331141388c38a5074a0c122851d0a36034c16b82e5034e43dc1c7851323724a4c2b78383038e160c0aa87170e1a184433892f124a20a5444753658f9228844488a03145a0bac9a8c56f02ae025a977c917220a280a955d2ef25264ad47c6885ca50710f421d9283046e034c16b81a9244e355c14d9350a50713f406982e5255617741c7851323724a4c2549282a6c7323478183351e294d868c98e748df71bec31952c3a58618ba608c48b18214d7e020935d854232a29adc35b1e0535166a293598546353a9abcd070e263c9c9aacef106c63c829a9c2a31a894c260959308a6a30a84730534f9cea0cdc19a8e8308e239b29a6cee30542369271cce331c7230e29a5ce75066e3a0a983c415260d38e619a8e38a69307746058c1f0542318a9a3d3110815426e84d816ea68b4cb40cfc19f035a0682996c5530bb6186c30f87110e523fec2db85c526594d0e39490eca68300e40ef533f8b0a1c5c308816f82de06bc0b5533d994e146c654533b848a3384121933b058a34bc1518d00a67710f421d824519c2090c1188d2f003a0a8c14f8d00a6730a5473053338e3e16ba8ecd333054e0a8474391d91dcd4cce6d48d570546489c1628d74a65b146c2be5319865a03cc13b531783123d5297dc4a91a754b6e546828111e546de43a813910bd3f3e70a8c31067237d207fd2fb263101de07f820901fe080c03b843b087207f499680fb010a4ccc8808fcf24ca043c98b805d25b646dc98dc265255132ce64982a5196546de91c91b7051d4b6e03b8fcf00ba4404243843b08720a0c98d851b2472190434f92db0a2a08bc1b7801d014e0c9c0e3933787b6058296dccc10a263e0c96d533592ea0c5c4b3533381fe04449965331854a34c2997cdff1a6e0a946ef532d81fe01dc9328203087649ac93b92e3045e4c6c98592f708f63d3c91293290aa64cae547828111e94ca608588f2a53f027494f532781420342992d2271f0f0b5c7c3526ba4ee49aa991c03f21ad060e0c1818d05cd4bde98b910106664bdc98fc24719694c5e65b82471bf93f3e6da82471959379e16b8a9a81ff10ec21c8fcf255203fc7e78de703fe49f4289847126273e0c9454de79f9e03fc03b820b087610e4989843904164b4c6f3851304e2190c578843b0ba64a3c7df928b263e11ec581922506822c2c26f8e069bcf082c21d84391bce4c4e28a916da2da4a3a6f3c43904164b4c21e843b0a2603ac138931326364c5c6e381d31f7e381c26080990206379c70a8dfd090a01641798457251611ec7ba8e19220614cc01681191f3d4c860c882d2a63f4a2c205804b25954c7626f8b0aa5174a2c7038df506ae384292fc04b01a93f3e07f8fcf00ed440e69f851b1a813f3e92f8471220610ec21c92e30a2a4c2c1bd837f25163f3a7cac56f1f2a421292fd1030872082c96992e3041610ec21c930b0c86497c0fa4643a626190c11d8dc5066e36f2881c287050610ec21c910325c61454452837f09ba3f3a881c283050e10ec21c820b25a64b8c28a88a503ea22bc1c186430016005403584a922064a7c0e3531ba202146c98ccdc70472330298bc51b0476371298ac6690ce54b0607792c08c77121c8fb863b09554c4e6188c218476308297dc247047632ba951cc0b186549be2a9926ea5334bec09f914ca3fb05640ab8ab89ee3154c87e4c778aa647f22f3c247195503fe07f8077087610e42f3838b251e1454024810d03ee4a8c13b45e788e611f423f85d3071e144c1bd837f26164c3c2f388f318ee16fc47a4c7788fa11fc26f8553253249ba2f3c28100f22a3408b8553244a2a3a0bfc1c31ee209da08bcc77191e0ccc638410b82162ce204bc5530bb2037c21481cd0afe1c5c38686110d7606fc89686e902d205b41ba8117012e163409c813d00e605fc2f353118322061c173530f90da0a04499530d80da0fac197530b91b20a04539466f8cde1cb2984c2c7053d4c1e18b8f10a60b) (ReplayFast.packedGroup 6 0x5ac0b685851df207244d9535d8c224d2e38b928ca5df0b9427b46498c924bbc97cd2b105060a1c97188aea5df192403b847908da082c0f492f925de0a0c14392e311494bbe27e88912372280c97787c5039a144c0ab86790c2205a49b2813905ca263297cc64900ee11e4236820b03d211dc23a843d187212a497c8283050e4b8c45052f984164a4c446851304ea07c403c92410206045c61782a318bd31ee46d82871455192603b847908da082c0f4847708ea10f421c8c7b251e0994289827104ea07c405692d309ee040c64382e525f24d2c1f983d9072204a40b081c702e2192484c935d26be274a9aed10b0272276418b89e68c934a3c056864926be27349ae89aea6bf4a0495d815915454d761ef901d22094d2e947807709ee0b6417280ad08ee11e42368475269642649ad910b13a62aa498d8ad0a6b704e4915534ba51e01dc27b82d905ca02b423b847908da11d4324935b139604fc9a5535ba67604ec9a5c5551e4d4cee550931b1591192625492350c914be603b928f09ee0b641728c87015a03ec23b847908da11d422b82890cbe18c499792f907e60f640948161038e05c4965802903be19242548a0f25762662324c649251d4be697c9337947a3b444cc532f94062634509931b82ee4aea97ccc3913123b4450346b78d6e0dda884d109057d4bc60ac92c31f4605b2972c157062e15c41f086d30dae1ae4309902b036205b296fc303083a342296ac33f08154b0e0ac92368beb055c92845e38bea178a95dc15725014aae4eb831713c94a0609c8f92a46f0c5c2b683e09c8f08dc1218e46a4671c2c387516d82ae05a269fd2351a7d442e7938c0b066e0cd46c050ad8bb63f1a84cd237265d3e4e0e490ad02d13c9e6ac82371a853c2e2ee92809da30c0c20e813b1afd39de9198dea987312a49bc469f86720cdc6f54649985e4b7c6f946418272067a21bc553161501de03b8437048608dc1228c3901f610e4320864904ca144c147865d0cca3d9437b869f03fa499c73b8cd31822345273bc1fd010e03ac71cd2c1221e035234fc43d01d6040c0ee843b08ae10e47d7869f190e4764237820b04e24b4c9b08e828d3f077471c820b04e21a7a71cc265087211bc23881ff066238e46088f1905463b42646c0592002464a34fc439188a3a0c19b92d31ce9190621b828300ee090c11b8245187203ec21e8439191a192428980eb020639dc04281fd24ce05fc0e3811119a6340468a8c110c821a7c9ba82a108f632a49b78f77266e3eb273fcf7702c139de0ee8439041607a413892d325e23a0c7308e75005e0cdc02c807d0be6178489e82a307b60a847438d5707aa0fd2646c43b08de0824947810d23b2321e02392ba98f710ec21c851503fa45b2639c41b0b6d14ce84c8168886f10dc038853325f131b609581c698cb3e4c0b64533886e07f41048c3901f601dc21d845708720444932838b0a2a0994144865d0cbe3d9431881df007a00e401a85331eea4cf23e4c4d9148910de21b87c925f130de237847118e11f2621b8c3901f601dc22b802f03be18cc3308290886f30e421b8649887610e428a838b187110de0758437022514ce6658c111a0912b62458326886f12b421d8077187249a4086843703fe11c423781cf08ae0994289927d2582489c32487c9221630dc61a8c6718e2319417a84bd1822122c2f8862b0a660b1462c4c37807a077c3178f6518da30441ac8c3698db0d6463947c99872099407d807708ae00bc0ef92d50c65192621d843703fe49f4913820d2582144c132810d08e2115c32492f118de00f40ef862f1eca30448858c748c9310ec93e92272582144c1329269021a11c422b802f03be18bc7b2910b1c7219246088eea8c930cd478683571e2112b603b8c39086e07fc238843b08724aa421d9269187203ec03b845724fa489c25684d905b228b2256c4ad18fa31bc1ab8c88895b47ec7198e3d06ae390a21bc43b08724c6c0ee820b01f610ec21c92d324d210dc90189f71e4e146c2568c7b06ba321a256c457005e1f2221bc43b24d210e496981e908ae09c421b851b0c9200bc25687c983be18bc32287c91cee0d7473f47c98dca3c2c19a8ef108f63dd479482a71b2519266218c7b0dca191431781df007a00e46368f75183512b601781df0c5e18dc32285f700fa016473986e51e1510de21d9269039e115c96187c925564bc463a8c8d18fa130424286e50c8e191432485e50c5e10dc0ef803d18de11ec256854f19214b0e21d92691e4f115c7938c75191a0ccc637847b1eea32441538c1c9e4f00bc0ef862f0c8a3c9c372934a9e4f3c9c19b8f0ca55700bc0ef862f0c6e19142fb807d00b239d43728f0ca5074b0c0ef51c1805e496c19b80591f5143a60b68f930afd30e603b928308760e3c2898c39048a3384121822d045e0b5c162800d003a34040a4935c987330e49b34fa782ae43a276ad1bb1d8738ec0ef4e4797ee337419b8cde9c7718cc668c661051530e6668846f267630e2668cc39050e0a0c1218ce1048a10ec668851306fe08bc4529277269d33460ee843d087610e428a827104e6082c0bf81031f5634049af8088987330e4668847108de10f41c78e3b06c20dec1c1810306ce3bd41518ec29c770dec6834c3999a208246688471093e10f422b84fd2376077c31786331eca198471d8c390a26)) (q (ReplayFast.packedGroup 6 0x1da614089270ade02ec47d80d30ed21be449b4769924e10f421d84e905b208b4494829b052a340411d8cd88df317642a9842109be16dc358d21d0e49084603a828100ee0844286843d0d620b5c1728a5d14d22a4414d80bb052a137c53a852700f234049358c608d630734285850d01761ac403c90c713562974082813902ae42a2358c50d14e9084603a821100f2073414080770a16143423e82e5017618743078603020a037c53e84df26dd187603c81cd02de05b4842813f02b2162652c83f314ad11f603c81cd017604dc4d180df133a0db60829057210904de09b8139036e06ec7c9421180ea0a0403b850b0a1a13f410882d705ca02065368a7714a6298421484df0bb2154c040421180ea0a0406980bb00ee1434108807709d2143421d85d306330b641168ce101fe11f42df4211934204e453b81a18bb2154c0a0c4df0842067c39585b6826f073405b8139213d02c605c898c80eb01dc28584fd0c3a2464214807505ae0b9448a89251246244c2b785d90aa644b4931407580ee142c30e89190eda1da41b681a101ba0bb425a850d0a2e10f421d8457087213f447c81cb1226248c2b780d3017201d449284e905b208b448a829b02ee0a5485e8cd91a0233fc133821109c2332437c81fd25a617845fd913d19f101d62ec85530afe108405c81cb0852037417687170e1a187c30286bb0dd204dc058819f020a0ddc2c4858b028201d418c8f9e8c3b0db40d080790d62187416b82e5141e287452781570b1e0a5415f860921090afe33882be8c3b073406e8999141e04e40ab861d02cd1ac603c81cd01ba1ac416b82e50eee18243998671143e4c0c508477780f20734842816f02da04fc0ac8d728e67154c2ec860b0c1e18449b7870b0c061c5c082857f0b8a0da47fd46b185da01dc28584fd0d621e2c4c7878f1312055c2b79085012e18244cd867105b2494414a898a8d6301e40e680dd027205bc30ec60f0c0602e4082436d86da245a2c9c01d002e03e21b6c07706da28ac172850b09fa192215fc67d0562099c15f436d80ee142c27e8a210f8a263421481391406055c51580fd14260b649b241a180ee143448881a10a1614344fc87bb0f6e13f44f982eb02ae27fc2b79085012e1824500867105b20ad414a89f4834314344fb417f8a1610e429385291d060cdc19c8e751cda0ca419683f3258d05ae05f842109be068430b861d0d661ac41bb833506d902062b7930a80ef10ec21c85932552164c07d816b0102248403b847708f211b423a843d04ca144c075828f020619747b2895d09ee0b9416c8b2102fd17e616c84f68b2705ac040892125c64c3a040c16b00ee11dc23c846d08ea10f421d84390bf23c9c1c5851501d6040c27b82e505b202044af8943121a254405f829502fe49940888cff19ee0ccc67c417f8872082c94792d3190e020e19e9099066e442a040c5dd00ee3c9c21d84390716145407584f705b20b9421e81030bf20a1c0b5847708f211b423a84d70ba613f49bd856f250a3c2c4808955128e128421491e312b602040fe817f0e66102a040c7770ef215bc17580eb08ae10e427e820b251e07a413892d3190e449c84c910b0cea016404186eb0102153c2c9862d0be54dee49c84a91e160cf42b6814d07e624fa793c5f9050e01dc0b584d709fa21bc432928510c117e60b580771246245c26b84fd250a244a041cf270282050c04185f90d2a0c246fb82371cdd4b06960905a9f7b3ef42d75379827204fc4ee53759a86090c655529182724a42864c2950b1e17648649250a693163c896855326654c2e2c7912d26654a8e0808198a3c70bac8f15235a5b6292a69fcdc90472330a19ed2351a7e0cf470b528780b244f4900807ca2174d24951416b80ee05ac885928726ea4c2c96d84f705ca0b649b381c902724ddc33c861102de05a403c815711794dde9bb828114b64c0c5335377917a232c981c15726054dd688592e2a6df154c2ec860b0c221c2c38b93698b5e17142bf528794524a1c44d5367910a0a044d4510b82d601dc27b82e505b249ec8858aa713a24aae9af8acea21705ac03b847508da10ec21c838b0a2a03ac27b82e524f60b6407d8265051e19747b2843d020611dc23c8b2104164a3c13892d3190e42648858139027e4aac1f989dc964310f421d84390a2a03ac08182650ba6021404381fd24ce04440bf905b0e66071c7c2840b003a42640b08c1107e60f9c6a48b2113ba105c05f8ccea4f7292c506899702ae49ec97cc1c925f14d8611c8cb4a6bf02fc98d528589524a1297cc13902d10cf615282a71bc905ae0b5833d25f14ad695a86a385060a1c457433d82d60cf49718b048c931f149b2433d80ee135c324816b00e213f425485dd0a3e3c2c380856f0ada1834351871102de0cf42c283c51ae60a1c45c83f3116d4cee1f98a08a5274a4c8dcc283050e2282582d1b905060a1c452416b8c9201c403b847708f211b423a84d7087a10ec21c85d309fa021404381fd07161454933826501d649f40bf8103038e13dc7c1815505ca0b642058f85244e08c400e816107b60fcc1f3816b21324d6c0b786090cfa34fc99d8aa915a2434c582533ba66e0ccc69a8243193905ae0b584a926be42649748d49139602fc99d52e9a5d230429afc4a9131a288c20e8555201505ae2ee8f0b0a3e15bc380860d0e22) (q (ReplayFast.packedGroup 6 0x226a9b6c5d90aa215fa668c50d06362484286831b19a2292a9b4c2e524f53346289850d063628d406f826509fa28a4506856f02ae421430486710d660adc1bb8c1119a218fa9a5c01300420352974c33525d140a61cf8f5a98f7489488f83d105fa004c01080d526ad1f8e1d18f5a8fab0c0c7818efd06d20d746858fbf1de10c6e63d92650a1a143c288851300ea13f418d8a370fc61f84507892302ae1f5427a911f149e176c8148999266f0b5c1f98a1d1f8e290a814c1c9027205a481484212072066c52381711f711f5618d8923145601d451e830b0faa0b5c1728a1d149e43dc2c783c68fab248c0a69336863731ec932850d0a1e01d427e831b09ea1f543b78913122e4a1426c911f12491f5618d83b10bba144c27e87d505ae0b941f987c98f9228945018a2d1f8e284a88fd11f24491f5628680750a1e31ec18d84f524ca0ec42ee851309fa0fcc19d84a90f92489488f87cd23661f523e4c4a90bba1f242b691b31e16136451c47c99ae61f24942433b931a28940e4813922fa15342a9922514590c6e2ee850d0a2201d425b8513063624644898917123610a42b78555095215fc386870f269619a447c814d0286369c914856305b2245218dcc7b01f60994144865d1eca14342888075096e143c18d84f506160cec1728563267f4bf4344c0eb1eee06a492a8fae867717740a69291067612a41818d808677280c4c681570ade0724981431b8bba144c13284fd1446281c51784a918724a3418d92850e2e1a2435d833b06b20dca958c555252b050c05c8caaa51f056c96851b3a3664b0a63dc50d0a2201d463d84b70a26143c27e92b10952177494a8919251e2174489842901be15bc94686b70e2e1c34387891d0c3e1aec3348375067e4d2c1f9891b0aaa4cfa9a5c4fd05ae0b9448a912d12494cfe48d88f9029a072c0a184132452369c48f89150a7a4ce60c88406a52b4a541f993391126225c44692c3242a4a3299cd0fb00f207340b68f970c224d2c5045295a52a223444a815726154a5603c8f950b86281a63dc51309fa288463d88910852245c50181570c920b9416c898d252a284a999ca112072282a985c56f260604fc2aa81c90afe21cc38782d70cd248a44475303827e155433252d59fd2082a963c1db05fe152422a528f8ed61dbc22a47e18fc21f8c22a4dfb9bf60cd46f951b38ada1b3c8d945c3827e170a932c1d903ae49f22e1c555267d1616948891b028623e22c0c5850b8616023a2c7450e821152931c00b03e948760c383aca21303e40e342ab852a15bc15591090cce06d484051098556199c334867d0e1e0b042e0857c8cdf15bc33750c98bb229b45298a61085215bc84e50a9852a442284fc2451e0d42762c7912d09be4cca840c67124a1415e2aa92a09f7b028c11748c595562c1c46289d49e4f2c342aa8afa9c63439c15a4cf987f6420483a4077881a07041f8407580ee0e3403a4ce181ca1ade0ad86b699b316c4639c72b03352fee2a9855915012c862ac8da8918b05e4453c0bf25751f1652e8a81135629a40ab8177017e04ec7c943c788360c0c09f8559078e16d2366c41b060604fc2ac87bb078f0f1c36687288f77106c2ac85b68c8302fc32047b78aa64da235bc3170ae21ada3c7c67505691da611780a302251d0e71b8e308d974b4c933820a8c1f175496981f500d60fc2301c23718890c662ec855118e503fe67080fe852f1574912421180f2037c0e6813f0aaa0c0c0b786090c16183c35986cb0c0641cc1e3835f020907ae03c92f082ff083c14a8e6280eb07ac03b876900ea142c286843d087613f40bf88e1117e0a5c16b82e5045a233414d821111ed0a5e43788bf02ae03940698887017e04e446d816b11ee0b641168297119905ae05f81c9084205ac84e417f83d601dc3b480750a1a10f421d817f10c20c6416b82e5045a218c14d88710423083c14a84df04210c66430856f01a6216c05f86f910e20b641168863052f0a6c14b417f80ee01d40f58769096a142c286843d08760c6416b82e5045a0a6c293817f11c6233c460820f052a055c39f92510cf2397c35d835d20e505fe2858527087a0a6c286843b045a174c2ec855309be05fc2b7873f118a15fc38b86bb20e641d419f934711911cfe107933882ff149c45988b5041e05fc7438c4508f649949b6431980ee01d40f587690a16143421d85d301a61cfc27483188e7f1cfc47188891182072405f813902ae4aec0b4817102f2182447886b325aa41ca39fc5d90aa618ac2b7814110fa15fc38b86bb20e641d419f9347110519968bd857e8c5721dc0a0c0bf0272050214bc20f052a33620f5c0770ed201d428b82910cca227428588930e7e1d0c42e8457111a055c2b781eb0c121c3414b82e52256227a14bc85d25f221ca0f5c1570ce21acc882925120e607ac14b83430c551e2e2bf856f10c11de621481570ade43223b4c07500ee143428588a70852222c27e88a105d622bc2b7876905ae0b94451877911611da603b80750a1a222c42f8769115e22840ab887502720684458928105b205dc451476980ee1434450888b087a10ec1238239017e21d416b822d11460a6c14a82118a4e398203ac075050201dc2868211126a01d414080770a161434108892d085213f449382eb0ade1da416b82e5125224dc3bcc58f0bb2154c3b6c4df1f79) (ReplayFast.packedGroup 6 0xbfc17c83d88fcb15bc21491e28fc715bc7d447d18f9e0a5443c47cf8392055c2b78139260605a44638609052a42023e0c55302811ef696a8fae8eef091411b8d5683cb055c2b781e48edf14fc2b38455004a4b3a3b5cfa3251d1cce3e587c708a91b6614a89148d4b124c969433b9f164a3218dc5d30a4e16fa0a9c1530d4a0cec490850b12320c6c27e891707e6247448880e50d6e244a352c15312360cec490850b123201d43b7876b201a248c2e986d905ca0b5c4929057122a106c2ec858f0b621c9439487110d4a43f41fd891d0fc6247a36cc1530db20cec1c689208db3054c03a885d11f2246c48b830b01a6192605c92de82a7054c324831b13fe0cec525850b146e039427e8a2b07e6290c35b8a0e8c93054c51e831b13fe192417282d7149e28742ac858f027e283c0ab9229052a0afc333464982a6266419d8a4b0a1628dc214838d147a04ec44e8a0f02ae03f450e82d9149e107c50781570172411a0a9c1530c921b62376d2c30ada163c376464987e60cec27e82e505ae1ef4285838d0c9228e444f8a4503d628b2324c4fd06760b9416b87bd0a160c6c32487331116224c44b8ce111191cce0e680790eee1ccc06f80dd13f11ef65208a4d1436109c2b685d90aa6453236cc1530db20e340a986d905ca142c18d84fd0f7a28043f28a39147e227c10893648f7b054c36c82e520ae142c18d84fd0bb21ef43e081af039a4c2c44647c18f7a176409f87c1254a22323e0c13f254a28144f982110c911ef63e789fb145e1f4444a8a0705da4d4236cc33b0db11d162b2872b888a112c28a46d994760b9416b8a4d20ae286c2c7813f08363fec392866b24522832209c42907f6165436c4153867601d40a9841305b20fcc93d85070a120e3429392250ab61d140e690fb0f7a1cac14a92510cf218440b6908502024cba395c7c10f864032209c1530676104c285872b131a263c4cd85d90aa60fcc4c990fd14174854961472b871a282c09c81c90a12142c283831b00ea1cac2ec917d254a4cea505c1390a12142c283831b00ea154c395c1c9140228e4508889f05da10a40728157142e05e430a85ef0c1a185c95181668827265c52681c90bb2154c09c917d07e629020cdc19b055b1cac7fd415394920b649488153132226244c5855502ae15bc14a9229262a0ad20a9d293071a07245249291029a0c6c949850705b208b4284850b00ea175406992a90aaa2e0c2b2853d0a520fd4307815303ba3d8494c800b02aa49041f8415383921754365820b07e201c40e0816f02a6182c30c866908260ab4505829514312e0e6ac8b831956099c6a781fd03fe07d40fb8c1f1b4e002c02a8d4302021b4c7b38ed0a55322545178a07142a35ce214815701f92e0e94a888a94934a4c1c68a489703099c6a74a4985ce415c2b19291029a4a4c18d8a4910e6266c4c481cd255129265c08b830a0e174c0e48d73113e280450880dd02ae05a430486710bde49440b8817905260b4c524822f0156102a6b9c1c90bb245f495290af1ae54aa62ec92a582ae15bc3325293867649ea8f8c13922f51ef63df87bd2019453697690fca1db15b48f850e7a02e327c2024a17942e292466cd3111f71285e3f387e908a90d0e20f8cd886770cec1a1831b09fa285c4898911122e0e2c1f9891919c224727d4c5dd0aa6136438a857c942f0cec28b80751f520b943ef8563123624944918555142d3ea619d851700ea3ea416c83731226246c47c8923029a24542aa841d02861f6414a90c31ae13ea619d851700ea1f7c48d88f9124605342b1855502861f627bec44d0a2933460bb8fda948f044c06381a701863df21efc39107bd0cee1a1831b0676111428b844b2551287e09c829502d2439c92847bba6ba05a219dc51700ea0cec50781570f760b9416c8999143a0dcc0e48139244a15348a692288f770cec507851700ea13f43ef8a4f0bb61eec87b9337149e266417381c9027210843e48a4702f231cc87647c9a22a0f346d047bb867601d42b08a4f0a2e1f7c5078a3d0ab204fc3ec8f57029a0b5c50e90f7052a3b9a19dc34300ea13f42ee833b05ca0b5c2b087bb07620fcc1c587c88f77177482b8cd102ae15bc2bf85dd0e1a1c3c338870b24a20a5450f8a1509b21eea668c0750a2e1f7c5038a11142f106c582433b8a2e01d466882d906e63ea4912854d07e643ec1d885dd067612a42c0870d0ce24a4c928829513164bac50b529393124bac6b94fa980ea145c66883730aca4892668c0750ac2177427e8cd102ae3ea40e48139252605a42a98611145a1c5c254928ca52715bc0ab85dd0cca04e47d4d2e7250a2632668c0750a2e1f7c50889890aa61084582c4d91e751f6628b8da90a361f6251ac04702911f7e26184f28db31b6437747dd883e438a3eccda70dcf123425b46d3805e3ea492d4373898613d21a1c31b256a0c6c95284fd25260dcc1a182e5255e2c14251c4d925090dce09c81c92526055c2ee81690c221c5c94684a916090d0e4c3828510e50c6e03a82650636334407d828d0cbe4da428687db0fbe3fdc2978513146a143c27e8a4b145213d488f8a4d0bb20fcc5208921062e1f743ec92c323661b4c25384a30d721b9c1a18372a6d3143418d89210a1a0c6c5258a3b00ea28a49b48a4d0ac60c2c2aa830308363c020f5c1cd03d53346286831b19a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc879842102b2411a556cb39164a15642c5476b9fd2080c7d746cd91e62b04994815702720b6407e8ae8851f06cc286850f0a22144c0a980750ba613f414782e505ae1f7c36692650ed60fcc194876f142e1ef4814834d09ba291e4eb8b1d166e2ccc18b8a0b86823c324ebc5db214e275c1758a0b084e15c486586eb20c22b5a505cb151e462caa4ebcaaf15764c1c55f47bd961a2b4455490ad15fd1dbe07581a5028a321c0e38faf00c205823b5c1b3051e1b3403a81530a1a0b943ef86e724ca03ac16b85110a2613f42b1830b0d121dac09f884315f22ad45948add09ba176c2c790cb163e291c933820302224bdc121936a8ed701d41858ffb0fb2146c6c183f51b420efc4218365148e044499e46cd80ea143417287df05ae054c14384fd11ee233426d85db0b1e22fc865829511da0fcc4738563027e156477390cf1b510a3e286850f02a601d414792650d9a0dcc3de80750a1a0a3c36683730dce06cc0a985110a261dac09c89d313b227c426d89b907e60ca44f3831725ca3c5403883391f5e409c775476b80ea14341b986e70a22144c3768ffb0a360fcc1948da11b161dbc3b589d28edf0ccc19b8d83225e30723b5c42116191bb60758c871eee05240438fae8d9b0a3c0d992650a1a01d49ad814d07c20dcc373830b1ff6146c6c182d90a1e14449128da10aca1dbc29e8d751b360ecc56e829515690f8628680750fbe158c3ec86e71ff6146c1858d831b420efc594842113bd0a3e0a98287036601d444388bf051e0b64466839f82ee0cc614a813902ae07240b492bb0c16090c33482a8851f221c09c81570392144c470850d0fbe23dc26d828f07e6236c47681690ae21daa147c8f711ce05342b18b2083670e7c19880750a1a0b943ef82d70a2609940a984fd0fa203ec147865d1eca1b341f991fd0eda17642a981b30dda15bc2bf87170e1a1b5433882b5220a0a5460883e115bd06ce5678aa71f8e2bf20d8c76d0aa617648fe866f0dda15bc505857f036206cc386912d15aa1adc56f46ed8bb22ab454c8ab908520ba4376476da3fa2b0c5858b1b15d62cc414a92c3203a4942366c50d0dce144c27e856318ee0c2c366813f15662b6c5888b2705d615bc2c784290bb21db2366c50d18ee143c289826509fa19bc3668b2706061a246c246cd98ee1764366856f02ae282c2bf81b30e2e1c343088671225a05bc8828adb23ee1f52366cab309be1b32337caf1159e2c2c553842905d2163c91485d90cdd23ae8fe89d71416073446588f511d629262c785d92195282e0b492a50c161764334922915d5275e45e8ac3157207342ec917c866301d428686e7073e143c0a987d124ca355c1b983310f7b0b6488f801300424d2c7b0823101fd0cc6286851302a629242b7833113a2275c4f785d90aa60fcc2bf8a0b13c90cc60ab82e704ca03ec147865d1eca01d4286837301d614440a981c9027205a43048671220a07a4608927d0f7a0cc4113808704063e1406a8c7b1a6d355e3e8926501f60e7c286850f0a2209940a9807526f205342f382d906160a3c32e8f651aae27444db89dd138a155418182951b0a1dbc6b64d578a1a07246ab8f0b0a1a1444132856f02ae05a43048671056a44140f48c1106620a546bc830315b53c2e7688ab29aaf4aac553413780f202dc09b48c58bb2231263dc245048632a2524c9b715861f062ec87c08bcf01d43ef815326f2053463b85630b1636a47f485e68b1705342b185359a8609146d4439f8fa20e7c03a850d05ca1f7c16b86e70bba143c289815309fa14d4254858b18f61ef41f9871503d23e345244c7b83fa080c93e92272201162e25482e50ac634ec185858b15e71374942458b8faa2ada29ac2d705ca499428686e70bba144428982650ba613f463d83f309ba0ca454f856f02ae3c2c25084a50b16154c29a857f07961c343878f5b0ce21c2c15a85af052a1634566458b8a26174c27e8ad310622bcc7fb842923c640a4583453582ae15bc175855317e215fc78c870d05e619c489686e9056a441440585350b1647446084a9f953e2a4c5558aa308520ba42c7855321d931ee172856309ba31ec2b782d705ca177428984fd267e2bbc57d8ac908524d2263dd33f15410e7e1cf87d124ca01d428686e71aae12a4840837318f5420625480750a1a1b9c0a984fd029a0dcc7fd8fa320af15bc26e8f0a9ff7054c03a8da5048a091c8818fe9194d3e8e09c813f1365355e932850d00ea355c1b9911f10023d9c3d04d57a4ca14340a98075029a0dcc26e82d90a1e14446ab8f67137a272c14a813f25fa1dbc6ba4f6782ae15bc2ee81c902721994771c54d2449355e4d78aa102722e0e20e8da0918b072409d855125490e7e03a850d0fbe1b9c289815309fa0e7c25488c50e2a137425485dd250a0fcc524cabd23662ac238ac5dd09b6154c38a8580918b17740a6856325fa34ec4f08a49156d0e7e03a850d0fbe1f44373815317060b9c93285130ba60e7c26d8d56873f20c44628ff7073e44526abc5dd0aa64dbc6ab856f0afe1c3438786710e1644142d781e90b1a49f43de8f8300e24d1c0b78139139d355e0a089ae970705342b192fd15f6272c26d8553027236a2524c157251a07248f84a1985423b8a3e8c50d25c51f3e0ab87cf0fa221e443f92510aaa04fc33986692451285e7fb85611337) (ReplayFast.packedGroup 6 0x4e464b8b55047603f46548a630b7a4ac20bfc99d14ae3b445294137a6ce072409c93770cf219cc30f867f026e0a0446588bd041e05dc14a82bc826f299c4568177016e0662040c15301020a0417681a100ea13f42ea81370a1618ac47188dd0ec61d9446080e5201a0a4c44482d70d12233c35b88ef07e60e9c2b188e9053215540bf429382ae15bc471842911ba174c2ea81c9027205a430486710d9e17bc2fa928f02f20a4c47788f107e60e8c83e462b80ea054c0408281026e141c0d085d30aa618ac16b84f90d12137c37485610ac614fc1f990290946105445d873f11911ba60a980750ed518ae2a985d90a160bb427e861d0dd218ac455887d01ca1adc1f988808dd3176428584fd0ac61f942b788ab22561cec39e887d0e1a403421486710dd20fd42fa858d0526220c1d1924c8fcb154c2ec862a8c3b22d4455887a894717642a985b70e4a1c4489590fd0ade22e209bc15301020a040a081a111ea22f42b788ab22564d9c38682d70ce24dda040c4fd02a606840a087e50a1604dc16b808109460fcc429856f0c3a44ac4588a7d03d62a2230ec7170e1a1844338861d0bea0a544514853914229540f58a58894713f40a981a102821f942858075026e0b5c28384f90102158c185885302ae128c4588a83039a1554181909f2531128e251815290a706840a98a5f0947176426f84a2826f142c09b89ad10ea26744d185d9039a15bc0ab9303134a26841f981eb134d04de4298137115704e40e485d90aa64a9209bc8b1026e29da429c8a1026e294a3f2ca8f115a296c2ec81cd0ade055c9818a7f0f824d9c16b83f314ce3f1c542419b8b1a10640bc819a8fab02b493847c99a6208ec6a04641a4fe1602198c23b19bd05060a081a102a60a0c17282d90c8226ac534817706622972320c1410342054c28b807506e6177416c82e5050619044ce899f0ade055c14a92510ce21c34771857e8c8307242ee82e5050604e432092250a9a0fcc9528781a2fa2962320c139050605347b38a5709ba2e0a0a0c1a102a60a0c28b80750fbe050454884db0bb629742c5878113560b9c21081390c821f2430f934315151e0627e82d707e629a47e38a868edf108438ac139017e411a2c5c1a11522054c03a8a8117f6158c2c5439f94e240e453641418342054c14184fd0282297c26e928514ed05060d0839f02a60a0c27e85530e2a050425482d7071643220a0c5dd0aa61c5425481411341128e0d0815300ea13f42b1855317e2128c2c5c58b05ae1a243b5ce87046e08e470c8fe91a5d1a26266822c8b17053409f8da88947154c52b856f028215fc4d2870d05ae44b4531439f82a60a1c14192b51142128c17282d910ea0e7c45144a382a60a0c14388a102ae15bc2ee88b10aa615fc45884db0ba61c3438786710e160ad42d78293052a163445188ab03220b4c9a384cd21290f8609d841d208d06ce2b6815922f6160a0d0c50d0a1e1444289815300ea174c0d981a105ca1f7c3e8926507c2128c3c0896713063fdc1f9902912ba0ca499a897b069a137c50544a387c21f4493281a100ea143417287df05ae06cc28785110a26054c2e984fd09461e144c28ff707e6136c814895f06520d344eb44a382a60f843e89265034201d417282d70366144c2e984fd07e6128c3b78a172052177438a84a912aa24e44a387e512b50f8603a81a10fa21dac28682e50fbe06cc28781530ac6162c4c0898318ee1a2426f83e08b170684172856300ea1f443b5850d0fbe06cc28781530b1626144b8868909b615641f0458b82a60684172856300ea1f443b5850d0fbe06cc28786890dce1374556855507c3386411b824323b234ba0d0c1b30a1a054c03a87d124ca06843c0898112160f841f9837312ea447c2b686f913050f8628687d103660684485898100ea1dac0a9896f0aaa050c1f082d9129e02fc20e819f0c3619ac914894087c3054c03a87df0b1506863e892650366143403a81a107c21b9c1b9911f244a0f4417e877b0f0a4d2c376c4a926ad0f860a981b30a1a01d40a6837307c224344b8814309ba0c2c4af83031b050f8603a850d0fa206840d982d906e6053428785130dce0c2c1f08901120a12a43ea43e180ea143437383730366054c27e83e109523fec0a1905712790f86932877b1272255c4a38ff7052a15540a184dd1aea14fc3ec41a18fa249940d9851300ea0f840d0878512d224344c28ff7207233644be41a18fa20f8403a815303661dac93286ed0342128e27e896115e625120d0c4fd0342240425188fc8343054c26d80750a1a1b9c3ef81a110a612a469d8e150ac214fc50c48538a2625543bd8ff7207233644ad41a182a6440c12181a087c306cc0a68853121a25c40a183e090a706cc03a850d0fbe1b9c2b1814d02a6214c556814312024bec4874aad92ae4bec4b948538ac601d43ec8ffb0aa612a4793478b8d9a0fcc4b746cd82ee15540a1922925b20662147c555028648a4980878a8367143428785110a26054c03a85d303660a3c428885316323fdc36682e505ae1f7c59c8ae92652163c3b586e71612137c3658aad07e62cbc8148317166a0d345054aad96120f1c59246cd8a1a06cc1478513163210a4429885102a601d44f686cd02721dac5568373223e2c940a6841d1b42091469e4aad8a1a27b409c807502a61f7c59c8aad07e6)) (q (ReplayFast.packedGroup 6 0x5d621c876e82bf1cfc105415d85c6020209ec38d01020e2c3a2878b02ba04f424a820b088610ec22784cd09964b4c131810d0252413402a90270f161cac07d8235190e3ec41718561067a020c88586d3251504f604081e31fda02040f181e11ec607740ea815d07220e341c5878b0e8a1cac07d85d309fa49c408980d901d2039c0ba92410df204bc092840b03560b5436582e31fd61ba435b81b10bba199c09c813d02be485c4da87bd1385057e2a982a502be2752333c9550ccd06c60d8876d0272176457289e5136e432c4e246b790a61bb44ba89410d6e259a365d27103560e2c08980e70df21cac1ed83f30aca4894365892d26b61f143ec897b13be15644f8497b92f6108487c497b9e4e3b4459447c58f8a27b2496c971130a42bc48646cb87161cac2b29225022649c40d585d301ce1be420580e924821e2c07d84fd0d9625ec97e892d0fb204e409e8fa313821ef614a87bc925b154c4f0892d164525ee912811324e206ac07386f901f622943ec8d0700661ef44bd88fd052a23fa4bdc19721f11ef66318ed31dca057c94346cb98ee4c149bc8d8d0cde369c19b8c1e8c1f0f641fa415d8d960e341c5872b0102057424a84430876133413180c9018a04348138c870c1e0fd41ec82e30ac1057e2548ecf1d8e0cd462f415d8d960e341c58745010217540ea87bd07ea0fc40e2815d02be413408947bd810207840f18f6303ba1b2c1c6838b0f161cac2e984fd07e6096c938811305c60b5420480d901ce3fac14d924507b204cc33389550dd31ba43de8a470a364d5a4aac955036217744bd8553055e19ac33487250e1e160428d87b692f717743768ad3052a2a7a4aac8530daa17642a982af0cd21c3c2c090fd095225d236ac945052a254a333c6670dd21ef4523851b19fe0da476e4667855219b4333866b0cd21b54338867d0e4a1c3c4aa89330bea2af455892c3155525562ec85530f6e340c1b38eca926725144a990d312fd24b620b90f88d970e341c5878b092618ac28a86cb022610ec7f648c9a6b6050c4b848a58aaa154c4b9460f8baa0fc4307820b0dce492c22084fa910705640ab8aa290a725844ac8947149224e23f2c13921c51f7e0ec81d504c5125628a878b09291d960918764892b125410547c5964a42bc59c478b8ba6494c373876f887614523b5c17902ee2b9a3b2c17508a20a723a2c4471ef91cfe2e981368df3132c1a846e996122c6459786b715811ac67808f3906663c4a344c55502864dd2321c09d0136071a163c00b001a03e2095c12b058e0a62315c0690659180e3018c308bcf1334117458b852a42d20d0c3a9081105ae3218237048a3a0c73a83371889050605381c6826f400c0fa408182a606840a081370b16020403a85e705ca0b6434483730c5624cc47d80bf09ba1b9c495816b09523fa4695462b85062504485894f017e083c0bb8295057a1a0433a90b524a225d40d7878a8bcf13f42f38933126e249c2b7892b09523ea22f3c153050625044c1856f0aa6176426f86b10b6e16bc210858f12160b5c4a7458b93020a0c49a41418b160b940a0458b8b16050409b8081034201d42e983730dce16fc1e583d100ea0dcc2e9815305b21a240b58f611fd2080c0069271081249746838239048e1c4c73c416b82a6174c2f3900302d5162e0d08141010201d409b83730ba60e2c3a285be828301d409b87df0342050416b8689010206840a980750ba61b9c2c580ff0bce04340d390031e8607d22c5cf611fd241bc10192711eb9050609b814102a6162c59c89ed1582055c3b7458b81020b9c03a81370fbe06840a985d30b161b9c3748443089613340b581f70c551ba60a980750ba60e2c28a8445092a18ac11782cb002a007405186cd838e0fcc0b0462b8bce3d847f48203001e49c48ff45e781fe0444105458b826e05042f3447d8ab64892149c125029105ae07f8111041643c40fa4137871a02060d08153010204dc140828310da05ac172885b05b2034c4318689052602fc1078869029a050c64b416b826e02040a98281050621b4437816b10b621842b786f910e105ae43885d90a16219c21482ed09fa0b5c431858f041e21842b790a8826f0684040815300ea24d442f82871266249c09b82e505b223ec06980bb12521a240e582930d9a24ba09bc9270ade142c49684290a0e13f449b85d90aa604dc47d82d7213a24a209bc93709f205fa040c1a102a601d427e8141026e020491a850b0a0e11f414088e111ee039445f816b110e0b5c34488cd09f2083c14a84df1cc20a6400e80170302049c884416b917e055c09c88f702d6236a23ec1a1028204dc0409235115e068452e850b218e01d45488a7b0a0e054c27e84f909be29d42c583f30d6e2a1a0bfc4df032a02fc21080d31a4d04de0d08141026e48d40a982e500ea0b64069868905260534185817f05021f120bfc88711ce3b4446d413785ca068416c868902a6050409b80d3052605340bf815305020b94069829305b201d4185847d10f621e443f8303041e04fc6a9447d850211f445b8ed1116911f60e4813902ae05a43048671220a099c05f8c9682ff020417281a105b21a240a98141026e034c149814d0a1601d40bf88a5061621d476888a88527054c03a8527063603fc2ad92591ec105fe17280bb05b20534185817f02ae0a4c23e89a08527) (q (ReplayFast.packedGroup 6 0x55c14a858f057e18244dc908513a505a6085850b01020e9c0b4836d0a4e042c284850b01020b5445585d9027207342a9917d033604f43bc8507051e1f7c36987dd10da173455188010f9e2a92436c6090c1619f4334906520860aba3eec5090a0e1ffc54b8a950f9f11541f983a30ac649323a5c08904150db616a874b01be0b541b6477985320074475436d827207341b68a9d155605dc05c897486db07342e48ad301720db23a5cab10b922b620b4c10b0a16020416a83a70e9604e40e6816902ae2aa403c80b90842426a0b4c1cd02d2182c05c8421207d1d2e09c8b1d158a35cc57643a78216020416a850b027a13f41d3888710ea222443e887710f20bb43bc43a78216149c09e810b0a16020416a87cf03921424283828f0baa1f7c3ee85d90da6154c09c88ab033645f43a588bb117211541d183f3074e158c14c924c8da714240f184b504c6232436586d324ee082a3eec8ed11811f3e0e488af11ee238445f88cd05da0394214815702ee0a540df868522251bbe2c785d90ade0a54377867f22251e3e979905086eb15b40ac809680ef13f41bb8375062a0cfc03b474580ba07ba085c08105c2042a2e6c07902dd06f60ac8c6521f9042e147813d010213f416a82e30e8a042c2e68a1905d615bc3c7890b129e260c14a858f0bb206f23c7c2850e5d17360e685cd0f1e26dc56181390bb2154c8be8ab907e605342b1929515651e3e0e685dd050a26745288a5f027205dc2a9917d14b20fcc52b841f265a3f6a2e6c4fd05d615bc2e6878f13de27142ec81b9852a163c2fa86730cea19fc37581b905811e3e0e681390b922bac2ec88c50aa62b6c8be83f315bd172609c81570b9117360ab856f039a13f42ee82850b9a4c0c44083f31349173614288ab02ae29ac09c85c9852a05dc07e85f50b92474c339410b942e042c4988ac082171734142810a8b9b055c53489ab15220a5409c911301fa1a042e6878e8e8b13f43ee874510da218442d886310e21774175856f052a163c0ded1130d0219fc33a86ef037a49423a2c4fd0fba1d1445e8877118217740e481390aa645f445c83f30f9d1d1627e874491e71364892474582ae1f742b788f310ea222443c912b052a1d12479c8ab11db07240ab8a1f119d1f7650b88f3117e221c46688f7039204e414a858f0bb61f7486588e707e623b2475c299002e23aa435c03f019d11f614b847d20191c5e0ab8f8d251a07a438b886b04150a3e04082e1051d1cbe47d893712521cbc49349d78e1a44aa147c081027a096c14789a30e7e456c10549a7839243924bdc4c309e113be27784548da71b4c80d81f492eb01e40cc81059fa60412498c28514b923ae07c84a69167468451a486b8c224222256c05d09591f8e01f8088851f14a4147476d8eda24344b8898512a2072c14a87dc86db01e41b647818aa61554474428f81020b8424684b7087a1adc10281ff0412127c056813d010213f414782e304aa0b5414d886b0f021f8c48589411306253c397c56f225605dc2c782950e5e1c323f1c7e311660fcc0a68c7726f22e046ac48b3916627144f789e50bb225d2459d1fd02724a0447581770aa62baa3f1c9a914b622ac5474781850a17743c083f3029a442c3f1807914a91e0644081cb0f0224c449b8975125122064ce899f135a3f1c4d34781827222042a988ab0f01220652f931b14d521ae50b810b050a26ac52e931b14d10a3e056813d010213f417182d5148e21ac1f987cf10da216c430886310d2177414747cf92f617743e78877116e230445981c9083e4cb4668486b948e2204436886b10e2218c2ee8974910325ec2ee89d70e2e187c3088a7b1112220443c8975884e25d253dc1c902724af23f1c285126e1f8c4934a5594a61f8c53b4a47948e285a524c61f033d291e45f88872636233250cc941050a249a50bc981126a0a144374a0ba2c601fa4ebc583251a15b445c49c390ca2574142892a9383004400f80ce8c3b187446e49a3801645624bfc405032525ee479888511ea22ac45e461d8c3a236a03bc5d30baa01da09ec38d0279259e199919292ab0ccc84c47d986ae0d9468d413d827a0e2c0ba84c301020b8c27847458b1e0afc386466f88ea13c2253c12718d904f609e8087010a03ec04082350fb20b8417182d504060824131896722e21b2c0e2801d1f0a0a64337838b24821cac0ba912f0ac21d14148898112ba260c32f833d2132154c31884a68e8b1d1419e84a90a3649bc4b0474592be250c4c28951067a426414a84d906663b22337c08105aa098c4b386cb003a058414c815505c60b8403880fb046a13f41c592410e5605d489785610e8a0a4432f863112f60cf484c89550aa6129c337813913a1129e25383331e0e37dc8cc8d0e92ab27bc5478b1b12aa2baa4bdc9ed151a2ba44aa8b188e8b020413186cb003a0a648b8897b067a12a428d8745027249bc4ea497b867a146c3a283f30ed925d62b68553225a1c3488d495585d205dc0e48139085225524b3c6cb119237ba4aac0e515c124b60c693169193029c36547d9822204f224ac449089e145209ec13d0986020412e826124e24a6c293922d09291f161ad8d828f7b38643b7d1d71a811db6464922a8e8b1f648e18d408ddb099c60846e9890a45ba369c06b0e7d1b2e26682328d6f11bc373466788e21b9a0d8c4930651) (ReplayFast.packedGroup 6 0x71c0b083f320822b8209ac51715e6327c572813495e708d41308d2d1812117c56d4ae585ae0b6481d8d2d181234a468f845f15b608dc67191c908ee2b861ab8d0e826b145c1c9813523d634b46048ce308be2b9209ac3930a2e2b8409a4ae5846e2b6a09ace85191e3c1411b813495c30e4c28b8ae1188e31fc04c84c1046e086497a828a95c3117c1c9851715b608dc671903b01a206a40078d59245e0a8473144639c8223242868e1308c6330c92791eb193e2b7e6fb83571c11232628681f708f23e3c13c84c923920b64129866381de08c2231ce1306ca37dc1af8e0908ee23247b1413588d62b6a03dc4631562143428b852b07120e345738f1900f6081470c81350412324209ac50d04ca145c2358adb046a090c697924f01a6034416b81a9001e48bc6aa8da880f70bcc1328f07229240942388adf1a5e2afc1878f6300b200ac0808f831b5201447958e190122073c121828b0cba198c2ef85f7026a01ea231cab10a1a099428b838908c62b94232824515c12b961028df7157e40947c18cc306c23822570cadb04122b7e61b8c71204a0c2c7b18c090c9a0f246424adb805e3b0a231c38915621434132851715b62b7c1048ae508c64b340188ec315c12b961278abe95bf2ac41c4838d15b6099428b820515be2b941b3820918112b9e7ff84910c5601bc7c74ae588c600c4761836719852b7e10284630602143428b924f01a200a456f4ae186c6384a56fc4d704ca07fc14582790cbe3e0c31881df25152b6e18084d70476091410293131b912afe0ff827895632ac47208abf08de3afc2388ab395663a7a55fcab11c82143455f8ab915b315842b285b915af175c92983f30aed2afe5588ebf1c822afc74f902515ab33d41b48eb8957f2ac455acebf15670d8c75c4ab18a1a09942958389156209e413d80ef193e2ad455985bd1577158455cc53b0a72175a559cab503ee3af47568e591566376c22f912f23d60c3c67a8f3f047a4a0a558c3891f062ac455ac47508ee3ab4559ce9f06ae3ae2558c3891f0647241728aaf0b7a33d4756835f1d712abe171838d01a52ab60e580b703392a8e0a281471c5913be23684b689cf139c2774a9f89fe148a54ec1cd1dbd2a5e9988db887530ea42064a958aaa156458641b1865206c424bc4970bad2a3e92984b695170cd474f4a89985609f428981b08ef31de477c92fe8c8312a432085258bba1492543d2330b5d2a1622284b694fb12a42c147798ef23c123e5c7c70f96009a53dc4450c5523864708e991d720f146b24a5d87823a5a52cc439088613ca52ace9906723142523ce991d5e0eec6b24a1f809e0c3250cc4cf0699285e26284f293d7174c29649e58ba626d429649bfa0e241cc35d865a936b12cc25a80d6936721cc44f8419113126c602c851b08b2121419b919492f711dc278497599e208f472a4965850a422a4a6c2831fe922fe07f88be90db149c436485388d6214a389c4d70e2525262829050927f11948cc493b8b3640f2498c4cb24d1242617d8f7e863b0bcc18e490788da47921bfc37f248122fe7a888bf1ea608f4679490380ca490247fc46d09e923f623b912e91db174c2ea83f103821022475c0a907fe064a3bccf330776369a2e6c7790b9a401a470c8e11ad60efc6ae48e187860f0474f48cd8bba45f2464c00d193d22fe7a8823f1ea51456249837f0a2905d60ba837291772ffc1998c0491730ce419a8f169103405c64f487d877e0ecc642486d88ee0dca433c4671c2d214e231845d1c291f7622f846508d63c0a3e7cebf078a35a23cdc05d03a202647cf479798a2312c1ab8c4e8ef31de4803478f9ac235941ab8d5c8ef30ef41e28e968edb003c8da476b98aa308c11f8c3a8ecf015c91847378e6e314c626833318951cde751833706723a4a397c2710bcd1cb601c8c128e27118c7e546ef9bae395411f8eba82a703fc0a946d59c9e08fc6e646b99b9e08fc728413b8276072495246878022007c06a4525895214922e7cd99077235fa2e6c7371ac50e9e19a8d1287471c0c290436d88160eba147c58f02ee0a3a160c78510521ecc7688842857f429c3b5828f98e616ca0dcc4172419066e20a89ea82d305d44bd415d8cd648a209ec2e90ade0a54396867b0d0e042e92881b5058101de04082e100ed025e68390f90e260da41b28ef280ef0574085852702d2042c04b808105aa04f414781b9057e0374176850b0ef2142428384fd0fbe0db41d385d90b9a240c3b3890111fa23fc214855308aa15bc2c7819b23c6173c48389090d720e8c03b46d387ce05822e6c50b05da03741d3836d09fa173428584fd07e605342b190af12c624f44a584290ddd17362a985d905da214c2e6842903362534377893e8b9b24ec4a48965084e1bba1d3c36d121e25144a981cb0daa05dc85e897907e605342b18973114a4b821b6c90d128625440e5876d052a05dc1f990bd12ed0afe3978934837313ac369419b862e1e3c87e4169812e042c285813d010213f442d885f10de21c443382ed0852218416a86ef10c5025e085808105aa0e9c0b4819b057e142c27e8097136226744d781eb136a0fcc10889b2812f1764175856f0372055c2b782eb0f2e1e6c04b89be857f066c0b4808105aa0e9c4e489bb0ade055c14a82b50cf2184484289d4833705a41d3808105aa26ac4f889b9138e)))) (q (q (ReplayFast.packedGroup 6 0x275c338867d0215057614a91130286057434045218b5e171c2904b3781ba189a594c4910651063e0c78b28959b00fc5664b35a14a16c2599c46f096d2cc61f985628697168c22a834b08152cbe392871126d92cb621e830a96370bf423a8b1a9657471457d4b298316009a591c3f30de5168e2cf85a308a91a462338690964302a41a94b0f885210941f98b0e963f0a9c5c74b1d809602840674ae395c62e2258dc4c708a92c665aa8b17854e2d5a588cb7b16030a9c5c84aff96fe2b9e1538b94813310a4212809909820d22572c44309e92b8e8fc8baa95c30a9c5b7469187720c243488adb884a109c298839495b30a9c5c44acd8142009a557d143172d0c7e2148427063d2a963488aa3884a109c08d839693d30494013431380b20c8210dc3d3062505ee3228095043605ec2ef48d788d6077a464c02b00f91cd635085e10c721bc492d84dd23250146028847f1ec11a26272904e8c3b02ac39a449b80de126a160cd3f048608dc67141eb801e46c209ac011003e0342084cf4503e901ee28b82650a1a44a456c807b021239041c4838d11924304160813505c20b5c8c48797065a07ac572839304f6070c344861d0de60fcc46b8aa3139b113421f84f891af1bcc1d8918907b215042bb85d7098a13e422b833d2132302c8c986f524ea1cce46b82a7054635b2344d1eb1eea06aa30ec9e90352020a145ce651cd60cdc61e41eb83fa49dc1c98278826b14340848e41071a40ec16090c111920e2456c807b2252099428b813505aa1394275825704f209ec0fe879703e6126c06c81c305161bcc1f981eb21763ee422a41358a1a0424720838d20760b0486088c907122b6403d82650a2e4624173832d026a150c16282c904f2175c0fe857707e641044f486f2826b14340848e41071204d416082e7218246241968ae5071a40ec4648ad900f6099428b861d0e6627348e489b3087a175c2bb83f3029a0cf484c83330d12235c1538af30f1d2736132827903fa0a2a399c4771eea44bc041461da3121bcc1f9861d01621ccc23b84f912b7112c2bb85a4816302ec0584733957e1a241ab8cfb054632e230ec61d10c91a2665a82a319ed0b0628690c1021239041c4813511920e3456c807b2252099428b82d905ca0b8c27485bb09c62abc3cb8ae50bae23541c9849903fa126c13d80d903860714816828b03d60fcc5709041029a40643998f4705821e843448820851727a47ba808283d70a2c4ad89cd137a273c0f58901084e0564174817d0d0a07340df495b81722afc20b8acd154a4c6c4ad4abf997a0a8c67e49e98e6e2afc34fc9e90d3e37ea55fc4691c8e3b5224dc49b065927a66178c27066630a24edca2d0aa628aa4d9c2cd2105235e69a82a51bb923562868f8f0cc7198c13c47978a860a6a38ac17720ca428c89146f39e4e15642a98af8894705dc87090648517230c46b887b11aa219445a82e902fa072414a90bc83d726bc4de90d3139d06e60dc88450aaa21620dcc5590aa6210a084c4b50211066e6d08d8306ae36520bfc25501a504261c48ae7071a08242958ad90a1a44a40ff8abf1f1e3e0c10281c3038a03bc3cb844b08a2150c57083f51f721504084830107b22a8c7f9809682132b647c780ef0de603641c48f83071a01ec132851702120b5c16a80d3033606e414581eb02fe02ec26f84a3110d0a2e0698ada82ff025c0bf828a8373034c0dc89b3113e230443881570e2926ce57180b703d732f467782451a4d06e64ea888913d227c44ed81eb121d066e06981b90336025c4d98f7513d22bfc84c49b3812e105c7ba8b2d160242620cdc55302fe066a0dcc9b30372154c571cae3148906e60dc899895c728b451c892503d6293a084cf830a2e08c411a82e104aa042456d8ae3162242647ba8e7696232bfc20b8b01960e0c5c58b4aff93aa0c5c4ed4ae38aa610840cd4adb95b60a2e7ba828a95b73f2c74c8df115b631aa145d0990aae0a2c32e865f1eca18c46088ccf1b6224fc72145579baa15161538d64821304242a280971eea3cfc2ab828b13c73adc754836119dd155e32f86310cba3d9484c85571822077c6d8410992f22ccc4f48abd15c623bc58085c902111516210841513c515062a285410bad2b862b985d70a8a0fc23cbcad90a56143455f81ff1f1e03bc10283891f062b9c1c6820900f6099457085d724a615dc1ed83f306162c443cb8aff162b3a7474c835d1d292bfe57f8ea125d2387a57fc36315fd2c46588814d0352025a588c517012e4a2c12a846901a200a4761824515fe0a9c6c14aff95fe0d5c63e8f0d25d238f257fcc891e224ba47214ae195b214ac2868abf03fe3e3c07786f3038644a416684d10b5242ec259845495bf0efc1e28d3c8de70b6417190090de608c256cc50d15722b7c2378ad895bf143455c8fe51c812ac623b8f62826b327c7c180ef04f501ee03d8e410a1a23241c683891562099428b8ae5193e04d40fe82792182095c1c987e301120b6401480452392115c2318ae115be384a570c2431d85118e68f8ae11a5104d603d8e4107122b9464f8ab104ca145c231813515e63ce41af8f2895e7090c71d91f895cb143400a801d01de09ec7c180a7044e071c0b083e707da101c2eb85bb1fba472209acab100f614341c4838d08c639041328135002a0074077924f04f634a47c180a71a3e) (ReplayFast.packedGroup 6 0x11d44b1497386f2327a4b8c541075925be2dd8a5892db16ec8c4496b85aa08ca3f2c295039210843f2490389a20b3411947838a16240a399c7330f05130e26184c50bad25a621c9184925b11ac49649639fee1154264827a92174de40a1890a9297130c264903290a7416437c8852927b10ec8ba48539f0609e23eec53d075911663ee88531bea11646f9492d807a4154184491ba0b23e0a051c4c90145241612b90cc8443112c11040ed81da039c1a848f38a1a01da051c393045a028c13e486d81d609f22fec5fd06191f562648259244d1f4674882a11ad51e0e6368df684833afc67a82411cb108861108ff88eff459489e40b1816222423bed1db1ef647da39ac37909351bfe052837d069d191e323865f05191a16222843d096d0016002836706d23b12002c369000a3dd46b84677a37e0de47b1800b001a45ac19640c186f20cb2002c00507a2038c1b48de3054e3b82002c005001e0c32002c0c1165a19dc0998369015a01c48a384d70dfe1a1424f830b22a20c340028ed881832cb433b8071228e04cc1b484d7015a1a1476c86ff093e0c2c8a880c106191a168a383ab07c61a1437fcfef1db91a1634283371d991a1622c83ab07b6378c766873522791a0e2f091da8cef0da48498c5c8adb15b453e467582ae461c2fa464b839602e4384450f84ce495a206c46d0a5613c215bc44b07590ace03d8981056e103428780eb04f609f415b82e3056607f47d7924f0b6726cc2eb440d90de0a1c20642b38a1e03ac13d820d04fa0adc17282d9121a25440bb82b2881b0b8c49142b383d215ac4a18295057a443415943ef87ca15da15bc2b7130a01ec32542b7856e21bc4c283ef00f626021f7c5db050e248c16a82e112a224344a1829522261a0433e86750e3e42d48928977083e0fcc4b842b780f6260428780eb04f608344c283ef05aa0b844a8890d056e41947ac81ae87df261403d89810bb6143c86080eb04f609f40fe89431f5e0e2c92789691f0626cc21484ff0bae15ac1f782d7207a25448f1897c87df261448682e70eda40e4165897d038e10341f781608a1f14344c0850f01020b5417182e10a2325444c2890d0b1e176c15b84d90b661c7c33e9113052a250a287c7d10a1a144c4b485110a1e0b8c1728923121a02fc4af86770b7a13bc436868312e20fcc4bb8329062e1cdc0888ce88d070ec40a688e08cef1434287898105c6248c26e82e5121a1e143c1911f1d6e10744b8450f930a1f44075850d1302143c28984fd0cee26044c285db056e136429186ff0e1644944a882d51f6919de2e984fd1fae25f40c3903d038e1be47df800d1eb6491c1e6826a8cb310f4278465188ea13d2327c1770579192e26c8980856f2614210890c84d73ddc0a7424d808227a20dac3591ccd06764b881b5033a3344069824d12de067443481b512360a1c6688905016e137467984f70b7a053416c8cf5193233bc152841719ca192c4b6424d833a21a46688905036a246c05b81cb00f624bc140824b0bfe194c359838912c641d4838907312da0834107833f1296169c99c81912091092e14080dd020d06d6668890505c60b544b9894b0aa605dc2c785d919a224140ce88690396193c05c8b34833b067448d82e312e625c449e810b036906ee1528dda833b06ec0ce820d01d609ec12582d9129625c4818896f0bba08d404084fd24fa07a449e91270cee1c0c26e8522849706ec0ce820d01d609ec11a808112e225cc2b188a50c9e3ae20ddc19d125e083c4a5897105b225cc2b18553071a25cc11a896f09b60a0c27b8ebe835f176c479419d99a224143be877f127a06744b982e3123606bc4b7814d05b2252c0bb8295057a1a0434186750cb242d44b5824b056a0acc0dd815503d240544978ccf12e2093413585d70aea15cc80c852d093e081414d82951c9a39841228a97055509ae27e808104d509362dd89e4849724f42b78970835f25c40d784a912ad06be0ce897312e224f4125894b052a3344482817705c6246c15e86810cea49440d786830ca21a1430f87110bba15bc2be80bf09ba093415381988497067416c8972833b0e344b7819d1236092c32785db05aa23cc4a5424b99a2241438f867d20ca06d616a894a833b193c1c6896f0bb624f466889050efa1dfc11a84db04960a0c49780eb12e202042b7810b0aa609f44a581e9265a16dc3928675056e06bc0da8cd9033a24b43ea464f99a21084482424b927a0e344b78cd10b5625c4125814d0ac6154c0858d6b1cb2252c15082c51d21092e4b884db19a22414125864f0ca219ac39384db0b56154c157856321fe3afc6ed8197228633d266cc155038d33464b882e512e624f408582d71295333e115814181460502647c1cb20a5321e17c8c4d012d3216263835298ff39fc0e34c7d889e110427c4c738892110425b4c6d83ba1ccc76582a11b09219e22e886698cb137426f8b2698a743dc52584df1671313e227844109e13136226843f09e1311e221843b096d30f6806852c83db472c0f64c3b86f24a2261bc01d001a0522617c487095530a608887e2981714146704c0583a6023c2ef443184ce10c25ffc11b077a14c41cd4bfb80f60e3a218c08f08612e0e0c58130886310c4216842b1eda0862218c1df13ae18bc218864504312e0622f925b20da47324ebd1a503bd042e14a856f0b1e)) (q (ReplayFast.packedGroup 6 0x4f609e82b907f2067c3d38ce1107e1054228843f07f6157c0dc843f089a0be417e8f251e020d6c1ac84631e760bbe13084f8857304f4228843f07f20fec2af82b9083e009400d8021089a0bbc17c844705f60bf417f855108360a7c1b8823303ea3c947988f011e263b847408e450a6e04741828307091613043cd457f839a4a92282cce119b1104e17485dd082504f61fd819f0f6a33841fd8809033e1ed41fc8845083e213c207884f027a177442b837107121ff467c883c827b0dc43fe813d0a0a140441e838910ad04f6212813d05fa0bfc2c3859523be213a0cfc6490b1e0fec0ca83f90afe178c228843f0abe107c01080130b6220fc32586a7019e067c1c6861f10821ca40d746a785fa321c68c83891bb9192e05680b9190e0e343ab45b18bb20be417e82ff0aa23c947988f010b620d6c1dd8a490e5119261fd83f9108a065401282f90026052c3c48ed11061178e210841d108915fe17e82ff0afe1744202457f8bc642ea0cfc41f0bb20fec1fc819f037216c439287110afe050c32445e385f60bfc0e083f107f20fd21fdcd6d07f501fe2f1807e8c43177440343fb8eb61a9c20b83fb0c421ac41c78d13249600840098195019e105c20f83f905f20bf404b84d70dba1cf43ab87f50c96210239ec01b00261fa236ec8270fe21d44325c5dd0c951ac620f83f905f20e2c925881f106e20cc25483031df918861fd875b0d4e105c1fc836f0682492c17c82fb05fa3bbc7848f21066633ec41043fb80420ae401286a7032a064c3ad841702fa1094174801b07120e3403d80f905c6071c0aa86b107f633e436e87470c42448a358c7550fe61f340e580b905022cda353c75b07f21a9c20786b08d4f1d6c2ca842505d2107c1b882e50f2a1e4c67c87a507160e2439e87b10f42177414284a90a021a9a3b0c3ed0aed192620f83f90c91104e27f84128eb71d6c3b087b310920fe441f841f05f20bf49258823060612a4778835d1df91ece42483f9107e107c17c924b10460c0c2548f028ec31d6c21f844d09ea1ecc13087608f6721241fc883f083e0be417e924b10460c0c2548ef106be3bf23b0c84907f220fc20f82f92496208c18184a91a151d6e1fc883f0572008422682f900260b8c3eb8231071a1d6c068882301760c0c66d820f06e21fda358c2e50f4d19262b78802883f107c1c6841f071220e41fc884310521924670899b109519261fc884310521d8401082f900261ecc0678648883f0fe44218451087e20a492589cd0abe21644b5884b19c21ecc20f802505f2004c17d86b1029633f24b5c3f91052210c4b5899b107127366b6884b12d620e46b6884b10520fe4421899b85f20bf4207834106063bba4b5d24b10520fe4421801b00260e2c20787e9811233423dfc8f30a590fe63df82e507f11efe1fc802505f2004c17e82ff02920f64171934b0b7a025a1fcc451087e15843df83f90fd2009417c801305fe0f644a4c2e102910fe621f87bf08a2158401282f905fe0a741fc83d8903734c46a882a31ab10fe611a8021089a0dc411787fd087e004c7b080250292338442783f9041e0b5c40e43f985fa0bfc40d896b13360fe44a4499b9cfa0a8c72e496b9cf60a8c72d49499cbe0a8c740481b85fa0bfc6e08dbf07f2370a3dfc451087e158401282f900260bfc40d82e108a210fc2b0802505f2004c17f87bf103705241ec47bf887e004c7b08021089a0dc411784510ac2111c16b881b139a22fc3f087c302161efa40dc2f905fe34da403c4a91f2920069a580968f3b15bc40447958ade1e523c2c31712911dee4b582628eeb109c212839c820b067c0e581048e8b122c3a24773a0ea0d0435a86af06d50dc66ab8d551aea004c012814908a21dec16a829f1a2610fc17c82fb05fe15843b988390f66206c3c282e902ee072409c8807052a055c6b783d90852114421f856105fa06e46cb83710a651dce009802502921dec16a88010f3a06e4228843f0ac20b543ba8451004a0b5414f899b0ee61e224cdc177039204e46bb8295100620242c785d906852006228843f0ac2004c012814913351e763ce87b502161e523bdd34b1bde3ebc075801305ce3e14162843f1ec2114417c82fb041215843999099067a1dec19987a08ef70be417d873321320cf41998801105220c4455877a9bdf4d2c075827703fa3eba6bacd551aae0b6401082e301d6416c0fe934b1f5d35566ab8451087e008422682f905fe0b9467082e105ae08c42b090312066355404083d9037235d2643c2fd190d18960ab82eb0c4a43aa6f1c7d11bb537761a088329b33384c1508ee08ee7042c3b94d55887e113417c82fd05c206a46aa4d7585f20bf417f88e11d5a3ae475983f9107d1dd63ff8775103622ac40e4abf957e34a26b9ce8b1d720a8c6ea4d7185c613d26b6c2fd05fe473a6abcd1317f5355627980969a7f34a464581011d7134ee05c902e9a6f06a41ec4343828615641a14d138a260bec17e80f7070d33f617c82ff19fa3bdc683c3bd1afd33f617d82ff19fa0ccc78783bb1b0d33f679683bb1b3d33ee01282f900260bf417f881f1046103c1a08f1b1dde0eec0a78d9099c3061c85d4cd18606334266cc41b081e213a668c2f905f631b677e8c6b165b0cdc7744a7d81ee3e024f4c1b91e7527962a982c092fb4164920827c92ef175c1fe897092c7) (q (ReplayFast.packedGroup 6 0x33661190df1891008e0e584211a75007e1fc82b90046037409a8285003e099428b849505ca0b8c16c87a30f1a1e641fd820f0f5626fc7ec859b067e196c2eb84050d760f943d4902b0f3d008e00f81350e76008c172876280470ae417082d70f121d0200fc2b904ca04d428b8495003e006407c819100461d4c3a680cd04961d8c3a4810b0ebd092e1718740819b05dc15c8501050625341078763137e41c419f86550ca619fc37e82c30b82161c2ca85230eb2135c20285d70b7e0f9420f4023826a0644206801f032a00440668023049602e40e582b901ba0a1428084530882113c22481070c0a1c1c29287e08497072c15c82850a0202dc647824b0c0a1c1c29288188047145c01180190882007c227801109ea0c5c3e5440d85c604d415c8285081a06542298023088200440a487870ac2076c0ea81390d6735ac6ad82a31a6510364b282b8860f0a5409c8d5a83230b54183819105b21f9a0c8c307081a072c15c8191016e092c2ff86b305b220ec83a884c881b0b643b14307826a064415c82d512ca176c15c87590e82163420c84db1f9a1c6a09ac135060e1d743d7840d10aa1d3c40a8851021620123a7c1cb0572064416a88470fb605e420c80b7155a3f4c125440d860e1d7409a87af039620d415c82e30fb60a0405b824b0bfe194c838820f05b22052183c13507f2110400f844f00220c1c06683511ec6025c00c81d503ae0044295874a87f304d422984410ac2076c00c81d50882007c227844900220fe41a889c11ec60cb43999099081a0cf4199874f105a1e7c21080b9157d1036227840d012d04d6170801f089e0d4409a844100220b9463e8f63012d1e264a6874c8ea301b491f46478ea206aa314c0ab09a608ba07ac0f5004d0d062c783408c0f027c91044b18472191c92b43238c520c8a257c3e90bad0b462d182d10325125e0e680790c0e1492215c4b1085612ba249c493092d1dc6245805d04ce0c9c7bd8c108027004c4b144e78026139a3b2c013217d08860098220849b004c126475b80262b321a5c0130695168e00985a28eaf004c61e418f8026063a3aac0131f811d4600990868e8f004c4da468980261a2223ec01308f91d0e00992428ad3004c2b4473d80264472394c0131fed1b7600990188d63004c80646a780263fe206bc01301ad0e8600983a089f7004c27d46a380263d52013c013004d115600984548d0f147c2e5857a8c971a8c96d45b58b6a3d3a324cc97054e338a30fccb31985178e138826302a516de12182451a1916d612182451a5d06ee0dd8dca8adb17742b645b18b3616fa282c03d11ad137e235886687530f448a8418b83160ea2010c09f004113060098265057238b2228c5d90f6d11360ed8764888f0cdc943443f84aa4c9220fc53d18190fee0be90a087f3008c008814886ef105c67c437186ba31aa1a1c44100223d8a1a0c17706850c6622984410ac10ae615c81d9a4ca075c82c81d90e620e3a18bc1d503b222fa183c4ed13821f7a15cc7eb0ee21fe418382b90fda0a5408585f50ff619cc17286690f2204e49144307862e0c1c3fd4317862e0b943c843178ee20c1c3fd81950a9a076c01181d503b2004409c814910360c5c17187b91a6608e43438c92862f07640ed854d03aa206c15182e30f7208dc6ad43078aa61fe215cc2d705b20b543dc81d503b21a1c63e88be8323064415c42ff8b6e17042da42fd862e1acc36783770b964b4217dc91b24f90be6050904a85df149c55c42df88d611746eb42b983b607642d382d2837333ac74a83671d55067e23684f082a3119c184413d8e66255419e40258e8638dc19b8e28804309544d9401b867239ca009c013033e0fe4228843f060e00842b2801a80430be417e82ff1dde0ee478d401b85fa3c92009c01b033e04f420f83f908a210fc010801305fa0bfc1838025267235b4670855f103a15440dc82b8804b0c1c00d8389033e107c1fc8451087e0be4012855f02a2154415c82df1e760d6478042df887e113417742b985f20ae20a8c84f068220f2012c13d00360e2401288130682203a012c01b071a0c1c0cf83f9004a008417c801305fa0b7c06782fb21f216f40a882b90772341a183c19f027a0fe4207841d060e35b440982df0f590ae6780835b1a51006e15c8371106e0c640cf82ff05fa04f440b93391092103c00d8013104e492c3f4437185720bfc17e813d102e4ce4424819f1336209a18cc36f033e0ae417f82fd027a205c99c8849081e1ac2183c5e3083614143da42fb85f20bf417f8f1b1dee0d6c69042b9857210fc226830705f613c417c819f05fe17341fc802500260b940a8430787f2114421f8564860b3adc0da8ea885f7067c20f855505f20bf47568ebf06b23a7a15cc19f027a107c1fc8451087e0bf417f82fb0ade1ffc99c82b919b2157c626879d0aa22c1217dc2b9190e067c09e841f0042004c17d881d05ae0b5406a42fb89b22cbc18c42b9827a0ae41b887ef05060b8c3e142dd9dfa342c1af8ef0857310fc22682f905fa0b7416f84f51001067e1fc819f108a04f416c8810833f0fe409e8811033e0b5c3d3419f87f204f44088451087e16ac2af819f05fe0bf499c883f082a008400981950c961a9c067838d189a27a20cfc4d91082135c17e802105f2004c04b819f032a06e61c680ce833f137c3e982db0f4d) (ReplayFast.packedGroup 6 0xa9c731434790760a946198e17068e37fa41dcc251bbe0d1c6f246b98d720f0c1e08f07048a37da35cc6b90147028c79d48398782173a41bc5cf078a402a2d0c5a108a920d683b857508a920ce76482a11b0520c64b08947021624e2009c07b002520b647488e7116e042c463482987e61ffa413c86510f6236c46988b5118a23721f6c3f507da071a411c54107b1205e4118247102d102e00d823b0fd9014e2058827048e014c79e48279a1e34b431d8c08904334346038d2b269e0d1c68a4817902e208460e863b1b05014e7258f070c763242009c2350102004c0fb886d00a5208e40b8ca717e618ec64e4821994e091c6d2481f809249e240ec3cb2425203e4078fec902f32541238d4c8f9715043e4c12907551f163e28d948b6f327465483591941102e725824719a910160408278845308a401d83c51e72322c7898d3f088d08a66358efd1dd234240158101088d060e249832c82d705ac6c08c1b066a36220b5c16b06720ccc60a416b98260cdc6bc40ab9b0e35fc19a8c18802708a400981fd00a741645fd4013841607cc11a8229002605ac07f805305ae0b9420587f50b6e0f441e985b503060fcc05540538416004c0b580ff04de07cc11a8081218208a440b805307a20f4c2da82d10156007405387b8815730ac11a8081136616cc2df85770a86020c05585530f950b461f9881680a7004c114816b102e082c07f826f03e608d404090c107e60b4402984048ec316e42eb416b841607cc11a80810452004c92787c9034e0b5c172876102d61fd605587f50f96042c56782871185102e2b187fd0b6910162028ab90aee16cc2eb85b90305101613282b907b212042a086bb200a168c0c7840a85a3099415c8f911f0a31fc7bb83cd09020034165819305a23ff420248178ff20534404434780b21c147e4868f050e0d1a3b0c26f0b66489c0e3844b0ec11f2611a822901a51dde3bb87c8902b07ac06881610c85204e26785d6900f0e6415382470c3d08a640382288a970f9c2a5416b8bda126c0b545b7a2023e2419c85b7263e3f3a3aac69f048a1fb2114c20b03e207cc11a8faf0102493c81985b30eaa497c114475581d6099415c82d70eaa489c22585768453082c0f88faf01d608d40409033249e26cc2d981f300261db41148ab90aee0fcc4084229890208a480482e69023158c2b282d9101f10ec913422984ca0ae411482cb08aa071c83b8160901331ec64982471a8117e679e8c91088e3c62051c3c507863bfa009c013046a07f404085f90145201e11a808103fa21b2402c03f0c0d200e399910b06720cf2400c5770bad028e05182788feb2a9c14388b48f9b00740b044079b8a08e465f427b827e05ba009c013046a02043e69033080e09ea324c23704861922098c13109811f3623b87cc8027082c0f881f3046a1fd40408013080f03dc1c740ab91b60a1c584401384ca0ae413d83930026071c3ff83ed07ce16cc2eb8227015616ec50b84071fb91ffe0e383f518fe058409483d88ffb1ff43ff88e7050e2c923ffc781050e31da3fec5590aaa23dc1438b388307060c11381ab05cd0e4e16580a707251fee1f681608feb3ebc11a80810fea437411a91e08ff31e7c14387f7a6f2242c0ce47f5a3c240ca3f9c5bb0bad1fc61f485768fdf13ec92447eda6c61fae95c8c6f066631d2145c03108ba323200dc28b0fd6006c61f47eb86660cd462147e989f2165c22a47e7817e02ec43d47e1988a18ec73647c3980e34ac6698d0d0c771f0c141863a8faf02a464f47d381420d4406a84431f8604223d9c4790f651f466988dc9054a36e23e6c4c9046a13d23e5c8dd050e2c2a009cab900251f0e31d828724111ee60b081c68f6f048c3b747b585b21f523d9c94b09e91ec655c84548f5f07d4084818521e11eb611a92030886027c115820b03ea002c7c347ab87d60caa31dc057090e00c422e863a8f5310e40fa47a783ea082a31dc63b09560a0480047a5a4ee2a6a3d1cae5096d1e8611a84f68f23048c013458d82f2163459a41bb8f2206ea3cfc79f027e050c42d479f90d204e443f479d9226244448b8919181624723cdcddb1e9a3afa3ccccbd21ea37523cac18f08111e4e2d184048f230a9c3e846b9848a08ec6e144358d723a9211fcdd51ca608fc75b439b886a12e41cd83f706a91e3688a91708f13363c1538e008edf150c14e4763899e0d52200c4010bad1d7e2d1840a831306340c480268ebb1244986475994a6280c555894d15251d4e16287228e9f175c3a8837e84ff130413f42c38a620b0a3a6c45b1ebd1d2e2339020829f00740a747498346071a3a0c0411f09173e2e787411b3a0efc6be474187660ed46c245cf8b9e368a39dc71b25ba28a238dc4dd263914ee1a8834f099e102229cc55f0e3614e429d85290bad1c6e542855e8e0f31e4633836518011aee2a092968cab068c7c2462d8ea20cb2302c53f238d1656245862c8b0f18c41a3c5e523250c762f081d123de0d1c18e45238672469c3824173811e074c02b8172892b0074118417382e6143a224c00b2161107e00e83ae881b112c21e84f487f711dc27a43f98016468a1ccc76f054e470a18bc47f20dd0b0e08d83bb0731092e1e48fee841f11bc90c41919f624ce209ac3691d39007e6588ce5054633d200cc01f071200640ea844103ae112400884b70e95)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c14080bb1256294c95d89a0882722d443d88a710c9102e2a090770c1d0e4e249832f0ae61b72167c2470032014c11485bb046a020417282d90026082c1c4840a8453014c11482ef217108a611a9189002608a407184771ec6498c105422980a608d42938013059e175c8c4839305ae104c8e484f90896131c2bb83db088e40f41f98457228646ac7b081f71092003c01486f3075a10dc1144463850229ba22bc013041621440d388590de60b02223c2352312014c2938013059e175c20984f908961fc2209c39305ae014c11a852700260b3c2eb9189087610f423c822d0aee082c42881a710b2104a1c9c23507264724029852700260b3c2eb84f9098e462422584470aed1146005844d9ec2082a223c235048e034c1f983e910921bcc41384378176118a1c9c235048e034c029852700260b3c2eb9189087a11e42bb820b10b221441c9841396460b02205d00310a21b740fa8541002a005c64f897e8453091c41687790b9e3f7c6a48229088e18ec1e18eec859f462426284f908f2082c08482cf26223f72203c83f046e090c66d43eb859a08b21d5c54107550e7e20382370486337a1bbc23504750cc64a389390216257a143c18312da0cb2123c38d00a508ee040852c80eb082c03a85bb026d01d6105918903e9014e02982e505ae004c03a82af05a6192c0f3c10b03330664465828114cd06661438283114501d611a805305ca13dc03a801305ae4a6c66780ff00a20cc40fb8199048e08ec5fb8cdb198a0ce431d4199846a014c17284f700ea004c16b929b199e03fc0289271245a07dc0cc840b108206aa0ccc23500a60b9427b807501fe014419887c304721f8470d40538026079c02982d90f82205c15781990c960ddc140888526be232a1bbc8ad135217245334199850e0a0c43a88a3039202fc0bb82950332186c30b866b0cfa0aa415ec23705790abe8dc87f480a7004c0f382d3046a0b9c27b8075101e020432587c1102e077402881f70f5e154c02982af0cda19ac33486110e4a1c3c0b784510b020ce41238d0e85a74cac14382831161079e0098075253608d416982d9199e044c0749271245a0fac028839f03ce21540c1840b0eb1079e03a8013253608d416982d9199e0fac028839f066207dc08980e924e248b420988550306102c45d87ad06ee079c2d84413846a0144254851b086e1eb21cfc07524e24a6c91682350102004c16c8ccf0226039c07485bb193e175c0c1902d0ad6212445d837705060e7c53a4377959e2bc4539837716050e7e1418a6114da29c420b841285a708d417384f700ea044c07380e924e24a6c916801307d601440fb82d318a60e7c21bc23500a201d4938929b245a004c837814d109e10e422b83b1066218b441087eb017e22ea169c07524e24a6c916823500260fac0fb805105ce13dc08980e701d20b4c1cfc7ad10b6060c2d38763012d0b4e11a8081002601d41f587af03ee014417384f724e24a6c916811320de1134427843905a618b42d3840b1176014c1cf8436908341bc0d28840902f4c3c143828310bd1f063e0930f02724d9a407c0750026082c07f82cb059a21423fac8bd0502296a3e0c287050646da3d7cab91fd50cc63d783311a551ebe11c82471d051eb603a80131176205c09c895d050624aa3acca7505062c221f5c11301d249c411a820b03ea212c45f896f200501d603a804b002608d49059027259610e41f0c10904150d1e4c18981129e042c4a04075846a01d49628235068e012403a929f24f2034c27b80d105ae190c7f687f50872102c1f585f880eb0d1c8f68049015a004c11a807505b20b947f69143101e10e4878876d01aa210c321815502c24c3420588bb07e61d644ae83e115ed1d66009828314ea24ac97e8a6e8eab04e44d24075868e01240ea8013046a13dc9658fed087210ec901884d00ea0b5c06184fb0bf2102c38dc71b16162b3c553810b16111c6e11a82830eb229dc530810b14e917e63a8832e80eb08d41a380492596004c7f68439109a043421d920300ea13dc3b680d505ce1dbc05082d30b4e4c34205838711760e7c5858b090f8225721cfc283073e29da1a3c013046a17e410591610f5a36cc38d81f520061d542dd85b9068d1d562fc8013041645843d682351b661c6c0fa8a59087211142b083478eee11643aa823501a607ac16b82990d720d1c399471b80164a7c7a245f9802608d410591610eaa17e416c82e522be43c43b6884303ea10e4221900309ea16e42cd87770d72219c0b083f315ee0a0c53745f98026082c8b08755046a075c08684f70bf20b9c06180c7034e071c0848f4509f610e422285610ffd17e638d82350102004c8b080fb05ae1ebc45b90f10eda210c21c8445200609143bb876f0ac20b3c01681c702c20f6c1cc85f89177268414189d0916f0084434c2cb10a1219e42686430325216e3f68247074d2166009820b22c21a7c12183a68eab004c34f8755046e436c00d485788763d8a42ac59b1432025a428d003021114ee29d8096889b013422646038792451a122c603048a3082427c04d20de10ec7de8f84909b04340e3484b9f7a110c0844849803608e41d348478aa616d2420c4390c590e9e42088bb06720e9a422c7510655210e3b68a3490833414685833717f920fe9b08dba907b32dc11c8dbc868f0d1c11b883b8542) (ReplayFast.packedGroup 6 0x32623d0cd5d1b9a0a8474447799d3e37341538d5c8eef177c34683088ed7098c3b182328ed30edc41c8efa8ec70b1413147599e023c4c19a8c8a831b00740c691fe8deb1bd44e94025804a30d23aacd691ac20d8464c470786be1c1a38dc5d90aa615f2365c6cb002a1cfa389d16104150fc604386a309f604a41f846f5937a275408589ae8ddb402c41b90110b9d1b7609489708dab240c13146b9906a175a349ca0f145627fc51b8c0b148519fe5158a03145a22ac4c641bb826606ea33cc4a7053119b6085891485930b2414d466b81520d3a325c5bb200519261a880968c7b175c31dc2c9245d06160c381848c3704f451142fd95724502121c59b0bad06162eb8185048505b60ac816d05fa182230bc44312b5183e00e80a90c1d18460c78b2082973ddc0a5460f9f561ee22d4cab90abd169601d8c928aeb15d424e45a199ea376c11e8e588b07004c6738dcd047a393a051c3c1014515ce22f85728b030f442b14573805e32322b3c0a9031e0d52141c28322290abe00982ae8a6b3ffc96b862c89e711ec7b144638ea21eac0e3445790ae08ba157c2af1d39111e009876a886f123c2bb440b99e2339c1998ce887df308c6e783351b990b4e2dd84c509f10b4664f8f46855f004c36a424183ea25b409b41e780260902077c03b1a65004e11a801303ce06b407742a985b2418a115c157229e44120f3c0130a5603ba0b0c1c503fe09f2053c0a71c9103fe1e18c6a81df004c0f38235055e0aa407f808103fe09f407789b324a616cc1158161188e2a3c118843d05ae0b442bb42af8026079c11a808103fe09e40109253249e16cc0b0822b055e483c6238a8f244e10f423782d705b215dc1f987f90ffa14d2157c1fb009249e413c41e78456058400982350c96081415781e70f820fbc07f82d3057a101c2df43ef82c208d46d983ef0eed079e0b081e685a7058432582350102004c16983eb108d079e17282d703ce0b4a1f7c23502c236cc3259203227e10ec22582d705b215843e082d30aa614d2115c07b04550e4e39a8096848b2ae4411422b848a08d40408393055203fc15e82d70bae08ac6678015003a1fea1c9c2350026020412282a901fe18a415e84b50966058400c85d707260fd42bb844b157215041178fbd0f26003400e8f631f0a102a1c9c3f30616025a154c20500250916122823502c249aa122c2350026020425a84b302c2006481282a91b66034c0f581a705ca0b5c1f5913f048a1ddc35c8393081620b41f7846288170fcc1ec8541075d0fbe0ce807910590e4e2d184090bae102c1f742839f6208e20b0c013046a020421b8283040a082494d838d02c20b9416b84f7199e22fa0b0c38d086e004c0b0823501020a0c0098235188e06b41c980ff045e3ef40068f84886f05840d482351085059e2ee858282c30584009823502ce311c0d68013046a0204141820504121da445f42839f5e0804436416782c208d400984b5040a08247d7929b022614ac07380ff101208bc66782c508960b642b088070b69058611a80810026081410481ff10da0e340d6816105ca030c0d382d7018e0fac812879707162134639871b0fde0b020b0c38d046a020400981ff10da0814878876d02ce1ddc14183f302c2190c21b82d9080e16c40c9884c886f004c1c68235010207fc436820502ce1ddc141876d0ede409417383eb04720fcc08686bb07b10a0e3fb8283086e1d540ce4437827e050c47d441388ce11ac3898e18880f11bc2dc8a8e87d711bc55d439f87620bba1c9c47320dd0bbe84c8733221618f4160d0990e660cd488542a9802608de25a8fec835b11b43d14167988e480a0a9cd8b066a307205ec5d70b4a1682029cf9b199d004e029823507d649ac0b383eb00a6004c11a80bd0a5a080c0d68152817b02f41f58053002608d42de82ef0826020417282d90f2e08dc143c44921b102f61f5816700a6004c11a80bd072603fc29681ada4ee179a05ec2a9046a004c02983eb0826423c05e8287035902f611a801300a60fac2098167211e0e7c47e840708ba149c28b91930de21bd47b2869303fa08a416086f307620c2401e80bd195e1bb465642a985de0fac0298013046a104c154828780a6059c032823507120a1a209d27721990fae1c681668727080c02942a981fe014c47e82a885df014c11a908e833321542df416780a606640b38203002608d407f82bd01020bbc0294377821e071a177c629012e44bc8498439087a0fcc40042bd89a20faa0ccc19900a600fc11a929f264508e62d3932082cf08e415e82e505b2059a15ec0130472014c93b8905002608e416982bd046a192c0408053040608a44f242bd846a08e402987a105ca1e92154c39f080e0ccc0d64243898616a211cc19900a6080c3d085bd046a004c16c906301021e5c1728053021e1d0411bc2c10c92187c11c8a96835b20f411b824319b90666088805282cf014c0388013102e192c3e082af02ae066414a85f50cf219cc30886690cfe059c15481ad05790b3e23a82ef0acd0b1e23a893d09e5035632180d484532ae485c405380a608a41bb4247802a1f32114c053002608a42dd84e9048e038c7b1820b0503002c09b4247848e0064029822909c613a42dd82350b7a02042eb82d9002608b417280d3059e46ac7b0800b072621241c482c708161b742ba87ff02e2)) (q (ReplayFast.packedGroup 6 0x21c17182030dba0b847c282d507060444042823506ee03d41c583f302d2313c30c818f0cd6103c2e78a1681eb043c1fa838b07b2313c0b480f4838b0b844a4819309be080c01181c505aa0a6409e41c58326252426f8203038a0b5414c86b2838b064c8ad894909be1b7410182e3046a01dc16a876f0dea1ccc0e280b90c3e2afc4b5892c9293064c26f8041129127860d28faa8dbb064c0fe82570dba09e226fc00f26e111a623484df1bee116c6f946dda4fa4b8a07ac3f301ea20a230cc3e707ca1b721c0c09103d9008e0c988090326008c171838b12d2499a0b7c56f02ae43a2011c19300ca0224020800f0fc649dc10182e300e2135c4b4838f12e64554986832f07020fcc8c085cf1e8e067417082d50ede071c41681710e6629740b7802313c105be0b790851f45008e305936f0c32277c0118adc93c3278455b80b92575297643a87b2843f087c2604a5b9b020a847634331866225823adc01923421d6a4e9cea71516315a47dc8fb19cd067e2368c47107d064e0cf89d30325205640a916094b30a9c0b54193833e064a32cc33318b5064e0c982e30cb225a452c903504ba082c7f282d505c245cc0fa84490279296681a825d0e2520562f6881481e72a2407980f70655295652a8eb4902b205424d8439263122f649688bc949331c41518c58946b0fcc86241938326067e1718c47033d285e45d892d0f6506460c8829a93d301a407c479f923645c20c9c25d04c20b8c0c98faf24e227320c9c2e305aa095c130825d05c208d40c94275a2e61e5c13a867883271e7c1f98192838b219446e88b51156236a0c9c20b12d21964337838f0aee17b41f081f50382005c224819307b2071403b84008f3f05342b186f30dea19641c7829b0bda0cf488587330e2642643cf8d3f252a108457d49e598e20404687479f8f3e20b48e08adf1a85274e13092711f5e0b8c12e89cd92d20f82260c4c104ed26d64da8d64939749c408449c190c221bc431810b10e1103e2078af5082e272a207c40f083a273a4dfc5cd137b3ec435949b59832040465249afa0b221b41c749a98bda187453e499b948e0edc52e498386f63d1a08fca351166047c090884c9303040466148158bda126c2a38a7b04ed07161ec8f47025a2052098c27703860714098497f814a327a07ac18f0d7503c607880f49103220483d418b83160a624bbced706b6340a0a7c00d029d23360e688cc92db121c4eb446989be11a422f8f0487070a643cb829b094e0e0c395496b883610744ea487d90fa31a41da8c7091d73bf4692835b1e4104b609688ea92cb0bb459b496385361cac3cb495f8ba2175435c44cf899e3efa45ccfe118de0da45fe4117822e22e477683371e09256e1ea914092af0e0431649559d32314419a8ea0929f0e2419447459c3a1d1474947518ea2071c31680f1004d014e7de8052929b048c917483b87d220ea4a0c7ed074e0da41b38c6c8fcf0ca41958443237902c63f380b092571d1c2df491d87ca25da485c10118d520561be81c681a3034400a8814920b0d9c63548fb99e20ce45fc48d7887a3d822aec55b0aba115226ac643019d089606780a1044a1352469c00b065d1bee37d81de90ff02fc05d887e91970d5c755438789220e1a36ec6dd038d20ee2eb84930aed064e00a81931e89206e00783ae8fa3206c41d87d0918f329c1508cfe917b33dc1518d0e917722ec6f8466b831e19aa45dcf0105463b1245bc1a7038d1da621c901e8ddb24b46ae45cf8dda173c1e18768915b1dbc09e48a78cc20a223e2c2a1054e389a2dbc5b70f8a0d841b38d7a910b34e470482a51bc121d6009892c90bf132c1a6485b9aba0ecc6b146dd88021b72421cd5f10863a9a42cc4a72435209e2658352826b209c67381351d31209e413836306ca33ca413ceb706ce33ba0dccf830371208616288be837320840dc47f9a5fe209c3fc485792ae213e09c89ca90970b8c04087f290271cac55c44cb8996204a424c76f05320b540404807846a201a36dc6f90db5211e186835307921022400c801007600dc64c466f927a19ba421c2a71b9d21066e882a71ac120e641c8dd6907f35c4278462582f2189241ec763053d20e66b382a71d791ace0dd86b2901f00f440748379992001471248359c5638bc1af8cca904f4bfc91d83c11e71208e1bc916b24cd2086410907919e51b6e36d85d690430d641b08ce6903f17b47fe8a7c8ffb00f43fe48178bae21b448145a5806e1692407c03500723272404c06506fd201e31488be8e531ca413e480199ce00cc6ae47fd806e32c23fccf0507863bf23facdcd054e3a7a3f8c43915c9196622586588fdf359c6eb82a11d191fae0098f468fc3117c3d647b38f661f846f8835f19691f861ab835b19791ece65c8ded06ca380a145c33305151e6e1c687b28b6b16d43cd423f802608fa21ac013086905762ac815c8ddf004c3774765802646722b9c3370ae509be137884a8e7b44a43b242218876088238ac4210e291a9e0ec873c8a8f0764353428980260a22148c01305210a36009828c8593151c16447cd84a2207a3e1c03d220d167e00985048317167c0c547c189d2138c1c6801908a918960e4862483db07440f6467585d619d20bdc1d302f51eb60098ec2893b13ac1c680190d121ac424e47ab9b9a3a741248ce68f4b004c6998d690492) (q (ReplayFast.packedGroup 6 0x302c52240c58aa622ac0e084151329030e06280c903fe08141c68c4701860b64913927d071a1a1416c829b05ca1db40d6902501f60e2c29a878b0826402412184a681870e2c1c68c471f7e06b43428c73021a040c1c58535204a104c07d84af0186443c1cf80c6895f0b9c3b69037094f28d41d68aba818b129c12a8261019207fc10282d5071a0e2c342829b018a1aca0dac1b506c63a52062c38d188e03141a88685053608d407d928b0e661f4428286330cc20a2413387c51a89129e81280c883330e2c0cc440f88ee008a06ac00b1561032e08186b2819303241c6840f0fe2035406582ef9f5e272c10540cb87160354105849b019247ac234810d081e0e34206810309ee03ec35982ef0196212c1d883e50f91103e06a826124e23ebc1c682e313990e8652c811686630e3447c82d3923e249449090391231032606480d504161c4c7d783a101e61a9425740c981aa082c07d80c906623cfc7d78113038622fc0c982d30d650cc606480d5041603ec207862b03260cc2207c0d5041607c432e810d01f60cc40958fb10cf2129c3b782d7109224c439b85cf1052103c0ce43318d66004c198465d8192012c1d080d5041607cc086905d1ec610f408183f30aee175c04086b28193035410580c924e23ebc0898f4507c31b5409b40c9821a08d406a80fb05aa19e40648331a2161acc399803105a5032e07d8aba8193043416a86790192032c05682e301aa0e2c82e8f63087210ec7df865d07c205c41f980830dea256494083308cbb095411a82650d6603ec144865d0cbe1914318910b067a1f4492d86e5110918ae813804b08724b2c084451d9c1e0cdc6fc40c78186031c45b84fb071a03ec54b872b15750e862e9802120650b4e885833d213247044d887bc81ab0b4c8a183a105a63fb421e920b04b601240fb81d5071a043431583d90252040c96580d5109a030c88782d709f624241c5851d0e6e1cec53e451d871a004c3ce86930c5a1fb408b855314722934522851d0a3646ca316ca2d1406042c50940d5a1e21b4c06a462b85a63fb421e843b0872482c12d804903aa04341c583f525963efc426862d06e613ec2e780c3033a2b940098737081f213c3c743a185a6482c804922507420f64086812905ca0b64121886707ce1aea1d0c2d3021a3fb421e843b2416096c024838d07164b2c7df884d205a118c1b985cf05ca067457280130e6e103c5568eb686e70f9c3e4436d95163572169c62b24e20e341d0825d08f201447b083d9001e0dcc27b840d09ea0b4c3f984c707ca0db21d0d2710356038c938929b245a044c7d7862b03ee2b7c1ec8fb107e60e8407382e7102e08e456643a181ce07540f083a115992b7e08980e724e24a6c91685b1159b0d3c04b4959910625640ad89388dff099c736462b95be451c93881d5071a0e2c08986ff00461fc423c897f0c563d841b9875f001e25c42e7819d15ca004c5664ae594464a440b546ffa4e2451c1fa838b0226039c37cc0970a761bfc37c83a512392b7e93881aa95bb0b1433c481781ce08bc2668443089615dc40b48eb8b8a15f2249c493065d1b5607386d48fb31a148a042dd91d61f6416e4acd822604d44bf8f46957f3c1c64883351e311ea67f7830b0f52082a55dc5cf05dd235e14c829b001e235a1ccc3991dce38641508da88827104c7e5472b82521caa55bc0a906a12ab651184dd15ed1cae3e4872b07552a5e2538a969517359c19c8c0e91772a2c45d833910a92a6e2dc8768952f040c395876e847b1a7c00d823d074d1a0e3418704950b2a146858d2b06c63492542ca851e060d9479b4a8586d20d9c77e447f88fe44ba41bca85106e1f149ac4a8b9c1e3ce41518edc95131d8c8cd876a950b36bc6da8361195929f675f8e8f054a35a24a6c0bd129922ce0d488b2875f1aec2c983ae8373004c0dc88be94f74b346484a7598c20d8c62e437198de0dc46334a7386c60d646c842df85be373422f8e9a92eb25d46eb4a1588ea28521bbcc0f06ee315a4dec9bd07b129c6536889c8db31b644894a6d80264acc525441f883e0d4a41ac83506ae0d946664a17834a052250ac40d0ac925ae23a92050ac123165038a3d147e042c50a40e581ba039444948bd92d63ae21a6c89510e6223444f889d118a21720c6c4c71f060d3464f85a7031921566168c8b05463172147c421051d1a2e31c868a907f24b445e810114911eae1e891468a4711742914791890612aa3adc5dd0bb627c2394c0130f55148e01885228dbb268c3ad426f871a20fa0ecc1d90e51070e0e1826e8443076411044cd899a1b720edc1db0f21209600c838d10491f6e00c838d0fb514d6248853490230954408432385e60c8a2c6c5bb10a9106620c858c8a7311bc29c4523890e148a0b9c02b02e518ee2e9863a92d735941528e8a92933d64889490b8026280444f8285149905164858d08804f051c0a28026923702e444a487d923618a236ec2731f791a0e341868c8cd721f47f14377854e308a0e2cbf517e60a9c60441c19b32368a0c9c2c9025621420c7ceaf1aca0ef475c416983e215a207ac21b0047064c10482e30cde0b840c982030dba071408782d501ea021c0118f85070604f207ac193038a043c04280870dba0b8c16a82e11f0a1bd40b481c101ea0f9c41485cf033a2a8457c88ab15f505a60c981c5021e) (ReplayFast.packedGroup 6 0x11b45138391067e25fc3eb8c9f110241cc00680150d6a2ac4357836b083a288c1f983cb0ffd0e463e3859b140610cc35c91cf144a0e44515815b0c46245a236c4170ee510ce17282bb02e205e48168a2681af138c274838d0032149c06b895f01e610c616c881e84ff13143f44227803a0034113827e873b0f143a540c18e2609943f040638f4e24fa003ce910f0a37a400980c11dce1194003862f0b3e4d047658f751aed001e2188ed708da1e146f480c11dce11940318e27002619147b286bf18223b4c33b915706f23b2c731803d097e495c10c8d030006001c7e289d707ee1f9c21983db073a0f8c76d446d81823b9c37b80631c4e099c731826508623b5c12a8628886303043de8ee68183018c71384310182099413390db1cc503060318e270c0e318c02b80c10a5611b43c28de90e723b2c01e846b0026275c24184b68c0f03043c28de900c6389c39c8ecb0b3e18bc7b286450862004c088803f0c0e398c1338c110dca3b4c61d8ed681831e146f480631c4e1ce47658ee50182121c2cf86310bca18bc7b2846b00260ce48fb926123f51ce68f5843188621ce476544318f0a37a4681803500c6389c009847711fa3d8c63190411dc2003402b83c906be3b5c64291150f3e10c473147398e72340a149c0410525018e0ff8ee51d22018c28d8ee70f761f1468181010183030463147c59d2207fc77280630a363b9c3dd851701f61d1c8f580228e8f4bbc069406383fe3b943c28de908be3a440318ecb0026141431885e512ce3b4c39a8ed706ae3b82031c0631dce1eec74888fd18c604043a340638f0a37a40ff8ee51d22004c3e48ed30b0e318c03180050f891f263e486770f7a3b5a3e4c7851bd23a440ff8ee508be004c76585050c6217941ac89671dae1cd476947bb8f7607f463147c59852340a3dec35d1dc11eee03881ff0f0a37a47728e9100264704769925b0c6619843d4c28904ca1c4a3d3c6330cc20a423d1c059066a23222c3c45f24b60cdc2c3478f88be0cdc02c84ae8f170cdc8c947858f0a097412d86f71dcd1e160288ecb0f0a340c8a18ee706c63b823c2c0511d961ce61b28ee08def001468140c18182080c1048de91dca1ce474886f70c72167c8fc8ecb0e8f47ac68140c184123b9474881fd1c4e02141c6811111fa1924765808110da1d1c1998ed312ee1fc40604747802627dc4bb82670c52398a39cc73903fa389a39cce91090e07a422f80130e7212ac28b8649071e224482c92b68e7323f476583331da601943f1927712e625da32ac05f001619547d5472b8406009a387c957116d1a0e75d8c550d063a9237dc3d524a91be602b84ae8dab119437d46d386160c3421c88d28337066c5398d7f06ba35ea0daca7d036a22f21b9c373038d1aee22490d90f4d1a960a38f848b5311bc2eb87470b5119ae29588fe8a4b07a482c42bb842223e206bc5d71f4a035c0f988d484fb0aec7ec4211931a2664292887300f2073413e89870422264c24b899725e20e244c7449781ba140414284968a4b09f44c38211132605644cc85250716263a292d23723061e1213ec52500f6265c4cc866b10e603ac13e81e9131230e44c6466b80f6265c4cc89890c422632108c999131a0fcc108899709521774335899113124a4494685c30aaa1c3c03886690cba48a416c898a8cd7265c4398621131108461f98991071a21cc1c4898f00f608444c34525810226342928997071a142c439898f11f201e40e687390c02183484289888a4b02044cc84fd131a149438087110952177494689888ca3131c328465f879a44ca0a3c1470cbe01040239271253648b40a6804f008e00341e6853a8cbf0104027838d0046009c163c5bd058d051e02082e5028e19762b180268c9323f40114495917e208424a82988c573ddc50b8c7e8b4b203c2d2457589160174062453589220302277c76909dd143e01a81de895f00bc50544a789da008a1f0c3e30ae90e7e12189d4866324042108960862f32043268c0285df188450840e780f219aa064c7cf1d39031e717850f1cd1014e1e9814c804f014c1c680271ed20324063802724e24a6c0e380e7245a014c7b4838d188e192207ac157039217743dd4027818e014c1c680f5004e1fc48c582ee804f014c013814d034a287c063838b029e044c37c83f4804f014c01380f5009a3d8421d80c7253649c40e380ed062e025a013c0c7253649c4029820b03ae0cc491e802702250cc602980c7066211241cf820b253649c47d7922d0b1a04da1cfcf7500a50cc610580c7253649c407a805305ce3ebc91688510b4e28647ba809681eb014c1c680f500a60cc4170814c804f039c0134331818e014c19892712536071c07387df01d2009c7f8812501c6039c1c592710a750cc606392712536071c0748faf07c2082a121c421082a273a0ccca3b095228f2064c46d00461e8a063c053018706a408f40538192030c94d927103fe08141c6805305c63ebc16c8113245a311c0d68963045a039c07483511ffe16fc0cc838d18e603ec23880d709061acc88587d12132016441b80c5a3ba099c453863e80a70324061929b24e208141c689071f5e044c9168c4701ce1dec02988bf03560e3462380ed01d2025c173838d08e21ea454782c90b4e0cc41f98693048603140638a2c8487281450693331311031e0628a391402)))) (q (q (ReplayFast.packedGroup 6 0xd2c3ff881d212607f417d819a903b09547d7434b869649f23ffc2e3071a252c15447778eee3c420c7c18f0ffe358c1da8190902f0a9c75f480f8322201615080068ee730743b98c068fff063c1db83c31d651fa62cd85b124a62cca3dac3c10f691f9e49184a9124106660cc8a228fc3004c03c929d124108ce00982328fbf1f7c514423393ee22441428a288283050411947df816e2742331c1cd20bd076633181d88f9f07248b647c985ae0aea0b4c00d003a05a210fc00d043d117e22f896c874b0e945c14625884a189239ec7691665087e00e821e82d305a439e47c7852a07ba3e2c2e301a51f061bc87e68f7b26dc08589ec8f7714f440e47b98196419a3dac3bf032103b6263838b01da45e408945c18b8216ba3d4c87f12360aea26ac04b09a91e8e0f884c08f3734fc1ae83691a3d1e66232845f1d751e3e296838e8f0b459c89d47779b16065c68a4773832e32223abd157012d1d2e90087a28e8314a41f542f185e2016419a87768e73016424591dc8df329d462c42b7806600b401d8bfc830306041ff82b71e91165617985948d9722e43738c6b06ce300a093c38d053204ac4b18127245917062e088ea8d7701140888b1d1e92435a2d2c6bb0b4a0d841ac835d1dfa349482e8f7507a2367c1538f388cab044432a46bb8b4a0d641ae8efd01c6383a2d2c5a51a360da479045a58b4a4d5232ac65521b116962d28f751b2516962d280e31c09169689082a71e51156e2ea876e89d7044440244c586021692138c2710d950c661728318881f13ac20740cb871a032a112c22501a5114648e83aa889b27ac1c680190b7e156c3ab440386d20e9a118c2d705aa034a0b0c22d046205840a0433b808e06a426a426f871a095c2f68bfa846f17742ed8b0c83df0cec2fa40cb84de095c206879b046e07bc013840310da020407587410195100e0f7834b83fa009a195c3e901e50c963da90b684df09bc85b42a9881e13c2137c2e3055108de17290b683df11d4264826e832303c46c286f9032203c40118d6b01e2361411b8d4308d600f4009819103be18bc2f08f6503de009c10481fd1b4e353c0888cab06b61fc46cb825f1b1a0ccc02e832484bf0de493341ef832203c43a381ef195508de0788d85046e097c1958caa846f11e40788d850322450c655835b09ea131c6cb41ef865636120cfcfb9069503c6060819101e2067c6d440f1818211c47b1800f001a002c8128cab061606441f98a8f188e0d846cb835308060d441be87b8818306440608c1f008a07bc655811100320e3c26f87e322b603c403088b683df030460f88fd0e7236a2060cd6b03de32ac6d391eb1b52146c009807101c6350c01780c083df07bc2628d9683df369c08080130cee36348e081ee832306446d482371956114435d8c1f1ad608dc6558101032236a428b80e300c6350a11bc2371b2e06446d4844d06b23612226c44d2416350a11bc191046e24c42964237889a08dc6a1444d8e9636142268d97204a35ac00986bb183e145c3b9444d832211323b9cda70b0e19dc6c6406980d222dc4d1474b83221be66d483631b450c9624591ef23ba0c920c8c52b0df2350c35d8191183d1be637c914319551be635d8c1f1ad61be411a85170a56369c12e8d430b0e496c6c686330cc204043d446f98d76307c1c6852b1b4e1be46a18d6b0026040402893731b091be635d8c1f0a56369c0ee802b0a2e35ac00980c18b0e03046c646bb8df21aec6c246f991fa36a437c8cab0e730da46d146f9a25e10ec47e8da9008a08241c68c29002a268c6d1835d1b2e3d244f588468d770e3418086bb1b1a019419587e319551aee1018d431b0a08246d385171ad6192e01e845f00263f4483689668aff11748ed8f7912cd0cae1b28da2832335ac6d380130a2e161c0c8832b1b1913161af8da286570e2424d432586de3e0c6ac41ef81c6350a0c8cd4f03220c941958cab03de361433b91eb1b2e11366d4835d1b450cae6a78191064a0cac6d4844d08a30d9c6c2444d8cee0d846cb4325890e015c0178fd10c5e17840388d8d098a0cdc5c08587064a23348e0432b805e353c0c88fd10c5e3d9402b8487065635ac8ee82571ab10cae6a7819108be07bc6c28ab1001a00bc7e8862f1eca121c02b89d704ca433419541ef890e015c0178fd10c5e3d940f786310bca18dc2fb845f067247d403e8c2f0df217742bf436b86f245e2195cd5923ba35aa0c8c0131ad5062e7d881912672062a06bc32b01c613a4897852b041613b47b1800b071a0dac06b8bfa86d713b4120432b8a5613b4325852709d20e341c482e5089a004c15d83f3065601ec2de82d90f3a1e5c09c836b08a2080c8c5816a88a3082c143813c86570cac8348450889b14ac27687390c960e241c684e905a2003493b844c8c97149c0fb852b071a192c3e0824505ca01ec35d474985ca02c239cc38d09da4b12384c5430e651bde1538cf48dcf3bfc64483351e211b967388c41066a39a21c3c6e7070e12da35ac36311951abe0d486228c5318b4515462384b6034a303c0130f3233bc1248eb68bf7018402f8748898b307c3c78d8c8243048450b446d8a86040a219cc050bf50e46388816686d7224417282bb039627dc26b80b106d60e2451487090bba28aa1b5c2e50162224415d81cb01ba0bb426b838f1442149c27484e30852) (ReplayFast.packedGroup 6 0x38c82083b101220f245ef4091812208d4214842515b61b2436186390d5602641a4842d016a143c5b640b5854e095c5c240378556073c11a805d0056103c0118517071a1394293852b006e2d745b28b6706ae2d8405a8b3b04062d5c32587d916bd02d6214857f0a462d7c39a8b58806f0e3428b8429006e2f145e1845b06be2efc05a825f168a040419b8bbd06f21f041f988de84bf116c1018b89006a3f4431786bf15b62f040fe825917321aec5de40b5978a145c1838101016a2d141018b891fa218bc31885e10bca0c7c2558bbd0906097a183c38d08520e2446840378032119c1b2835b006e2f9c5eb83070d2205445ef868f0a8217943c88454860f0ccc19c8bcd0fb22d32155c05d0056073c1558b5d07622f0c1e183b516e62f04092835f177e0c1c011432185c6452a155c3bf16ca0efc1dc8bdf01660ec415543078a4e1142155c35b17ae09645e68125055649545a642ab82021d2c32e425987c61f020e7c25d039d094e199815103f73e8418f41cf80ba00ac5ad8b8717620d945d58477061e2b8202ec26100ba044401340b3877e0f145bd405d8e8e098402e40af86660c7a02ec05d00560e3406981a916de0a9c8a18b8680bb004c130838922f20e340158429084a109c0698a33146224ec1f98a39145e154451b404384b2478400987d504b2032c214842501a60e248bc80b3146500ae214842503f62fc40218b5300562dac8f58bc9176e004c05785170a562fbc19c857f17a60dac02e82590faa1ee451380b38b4e40f202ec02b16d607ec02e8bf0815f07ec5f8802b16d60c9402ecba9155e07ec5f8802b16d62edc00991eb1792010c5a9846b06da14145e9862f06d61a5c04c8bdc805700ac5cb80e304a500ae0fd8bf100ba2f740218b53039e0c1c5d4915717a60aac5e4802b015e02cc8e08bef0a56095c7db42ab80ba2f741838ba922ae2f4c0218b5308d60aaa183c08f039e00ac129cbc906ca2faa015c05d17ba010c5a9802b03f62fc410d90410cee06441d88bd305e601644248aa3023617a202ec35f17d5010e19081fb17e201741838bef04a62f7447e8bc900862e5c01e84eb175202645db868b0d590c865b581fb17e2094c5ee88fd06b62f22183c4912319094e02e81fb17e207564b980a986f2029405484628087017403281fb17e20754021830717ba131c4b983790c220294231405d97a601745cb830717ba07e45db81fb17e210a42138ba30ee22ea4129887c860f07ec5f888fd17920d6c8a18b6a80bb2f4c0fd8bf111fa2f242148427060e2fbc1008ba300ba122c19386a10c72167c5db430797a607ec5f888fd17920ccc18f85e10d1a1f0c0fd8bf111fa2f245f583650f6a19545b542ab86da2eda0fdc1fb08322f7433b83f083f70aac5cb8bd303f60c1c5f78333066e2f2423f8b52860f2f4c0fd82ab172e11cc1838b6b204e2f2419a820716a50c1e5e981fb05562e5c1838b53066a211a183d149106d07ee1838b5303f645241f841fb85562e5c0fd85e10de212120fdc4271f5a0c7c5d181fb17dd0c1e183876d16d610a42138059064217843788bc9204a12165f7848522de2eda423c0e317911976214842700b20cd419042ab85560fc61838bc885570aac0178465108e2dac32e862f07e2077a32ed02517de10a42f091db17a619dc32e4847908e2fbc7f78f690762064449f862f0d7e2a8c424c3c917c9211e12482ab0852496c31785e123b60d845e9867717b90aae1558b52906f0d9c5e447d9a4ee208a155c2ab16d61db61b48bea8d771214214842700ba077c908832685570c1c5e482ab0cbb2f7420cc35d17d50aae088803f05564c9a1f8c013176d0db6009803d0852109c02c833503be4844190434b8852109c3b8430786c62faa155d02517de19dc5e9823504b62e5c5db851b0b0e2d4c813843b0d75063e2e7818f1fde41043df4277839610620f7ca6f125e07bc454827714f2037c15586630c0218348428a56855724bc540801313f60b840a682e30ac6269454185530272064213bc277071229fa13bca6f150207bc4548a570c4224ba0f7c1ef04120e343ec802683df09dc0ce834b03de0b8c17282d913f62694531812714ae004c18341ef86960aac1c6827714fe2a042ee819d0ac62a0c2a9819114de12a470b82a103de295a1a5c14d04d60b942b1810f004d0aae155827715020e3453f84a914dd0aae0ee827715020d2c39582d90a9a295c1558a628697158c395427781d609ac13b42b98bb64112135c26b0082011c0894277833a0d2c15c82770cb90ae607582b9033a0db404281fd10da087c4be85d507e20fd21b6c34b04ee1974075808706da07f471c436da1260e3427b876d05ae0db42c2476da1260e3427b88c506db080c0fe9059037109de17182e50b0a0b64075836d040607f4849905904ee4b0406581b886db0b8c1728585071a1fdc16c80eb02264b043b681f7004e137400985bd1ee637641508e8e86970d2c1c6883706da158c40e819086db0e3451d801315ee0b644239151142a1f641b68111026920de1c6883705ca21240098199042228f407a8a0690930b641c688470fb216f46b38d6909ba0662423c0eb071a1ffc6b38199004e1cac0fe82772582032c3d248378ac6064495080130ac603ac32e872b03fa1acc56e8276903b31dc59247ff8412009a1a5c2e30ac6)) (q (ReplayFast.packedGroup 6 0x7e62148425084e0e2458941cf805616f401584c708ea0b3c27840e789960d42059c09100760d9c073409180560ea40158091178a11bc5e1803b039e0da45e3852b0165073e01d81fb178502465e1803b0056073c0fc8bc708ea097c31a835f177e131c5d582070121097e5e185eb00560f541e58b7304a62f020fcc4d703f1073e01d8bc3039e00ac12f85bd2301097e5d5802b08ea2f0c01d835f177e131c04884ed059d094e1db8aa283f307e401d420784ba2b8a0c3c187035507ee1af8bbe83f32f0c0e7c369178d02ce2de914a807700ac01d8b5501660f5c5ae40b381660f3a08ec537023a1dd2059c02b00762d541ea80b3059e4602059c5bd005500ee01d83b1005602cc2f58aa307962d8a059c0b316ba2d941b18b690c6a073c5ad80b316ba11ac0099340839f00ac0e78b61098e11d45ab8b5b04ba02420e7cb6501660d5c5ae40b380760f44015403b80562d9401d8b670a7216f45b48363016500ee5b2803b16be02a45ae83c1006d02a61d4802a80772d94015803b076e0f045b18b5d0a7a0f8c7d984f2807702a459d8b65005600ec059c3a916b900ee19c803a81532d94015831116ba0d5c5b080a9104500ee2148aef06ae0de45b04037866607ec911402b839e00dc0598b5500562c5c071803a806f00ec12f803b204a00ac82e80e3079207e41038b1f005600dc1298b00806f00dc573802a84a700ac298803b084a109c153835d17262e343bf86771715081e0fc803b20ba0f240599025006e00ac212842716fe2df45bc8b7b0a620d743bf8b770cee2dd20fcc03b20ba0f240598037005610940fc8b3d16fe2de45bd811115b616b41ae86c3040e2dda0fcc03b01c607e40888307007641741e480e3006e00ac2128b8f172a2e4456d85ad06ba1b0c5c682078dc22c740ca842283f300ac1538b3e81673dd401d40718852109c189403b839e00ac01d83b100e22d745e183c3257e2dca038c03b0762073c01583bf01664afc5b2403b80e200dc0fc83f10076094c1b182070859094e0fc83f100e200ec01b825317d100ee0fc803b00560a4c15584190d7e0d2456d8037076a0d8c5f18259085b0d5c5ed43b5806e2fa45ef835904b22f5a155c1f9007600ac3468705054e0aac1da820517cd0ed60fc803706c608145f64349806e2f3417cc36317a10aae01b842d17210a4e01b824d88622dea0fcc071039e00dc015842516ba2f1c5e185ad06ba2efc05081f90dbe108c0ca82f9019e0aac5b941f9806e2f1c5e1835d177e073c5ae8071040e00ac35f8adb1782178401b8bc717860d745df803b16e607e412c8bbc83f310a48ed8bc5054e08145c4403b80e200640e780370056109401d8b5d178e2f0c5a285ad05260d745df80a110461b745de8195049a108c5b986df0bc20c841538b9903f22e22126c425032a068c2118fab0dbe1a5c35f807515b609345e0429380762d145e181cf16ba01c401583c3076a2dcc1498bc0807701c401583f100760efc1dc80b3169a2f7c149d0d90bf60a4a01dc3f100e200dc1a48be9169a00ec5bd825386b22f5c103c1a905f100ee01b8be9005600ec1ac8bd70142208c5e6825317ce0a9c1038b9086930fc401b834906c62d4401b836300e2119c1048bec88cf00fc015803b06c600dc129906b17a10d261a483f088630d8c5bf442d86c62e521a4c03706c62dfc32a8b5082a33e840a84071869201c40134419866a19747d0839c869300dc1a483f102220db21f8c1cf006e0f3e5b4836316c90db65a6836316a10d260e78b5d02222d1203ac0a1013e01d2183c2a700550aae0248ad884bf0ec482e41cf839e0d9c155836d039e0c1c12f836916f5097e015836d01c6097c5804307879e287a155c349039e0aac1b48bd685570db418381cf005619dc1f882ab01c60da41e98b108557109c7f790930bfa2f841558b4a87e31a742f58adb06d22f7a1b6c1cf06d22f0a1a4c361039d0c960098baa864310a421384ac860f0c1c12f81cf06ce2f0a183c3b1228e097c0158f7516210aae89e8bca84bf0da40e7c037039e2f1c0158f7501c62bfa0e7c03701cf0d945f44075974a02645df405d978a0cdc5a2403780ea00dc02e80e7039e2efc10dc36517ad073e02e803700ea039c1ad835f1785039e5ae8b6106ae2d9205ac52b035901d601b805d043601d45bb8b5506be2dea03ac02b00ba00dc0718b17054e2e341af8b90806f131c01b805d005619ac03a80b508f211dc8df8b5b17662e1c5d58bad006a094c1df8bb0816b131c27a84f916b602d45a180e71756086c0718b6f054e2e1a073c38d098e19ac5d983390e9102d61c692770712327a03ac037098e02448df8479002619ac2148425016a28cc1a989a90716005493b8074816b00dc2638091237e11dc23c843d0102004c3358427016a13dc2cd85d701ce0df41c581cf112e2904142843113f9073e1c580810b36175c17283f307ca0fb488a9309103e08cc0a6813c81cf10a42138a3107ca220205ac38d006e131c0488477002610a421383891126288451887d706a225fc0e383f324ee24641f380e7145d024604080130852109c27a84f90a2e1f6c048859b0d720e245184091885210941c48a32806f00dc04884771562003464f83890641024601b802b00ba086c0718b19006e00ac071821b01222ddc1538b8c812300dc015835f0436) (q (ReplayFast.packedGroup 6 0x291a048c0130b4101d61e5918e80d3135c1c68491261a00ec03a8115012e024403491368123060426b803b00ea04540b98e99002612f41028df1012e0244232838d03be18bc35f85170daa16ac248930d0a520f6c1f18ef703463c0404c904b054e35fa0d1c46f1572157c10783b1226a3b120c0c4d7007601d408a81731d32004c25e82051be2025c048846503be18bc322808b013e39a410c826703fe38ba0b9c35d00e904766168dc31c1637546d88d3d197a046c0b9411588e2409c7b480e307520d741b080e7994a32f41538d2881671bdc64c407589ae00ec03a80971ede002c1c48ffe81533c9478d91691b2101d601d9025040a37b403a84d70076409474a801309224c341c6851701221b5405486c4815f11bc3d840a982fe02660d3870e812300bc01c837122fe066a03ac03b204a3bbc2d585ad0e823bd2036c5ad008728b444f8079124900ee29a8379002a2ca41f480e680570fa43e0400180860004015846f092212dc1c680190a5600ec08a85291572115403687930b4614d47ad800b044901b60218001005611bc24884b70a520e3400c81f907d20fcc2d4400180022f34000804301222f4401d902506c62ef2021c001007600ac036804322422ef2021c099000201b45c58bcf016600ec19c807516ea011c5e6865f00860ecc5e54075800201b45e780b3005602bc5e583cb179a158c2de82f880db02cc04c802b00da02a45e28b891fce2f0c5b981151782094c364863900e901b60368be700760d8c1ab8bed06d62f62036c02b1fce02cc08a811d015e2dec1d9806c823b02cc19c809916f22e3c5ef83c110ea2eba08ac02b07960f8c1fa40b3813202cc08a811d0302068c01d803f000200ac5c58bcb022200f41e581fd01120fd45cd805500be2eb430c801300ee099422f41a3800200ac0c08b8b1fce2f345ba8bad04a61b1c2cf418180e200ea08ec001168e2d3401d836d06ae0dac5a44115800200ec5e78071169d02ce000803b005602cc8988071177902ce01d802b22422d12057c3bb154a1c1204cc03b23da00aa038c11100e101d6192925a80e301943f1406d8056109421387050d1a1afc1cb811d022a486c5b8405d802a0064825806d002e011c0d187508087117401883090d1a1afc01d8425084e21d45d78397022a481a01bc02f03bd0006015803700020f2c021809100ba0cd41b6803b005600fc08892770166033a02ec07501522efc021809100e22f1a021c037015200ec02e8043013213ac0578bab174a0d2c0fe8b98815f00dc03a833317b20d5c5f34099815202ba021c0750152010c0e74075800200dc03a809900bb01741998335169d0176054805c813300ac1e591ae80eb00ec0158001079600dc05481110dba02cc03a8099015f07ec5e34099807600ac1e581110dba0604498915d22f20ff41be83ed0bad01d601d80a124da02a4214842700ea2eac0fe8b990ee209545d24075807600ac00083cb02221b740598043806e0ccc03a4001806e02a40008bc106662f8404881d6806f02a4000803b006e2f045d7820117aa0d645f1804301222e9c5f080990d5202ba100c03b006e00040548bc100562f7c1b191a917c5075e5f1836317bd073e5df807186ba2f0a01bc02b079602a401b81cf168a01c434d86ab0bc21bc435085f103ae2f1c5d586e9235e2f120ebc0a9005614f401d8bab00862e9439c809917322efc0eb915d16360ff480141cf8076044493b803f00560f2c29e80cf0fc6137c90e8faa81670b9429c4037806e00ac1e591ac80eb0d8c5f34037805611d403a80b3006e2f6a059c35717d101d61ac836317ae00de015843b079614f401d8fbb1f7e0ffc1be8372800300ec000804b09e600aa000c001005600dc5b983d500e900de01b800115461b0434c8321173207fc1908b9908522f148ed81fd168900de00083b100ea00dc1db8bc280eb000401d80b3023a1b0436186990d560c8403a8b990402073c5a2420186422e640eb803b008e00ac214842700b244f41938bc5090611bc25b83f5071a13ec19d40b380563d2c5dc4037807600ac7a08b72800300041d983bb006e04743608699016500de5bd802b1e962eea000c0010d1a178435f8aa3016500060158425084e00dc5518397072a000408a842f0a5e0c24199833504022cf44ad8b4e840308045be80910499080637d802a806f1b0434c8037016702bc19080b3041200ec5be8b9f039f04448c840b38cba2cf47f3802a806f1b0434c83210cba00dc0598b4f03fe2d02059c0370d821a6419080b303fa2e7a059c321040202445d0836305550246103802a807700ec0488365043602cc0488b7b04b2073c5e6803704122f9a0e7c1cf00560de4032837f20d23e740c18ab907e62c3c2cd855e84b302cc5bd821b039e024401d802b169a09645c887bb17be2a8c36086990cba0d9c5e681d517d1096612f80b316f6086c0e780910c5e178435f865d15462f3412c8bde84bf02442cf8bb08437024414983c107762f7c12f8bcd04362f9c199831f0d4218e401d8307172247e45d8430781220a4c1e083bb17be1eec015421b81220a4c1e083bb17be086c01542ab8cba0c845a6820117390a4e059809100760d945bd425f84b2073a10dc53d07624502103c52b0b7a13ba0fdc33317d902ce05981cf812200ec1ad821a816702cc01583d5039d) (ReplayFast.packedGroup 6 0x17601d8063096a12cc1c68019076223842e788f3003b0fd41c483e5023a15042eb801d002e04a422a84d101f207fc398403b807200bc1b1802f007200ec1b383011a5100ee017803906b214ac1c6801912560d9c01d8a95125900ee1048063005e14ac01d83011a220cd4365403b896a12cc180803b1a3100e62958063005e082425a84b30072017475b8da11e7623cc0348f2f077224b43738301012e00ee29a87c106f2005401d405d807200bc02e83bf06ca24b407880a30246156c25a84b3071a0064294894c81e300bc0318209096a14ac2598ca90336054c05087c106f200ea051c52b071a0a8c4598d0080d30e3400c83cd0249017601c852b00c600bc10484b509660e3400c8ebf032223cc02e83b10766049479a405d925a0d9455f83571a5e017429a8f2a807300bc2958063014624b40998205041212d4259803906ca0d5c04782a7157e3cac4a78379014200ee1f486da80730a9c79d4037896a12cc03183d9258e141c2a4812f071a00641f98a350b4610dc2eb402f80c614ac01c8135007600bc0318039040a01a401b8369196a0a9c68740378a56018c1028069082600e401b802f0412145c6f88145062d01a603180390a56025c479803b005e082415b8037040a12cc1c680190a2e127c2a682ab015e098c25c84cb0ad601a46f88d09028a39a436a893f113a12c431785d90af609a4322870d03f63472034c4b311e60e3400c8063007202bc25c803b005e082415b8037040a145c1b48cb50daa16ac3a0403b807200dc017813300c60814104852b071a006474e8eff18de343404b8101032e00ec172892b05f20aea01dc38d063e03c201cc02f00c6081429580391bea00ec1538f06807700bc2958063040a00e46fa8133041e20ca01cc4b3006e0abc034802f007200ec47982fd069204cc03184b5048a15821a4c38d0032145c2d5855d09721b52107c259041d01a615781ff007623cc0318205041214ac259838d0032145c613928b1b5a01a40578deb09a636ec183c7390c7e19843b242af83fe00ec4798037005e04cc0318205041212d429584b308260abc6f88c27251637dc6d685ad00d237ac384838d0032145c22a9005097236ec2708f990e710abe2958063040a104c0ff803b006e00bc9a0862f1eca23cc0998063040a082425a84b30e660a9c7808c711c6a0d7477a80690a863bb480287391cdd0a361c68741018f0b943e2403b805e018c10287f50076018c0178133040a03bc2958e9d1b9a00dc1c685170b560b9436a817f097e393a01dc133041e1e8201bc02f00c60814295838d046a004c39482af03d604cc3bc86050f4100be03182050a560e3401b802f046a004c39482af060e357201bc063040a14ac6f88d351bea0da41808cb4805f018c10282090a560e3400c8517071200bc0ff8fe71256104c01d8e9d18de38cc01b86330cc222cc0634125824a0472063cd0d012e04047c186ff051900ee20983012376077c317864500763e0c04b403b871a098c01d8369117201b4687403b9d32031c684402f8a56018c1c482091aba304c6c1802f08ca066c01d81df1f0635e43178d531eca1ce40ff8d4686030e34459425586b23742125c02f0e5907161c492a6823b11441d589710ebe0f94200408f998232a41538d2e80c73da4104852b071a00641028f6f204a092c1d48f3f1256018c0e2811d060203c418f8255071a03c418f808f06be0da417bce07054e3652078c263117e227c21084150576061c44c408f85ee03c42da811b032e0da41af8f2b0cee3c6402c831f1d0e023c219431f87123e0a180c52b04123da41028f6f204a092c1d48063038a0474294800f1e7e12d42598301063e34ba19dcca319760a9c691431f8a563dbc0079025040a12d42598517060203c42da8cf51986119418bc7a726810c0618b82a70f4a0c020e2c1c50c9a0da4641411d80c614a48128f690412081479f83a9096a14ac259811d01e21e9418f8d330202324a18fc30102020da46b44301871a006428b8ca90b5a1b5415184b9063e326a08ec0630a5214ac1d48f6f001e40947b48209040a092c180811d0b6a0c9419d8d2f19ea01a42328d1726821e6c31781ff1eca335439c8ce30c3a44543cf433b82020da475f43259302376a08ec2a7023a0c5e3b7861e823b04041b48dd880c740947b48209040a0ea41258f6f062e0c94295820504960ea47b7833b204a082418b8f690a2e0d2408e8d3d1b42018c652411d8a560e24102860704123cfc08e8f3b1a523cc47098f1306c20bdc08d846526820164792862f1f063014740411d8a56081410482a7197a3844705836105ee380c7c181ff02390d262ab8eb886773da4180852b00d2384479d8327854e3682192cd3f136a0a9c190ccbd020237520a4c9e10291017e02f88b6863f150c22a43139bfa37d419a8c30862314a41ea82fc860f027c90742f984c60aae29584b308de04d404b88f315724012149cd7f1b060da464e425f904e025a12cc2d9228909561af83691e39094e23d83d10ac909361c680190d6108967478dd9054235a2000c00112c9086e000907e840f00042994201800219d20fdc001225907e6000862681fb000407e41d780021baa0e7c0010c2906fe00081be834700042f741819ad20f0475b40ef830203bc6e64181807a00e46ae41738e461aca08ac99b10b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3f78039871a00e20bac38d025205d445f80270186062437780398072101c1f54189917e043442c849f0416205421a8013117e111c0c484dd0449062607d8573051644846e64175825208d40a4c027071a0b1a094c235005d043e026865e82070104044801700820522068c0b901760aea060d1f3044e076a043c0ab10ad00be0438129005e0534849820302ea04441c581b90b1a16142db81350b7e043c04090910ec22adc1f64087805e05d409490930ac60534101838b022206e42c2819105264a8418186f2805f04a401782e703fa05d41c58111021e0fcc06080870b02025a043c1fd025200bc173838b021e0fcc04380c1871a3e0c17d860f152e08e41a74087825200bc1739037021e0fcc088808703b2080c0ba80971ec610e421e8577020603042eb808101a208941b489e281830fcc0878087025200bc17380851ec611040c481c7048e10f40818111071607640fe820302ea08241c685d3136621b445f82bb03321a4c09c83990d660cf4060851b255900be043812903b207f41018175010a082407d83f305b20e2c088810f20d219e40e285b1244a40242df886d10be0af42c688bf05761e7409c87d10d66426401780c10aea4d4a0e2c4f3079616e404b860f069e0d4422787948253044410181750716043c0e2826b2126061c17282d70ac606e446285cf11c204a40408970838b043c042808721aa0fcc3158647030e114c1a18319146906661c682d282eb021c1c684f705ca07643f888fd0196103410481fd24fa16f41c5811102ea07143f9907b0aee0f9416e8f4707e6173c009819883b3043c7c241c5871a13dc2cd80cb0716043c0e283f303fa49f40ba861921cd07161c684f70b361fc4065840d03fa15dc93e81750bad065e2b180bc82a706940e341258392072c4e04123888610ec09240e7a4a60492008c01108e23d8c00680e3204a04940ff848d003a26bc073826312062a3a073d0250022038c2388125091a07fc00e89af1ec60034221822f117e039c24783a90ffe003c897830f0c7a048c48582330732442c26c87e11135048e238830f1ec6003c092848d091e0ea431e80e30d65039e1d48471024a0b8c222812308e23d8c0068011024a123c3ff81ff0b62175c2ce800f0c76110c1a982e501c644bc18790251366076445f82bb003a0e3c1c380d901ce08cc88587e11132217444684170c49039e008847101c60c3c81280e70eaa065c6b94123a44a00462958011188e25ea008c4711ec600440918743016a139c24787f2824714ac34240e781ce0f447f740e799ea3da464c82a701c632c2068c2032262007e67a801f196203441538c9881a3048c8f3409d8096044404e404b809613cc013809d809603448d080cf1346027404d86cd20b9034682e804b07e60b8406840998132105c1cf409984862c1a047c08f204e10e498683a900e20262047c08f01c623f4820815304160fcc615408f9eea071407380e30752023c79a8e0d054e366a047c5fd07a6039c07183a9011e0ea407180e703f617f41e9867706be0bdc79541fb838a039c07183a91c223cec79785fd07a60c9a0e2c3e307921b4a073c0e721260fcc0e240e78752038c073905d0bfa0c2c21c830d00160cbc1f1823f143e19dc0fd83610f1108fe691867706c23c7a073c0e7204e10e41d4930d0133026401384d4841f074484b41fb81c60cea073c3a901c60f4c10780e706c207ec33b8d91054e3c92107c35d06d2083c11f82a70cee32e211fc6771a3d083e33b8ca083f719dc70141c5a25e10e48a9415388e21244092414584ba42349a3881a825f09849384125803a12da08ec01d166503c60a68190817b15640c840af85b20fcc079881f17f502ae09f8143120102a698680988147007406b852d052e1132034c5db00d21c442e0857d0e4e172c1d140698bb61c04392852080c70ba40bb81f880c3004c080876680bf0074105405d8bc601da01cc38d0d6e1ffa01bc9a300c2017a017cc9323aa3502015c6f315422b2414a8006803b018c02e852b003a004c09a401d80ba0074031852b005600e409a402b803a017401b802f00c60814104852b09660e3400c81350556025c4798263015e132c0158741076213141c682e5057601a43bb8773066a24b40588cc080d30d8c1b3834919790176146801c8077096490c403991e60bf201bc311003b0814295838d003a004c01b8607047e375475c921f0a8900de259852b096a081400e80370a5200e40098235071a006401d86b303d6156c05e922e80770e346d94039802616d415382a30f4a1edc7478249003d00de00e80130a5600bc102803a803b14ac1048063040a00bc00e80390076104c1c48037062a0d8c9458e1918620c4c7c183bf0062371c184868d1eca1ce40ff8db480770d8c6ec40378a56018c1c4802f040a12d42598363251600dc6fe4039803a018c10284b50a5612cc1c4928b007237e401bc037065100e62958063071208149458f831b860824616851703fe37541838db0803b00bc02e8505007224b401d836306b218bc35f8f6500c6082425a84b3003a0f641fa838907b602a47c1803701561d644aa86e5058607fc71f8c810e723c3a01bc3e91ffe005436d401d805e017401c892d00760d8c2958063041212cc00e8037038a1d6415186f9066a3b3200ec38d003212cc25a85290039) (ReplayFast.packedGroup 6 0x18a413c87e080db384c1b18e1880d303b444e4061925a00e4490810d1245010e00e81ad013e081420987ff0d0a07fc104849f00da02040348db30052010c6388c27035e292448590c10181010e02181af1bee38d44f28d0f00c200e444841af93b6154c01c892280d31ccc7d885cf07b20674511804b00d101b674f8e991d3a01b46254199855213da0c4c00b0f45060e0e88594810b004c1084037810a00da0bac03d049503c61c680f082e308d424a416f8a820eba0b6c01312e9052630c87ca80d3158c010806900f2052475e820918ad05260098039147d01a647388e9112a239401c84db00d1051e0698cf2804f009c105838f223225a42f681f4804f0e343378026828b11ec861411189b20ae2027c11122b5011e014804f008e04d402780230052013c023800d07120b42099cdcd18460ce46eb4127907a112c3b5404d961623741428a768053049c009804d0082013c0238029001e003400582d505323f9c09980230a56095c137851700be0e24234881503ea327c24182dd0f66077c31986310cc2179414884ab074e040438388548267049c170814d1fce0ec400782d505320b8c0a3804d0082013c0238029001a002c099826300b6104c10683f3012e45c413280f302da1bd44ac812502920e3c1be882902e2051446e88c30842128a0a2c14501723e4c19841498026077c319866102920a220b6c265012e214c0ff87ed150a1a7c1d3851b15e50526009883e828b0c84616412f82ae03f2093c04d0082002c093805f003a1efc03d8240824f049c0a38081001e00340058bfb01ee17b42d987fb0656071c165881e8253227c4928a2d149a0bbc5274127828e02040268041009e011c006800b0f6e3f9c09381ad041607d44b78136824f08cc0898013012e049c091853506a61b2c2d887e1121603b6076885c824f1c4c45d84030fd9044e0098a70820b0b5417186f481e31434285859281d30f641f281448073004c2d5803901e203a4507889d02ae421453686090c1619c436786690226290c1f9804b0209044e2b892d12222149451b41058ac628f4075813f05ae48a450e40f18072004c2ec855301da073403c81bd02de28241f98a070b8609ec254936f141a135c02d40ed8026223408588ab0f92223a075c58501e103a61c68013113a01e407482bb02720e2451b80d10842037c08240e98b56004c1c6889d00f2073402d8389240a25ac51b82d701be05b4507829b143a290c14a83f30096001a06cc0d900260b5c31440d980260e3444882bb039628ac51685d913b6245c09c917d00b628944b583f301e103162bb84c280b700743df4021804200e412d80210072080c1c58faf00b500e60108203018a052401c40c5a3d21caa01cc02104060e347d7838b0072031401082030226036407182e505b204d400989170576284c0e48177140628ac065c295040103160108203040a038c06289410042080c08980e90716060c2dc8026818b0084071813501021ebc395405b85c60e3401cc72b10263faa010c0c500b604a4010802f89520432010c021005e04a402d80c505c20b5401c89b9138e13642c783c713be032c1c589d88197163c2ed84ff21960fcc4f34039804200bc094805b01960b8401c82d50bb6072409c80eb1032136421082bf00420b8c1c68da1081e19240768969025e1d7a075c1390392176c26c828e818b032c02d8129005e008417082e3071a0b5401c86f5027203142a981910cde13642108da0818b2aa43f28ad080b7008402d82d5024d016e01082d5025200bc17082e300b61d6c4f889bb1392275425487c680b700840658129005e0b8417181c90272016c5558ac50bba12a40d98abd00722cc419e4039828e1a9409081d901d600e202dc02f0392008416a80cb02520b8c02d8aed15a61774254871680b700bc09c802105c20a540bb815705d6072407d87cf040e182406c86710cfa1a9415882b50c9e356c244805b0189049e09380eb0cf104a6017812900420b8c1c682e113de0b545758b391586055609c81570ade0a5471887ce82530084170802105aa00bc1c681290842055456089a715d1055609c81c902aa22ac54c41558b1e0ab480941298f7a2712017c02105c60e3401782d5068d00be017802105c6032c17082d5025212a42884129825226144a2856f02aa0e443404155928a15bc2ee81550ce21c342b6857d12f20fcc452415592a6251414a890f0c9e08344998787224e162c92881e912f20554105927d07e6403c3518127029a0e92094c10d121a250c4a88421052a25240d7410d89b2176c2a981291f52147c2e2810c8253154c2e585c7150e1c6a086cfd50b5d00be01082e3071a25744b082e105aa240419889470b1e06bc38f867d127205dc8684021805e0084065c38d0ffe027e203873c809749cc9504021804249c47d78039804e082c0848a9b10a100860618111071600841c680fb00960524013820b0a9a07a424d8039122e28a45018a2b0ade44147c58f6a8073116439b816b0d3e1fb49a086330cc20a44144851b04ca16943e984cf0501008611a8039093e04a410581750386044c04f872f004e032c01085b31572400c2bb40cb846a05d401c8129093e082c0e180270226027c39783f31572204201cc175019600e41048111220100e60ba80cb004e043401c9100821b030c013810d10b2)) (q (ReplayFast.packedGroup 6 0xb8c59340238b56003c40e8563029a1fdc0c8401f85c200e2007c00f05c228ea007c013046a0b9463284f705ca20742b18ebe801b0034032800f00ce132416b822c801f01ac00682e500ca4624011801f08ee0e3400c827f001e019c47e805f005604da035c09d003f003c035800d05ca0194011838d09ae149c00f81a9019a07ac3b7401f80460034033806505ca4624902800f00d602ac85c80b500de007416f838d0a2e160c0b680910ffa1bcc1d883090d1e1794215855311ba02ec00f40b5801a0b940329205231242e4055806b00ce008c172806f13b628b474f8ddb125a106c75c406f803a02d441c8779066601bc42140b5871a43640fa805e81570194011838d07f200aa037c389065901ae032800d05ca4624033802300d60e3408181a50212017a035c023001a0b5c07882e500ca019c06c9205231242e4040801d071a01ac0c281ab021249ac02f406b8102174441d813c801f00341728065240a4624011838d003211e4028918b00c23d8427c827f049a42e400784c70bae40f407483ad05ae173c3f588c480cf019c011838d17f5019e1c48022805700ac011801500ca002c846805f03e2433400682e52312481485c8527156204240c2805f00ce01ac877806f002e0a74172801d0aee0fcc1f2810d031e035a032c2e1001900ae00682e100460e3408180d500ca005400b8203001a0b9400e9205053a0e240c38c9f12d628d41d6818f0fd6186a006c00d0056011c011838d071201ec05a402b804601ec01183890a4e0e34015846d0b261dba015c023001a02ac12e802b11fa0454558402b801a008c1c680190a4e02ac130825d003a0e2401583f3036213b411483b1048a1a24801805f24ee327c3598733027a2972055c02b07e6008c1c4800d09da149c114838d0ba202ac047884507b210040b740ab8ba2008c293802b001a007405580e303ee091424e40ab8ba200ac1f98023001a13b42938229046a00741c6851709ae02ac0fe910b2132020c19e86b30b0e098430f81050202256446d886511ba4dbc97c40ab8046149c00e849d00be23f4122402b801a00ac01184ed059e149c820838d003200742e785410d1202ac1fa83e307c207f406240ab81561bcc0c8402b80460e24011800d09da0b3c2939041003a0e345fd81ef04ae0b5412e82610f2e00ac40180eb0fa204f40fe826703aa20d471181c1054a352a006c0ff0b7a003207fc023071a006403d918901fe11dc02888fd156209fc08ac28100bd03fe17380230a4e462403d8389045203fc00980d9009604540a4847909f20fcc30b4149803a017c0fa819300ce01ac0868802822b46241148023003a0e34101828709be499c45640ff80460e34902838905ce06340698f4681af231411e802a818b1fe408b816b078a0f0c596811701fe05aa013c2e50299008e011843b033211d40064023818a008c47e825d00223d8c00582e3004d03160d984f7001b0314253802105ca034c00c85bb01ae10343f8838f01f21fcc2bb83f3029a003207cc081130500361fa838f081a0b642dd87f310760f9440f85cf033a07bc3d4800d01da288c51e84971129035e06b831b09c613a435c83f4818b410406b83f305c60fec20687f1018902d62248f85186e03e2018c0650925003611a80d3002602d46789041001a339c081845d100232646778f470782075493b840b190a327c18483f707120dec1be868d0ca2052435f8cf517fe33b2006c013046a034c8208ce717f200c405a88fb19e233bc7a381d519d200341c7865106de33d48ed83bf02a100360ea8ce919ce00c4678845d0a4e0e247c18c9f12fe335c006808b0292074c0a58ced022a326408d82f0803f004c1f981bb0712007c0098f470fae327c4bf8247038d06ee1d88013046a02d4678838f06de007c7a38ce70f82131c67484f508f232c43e1868d0bc247bc8ed8cc703fa2fe200fc3a901c6007a0cbc5ab032d06e60d68fbf026903ae12e86b28097012c07541b5836a196462f41b5866a0ce476741b38b7a25aa0d6c3050d6a2c52078c0f10f2d05c60698c9882c3034c67740f1853203c433c41538a36004c076411d81da044c2548232821b054c22440ed81da0b9415d8a0d05b224845258155143503b65268a0d1242292c455810b2591039e0e580b902210336359896b0449030630992f8814f0ea482085b0813f04743b4848f091a1d82036c78d0c3901a645c8c03120a3222030c061003a450c296406181c6450c1c6808100924c9c0f591ed0d5e3d8421e829d0369010e00e809f0ffe06b434281ff040a048c104804305ca1fa491285bf071e00444d780d30b3a025c09a829b06f20d4c1198c370581010e0218013003a027c3ff8685040a01846d9823105361aca030c01d00c2010c009809f0ffe06b40ff8205024622fc0b880a703761e94034806d05ae42ac116406d899a0534224882880d30074342812302c20b5c1668ad702990186021801d035a08140918471204a199c45f8161059a039a021c01d013e1ffc1028209008611c47b4902501ce04a416486b3221601a40d7880f0649010e0308043003a027c3ff81ad0d0a0814104849f025201b455a804b0aa626f444e89231eae01e4066406d945604345144061808600740ff8209013e1ffc09481af010206b41028123093e29ec034806d00c20ec407582d702c2) (q (ReplayFast.packedGroup 6 0xd8c29a81c125160a9c0cd40a1813e058414c87328137034c16a80cf0136091c321409b819e026c069825b02fe05c40de804f0142027c05190230bda02ba050c04f013a047c0ba80a10136022c069825b046a05fc056800d0826077c31786450c8619e402d81c3022205a40e285d50ba6152a088c1c7024a04420e3c1d3050a26b40e389ab021626720e9c0bf01ae075408580d88223074c0ea8111021e04e40cd41d5828a13641cc41d3850a071c0888a5f1522172449b41c7842a1f420e2c00d043e1a9c0ff848083870fcc00785cf07ce190a0dec0cf01420274069825b001a4a2a0ddce970b9a45a207ecdcd001a37642308dcf07de0e74152868d1b96060c297829c8043008407e402b804200aa0dcc02113d106de01090b28207008408141138042044a094c021025106d60108592824b008409241b3804249aa0d8c0210461067e01086ae803300640cf41ab804236ca0d2c0210699039601080e48333008448541938042137a0c7c02107f1063600c8566830f0084416418580422fea0bfc02102fd05de01081ea82e300844d1416f80421e020b6c02124ed058601091a082bb008486c40cf8042033a069c02101a5056601088a2811300840444151804222520a7c021113d052e010885c8293008444e4147804222320a2c021119d04fe0108862826f0084445412f8042228208ec0211161045601088e2821f0084438410d80422372084c021115d041e0108860820b008443740ff8042230207cc02111ed03a6010887881b3008443b40d78042221a063c02111e902fe0108888817b008447740b9804223c205ac69f016305ac1508098815f00841c740a384161da40fa40198042006203ad131001a00dc04b80a3015e24f42e98075004249dc92e837b156e1022057c037001a44c404b800d013e14b405780b103fa4162058c021001a027c3c740af806e01d4006809f2262080c010880700da098c0574037806e30a2051c02124ee0b94435802103fa01d4006809f226249dc10180a307ea025c05891170a5a1e0c47688268163027c1718853016102be09a811d1509028e006809f2262008410180a305c602bc04b80b1826a2a140898807009a12a407640758042137c1e587dd00ea0f9489880b105ca166c2eb80a905c6456c07c838e81630f2c2b1406180c60182054c2e3001a02c404f823b0152019409a40b1801a00744f585be81530e340634099836a3b1c760833718b1019600e800d13d6028c8a885be80c7019400e800d009a14b42858507016a02a41d48f7500c603c43594063813a00341c6804d05ae0b5403180b1079233bc88a8098816b0074006852d0a0e142c07180a9801a01340dc4065803a003429682e50a2e2094006838d009a11f4171814d0162034c0438c9880c701340a68087193235a41b48d6480c30184007804d161215540318b0b0ac602a403289d1028600840cb88d91b661f7c67a4065815228a403080630ac62c2c584800f0aaa0034026895d00ca06940d4814f1d7216d40f38411021e26cc2048b0281530b8405e89d080c70b8c17289d100c2003c02680210162034c20e8cee80c3018458180b500c60b94585804d09ee1cec20a8eb680c7018405a8a29160601344e88021082e02fc0b0406181d2018c58582e513a202e41f98afd12ba05640e68061036e4a02031c3f315fa16ac0318b090bb20b5c1708acf0e76163c2a98a871ee1018e4e880bd01b1018602681070c021b4406b8063159d01260108622803f02a439b400780421f34024825b0102018400981f7004247b413c81130aa6034c16b88d7000e1b6400f804c8093096c04081f71fd210ec0308021009209e4962890a80930124010843e81fb242c2a9811281f7003429640eb87a2051205ec0fb01d502d605e8b03016a2c2401088d90bb2154c05c827681f7008405c88d881d703ac0bb82d5159d03ae075800f05aa0b8c5678b0b02ba2a9a075c3f315fa25740ac928081b30364074c02111b103660ca85ab009a03ec3ef84f70e76051a06bc3f315fa44544ae83df161100c62eb83e90061035616485be819b2a241318223233d0136010804c818b0fcc0f740bd85c62c2a05ac2e113a101360268085803a00343df404d816a004c02682d505b20b5c33f404d816a013400980d5010a07240628a1315a22b3c54988c3101a202c56382e30bba15bc05e84ff05d6055c981837515920fcc56540c581aa02140e480d705c60314066888302ae2aa45538aab0bba0d041f98aa081af004c4488a2b0b92280a06ac01305ca0b843144085820a021205ac0131386245c16a80b4819b04e407e404d8026013448b82331406055c82c81e9112207340768a2b0bba15bc88293030ce6288c38580af0e7628b44ed862d05fe0b5c2108084809b013410e82e10bda083405a82e3020a031409c80cd155204bc56840cd827202f438a80b908424d1456740bd9556172456940b585660b8c418404d816a0b8c02640b5938616ac17080bd05aa04e405a80c501fa055c5298285154d031645a88db1186042c46e40bd90f6274414289a0816b2b3c461828514c102ae0618c3704bd024604e873680df1cec2548c5280d7380c70883611979019e17a838080cb04fc05e402b85aa379a011cd691aca0d8c6ae400f804603b400789dd0042239405b8013029a1fdc0b840238046) (ReplayFast.packedGroup 6 0x4027806d09ba031c05480bb00a233d465882a707a63262036c0130aa6017a017c06b00da01ec00a80ed009a00bc094407b949e248c03bc039009901b600a806b001a002407680010152014400883d300de20e2035c06b001a4024021806d00ee01ec06a86b280f7005406a802280ef01ac006900905ca16fc03683f30b32165c069805107b2107c04b406d85ca0f4c055406b801a16c2032c3671931007e00f8065040a1aca032c01f040a005400f80430d0a000400680498ec60a6a00fc01f0d661de441c833906660ddc421880903261dba00fc203001a002400f88fb06d2295200fc20300923fb421c801e80c70034004405f80be0034559800880bf027467a8eb9001a0da4004405d80ba2ae202dc05b002a23f48a48e111c1e054c04e826303fa424c1e480af00d64164036405b985a0134008808f0a39015e1be81b4806b0034061802d9eea04d2004c0091eea04d40618009806a018c00486031d61002602d8c5500c6081475d808f1d4a0cdc17981f71c42121c02b81d10f563afc22d8d69005a2ed408d8531077a1e141ee805f041e177c00481ed0a061bc4364874d0f162ffc2bc85910435017e03187ab1d7e14c402d8c551ad2017c0b28163040a3aec0478ea5066e07dc710805708b601440168bb5011601942f986f100fa1d343c5857900ee023404a8cf304a2395a03bc0db066e121c02b81d1034606fc37e865b153e1df419182131fb10196298845b0bc21afc0c186e317fe12e41a2836f07ee0d54755405f80b6315403182051d76023c752833705e607dc710805703a21eac75f845b1ad200b48cb85f30bc21afc371913d06de017c03f808b00ca3ac429883bd17fe060c18e839b1d55019603187ab010d017e08d811900bd018e6ec8d69054e08940758ebe80bf3a3c7d88eb080b708246b482031bb2017c34a863901260a9c1128ebf0a7e016a02fc16d1d7635a402f8e9d030206b491188231d49017e6b482031bb244c440b405b846a064c0d98821053d00d60008134803b026c0a84015800201ec00e805b001a03ec2838015006a038c02f816d0ef5017e131820b10d209c201ac085015100560068091026a00340718015117e00d4032814f00be249201ac0e3001a005445f809100c6052c1d48149028e154c08588ab1cb2376c75f8cf5006a1c72031c0e3001a005445f80910752017c49189130aa6042c67a891505ae034202fc01d01c60e24056800d002a22fc072809100c603ec33186010bfe1834329807703d2017c54e909307e643ea056c09100c60e2400680ad01c6005445f89f9026e244406f86630c02183484289f2815b0244054c00d0269005600e80e301f6179c00a816d02bd0056005801508ad029605281b8814725043e0809680ef13f403b826c813706541d8814b039205240d281470152055c2b780ed0bba4c0a048c01d012102661d88196808301040db4017802e0622048c00d0475016e00689ea80b303c41c1404f846a314a01bc263006e033201fc475007500de33c82730f2d006608b8099054a05aa003d29d0295000e07c80ff000e043c00180c70dae1af41c481150032158c03d811d000241d483980b9067e003407c805b03163d1c0b780e3143e378a00cc10d25860fcc05e40038e3215bc0018166800f19ec07f80f9021e055c2fa8007018202fa003c2d7052a0512001c4a902190006001800105ca069c0d4800d03620b84003818f02ee0204917805b1852010c105801903e6008c2b183f3015e17e440f4023867a054c1cc4019802603b40cc81f509b21da41cc40038032018c0018019013a00040068037003e142429640198006027400082e5034e003401b803f012201642b1893d0ed2008c1d88fbb00320dbc8df82e10e76013a048c73706f202ba02cc0010352027447082e500b20f64048873b05b6096c0b94091801a021e7d88a7c80b3003459586f31d7d013e3418e9c807f003404e81ac804724f47df400380020b840214001813a00fc08f80d304b6003404382250002013c069825b0046021c02c8003041605c40fa873f0872111424c87610ac1021e069825b0046013c000820b007e047c0b081710136000c60b4059823e034c12d803f0d65008e069825b007e0004027820b02fe20540484001823e034c12d803f009e05c4006809f0002016404389d3054e008a043c535035901666ec8dcd07de14d412a4001807e034c12d800d013e104c0ff811f01de013c11a817f02c205c405680011bb236dc6998ddb1b5612fc07e913707e6021a000c09f001a077c31786bf00b2357474f8001226e44e41ed81ba80b32384496400183be18dc2fb862f1eca178474e8e4f1aba3a4c70e8c4b0e8a12fc179805922ee3eb460891fb02b605ec0b2800081431bb469940938f324d02001c26502fe17b4069825b014200fc08f87a100060d8c6ea4003815a05fc069823504b6047c01f80a10f420d8c72982df01de077c317864506c612fc10c82170006025404982e91aca314439084af02ca058c0fc40a1823e034c12d803f046a058404d829d1f62486c22585cd1f7e1de449682548137034c11a8161001a3a746ec892d2436032201fc0d305c6027408f80d304b605fc0b0809b007e0b5414c80a10416013440a80b48143058406982d50532003404d803f013a047c12d8171013e028402683990582)))) (q (q (ReplayFast.packedGroup 6 0x98c3b18015041609c43cb401583fa01040178487003e011401f86b3001a02741318753002a046c01a803300be05b40c9808900d2015402580671f062102013c00d005500961b08056803b0d9c012400f85aa0b8c0018563050a003a001c027030e000c0a18098801f0074007403785aa00da02dc265011d0016002805a80d70014099406984ca049a011c2650281005e00b802280cb087c01140618262008a02ec4c100450166132805880af00144424053800a187a028c2210045013e079802280974164011404984ca0212023c5470045010e13c8022808300146eb403f800a34ca01ac005196100be0028daa802b374c002c021006a0004006802f03ba005404f8004802b0054006802f14b601041b3803e808300bc9a6403f805e231a018c00d00ba094a00ac49f006a01fc006800103ba00541058021012e1cd4018804c806b0084006809d075207740178005806a0e640c882a3000a326a018c02f002a02c2017c03101d600c400881dd002a082c009827505b20b5416b802f009500c60108001006200fc015809f007e00540ee803d8126082a018c001006100ae02680610012002c01540318062001c006804d0269001e0098007003d00c6018800d007a0134004804f00c900f6018800d007a0ce4542403d802a01a2018c1dd0ef201340098031000f07fc046829b058a0b5416c8405000d00c60ee8779009a00540188713059204ac195874e80630e8400ac021002a44c400a88fd03ba00c41cc803503220a8c01e8001193500f61518004806b0a9c40240318002005402288fd03ba0c34897802f087a012200ac00103fa005400981dd01520134014800b012a00e4043402982da0034171893d0ef641640c240158062040c0b6800d03ba1acc209873307320134104803d027a0cf400a851b0f5a099401440318326486c0818193002607743b7829905aa0204027801f137e0282014c0711012098c4818030804f000c06b80d9021603a2011c02305aa009c0098910804f008c16a8013015627dc02089fe804700a4011800b126e24d40858926804700a4011800b1522009c17089ad02aa297a011c029004601f42ec803500e5008e01480230212004c4ff82e101ce26aa011c4d90045010609b862113e500d61708553021604bc4ce81cd02720d048be8588804700a401182e1021604bc073899c804700d40f785db07e6004c09b802313ee27f425480791f2d00d6014858f002615442ed85af13ee1c9c38187250e2212a43434029805205640e58a69001629ac03d85dd125204e42a98a5122fa04ec0628a648053267c170801313e9009e0098a00804704dc0e68910804300840148042800f02ac0458039000d008601a80290046004c7f380410042022c028804d020600e4389802700a6045a011c03500523f9c0d580410102004c860815d009a025401c81af00460244070402980a200d4014865f00ae0b840908053186e0034131809705aa45c4023853a80af0b8408f405180a201ac01a805107a6067c00680970052081410183f3009a0b847f88f8500ae03cc4a04051806a004c0a6805105c201dc013409387262502015c4d90055023e1c280a48097158c025408780e6021c0098922810f021c26c84dd00162492043c023010e0344069800b001a023c69383f3066212a469580110412343404b88b9066a1f0468a408f8016023c0098924811f06740068023010e0344069841b1a4d021e00980278016249416b89230cda244a011c02305c6043c08282d5027e042c08340238026052a00ec3b10045002e006801d03fa07fc005806d0002024a005c08706160c3404780a700da10e400589a903e90076000806d010e009c17282e30086004c82c8585057602ac016801d0136013406884a9194d024e04b802d06f22504026408785c6021a03ac0750415021e04982e501a6021c03a804d07e616f41d4809f0145024e04382e501a616f4016408785c600ba023c0470a2603dc82c8f771e8a15a2039c0ab00270034000801280d70f540174013802600b2020c2e51f2201ac0a6402b92c2021c569807300560434026805113aa0b5409c8a2d181e02dc0d58bf880570034101816d00a2275402082d5005604e43d28a2c810f01cc08681cd15563e9c55582950bea2c32039c10d00e603740438b0701262b4c0be810d039a2aac0658b0c8127021c5838073021a037403082ed039a2aac586823702ae07940e7817905ae2752043c073010e2b4c08681cd00c22aac586823703ca195c7ec820d0505021e039810d01ba018428082ed039a2aac58682370ade0a540f282010cae09f40eb4073821a01cc0e6882f105601840268aab00a22c3411b82eb0ade055c00689d5001204e407a81e50cca08ac25084a50a32075c2a784bb2471018e043806280a3014403fc00d000200b6016813480a30b9400982e10129008e0498191013201fc0284015802a008a010c015004101be00a806e801f005400740ad802a314a055c01501d9026e00a8112812b00540944093802a1fda048c0150fcd023600a8684811700540cc4087802a1cea042c0150a2901fe00a8c7680fb0054546407b802a299a036c015015d014600a8b38805b018c04e83a900a2038c26b8cb1005a02ca028c0e306d237541d48ad5054e00d46b2404f854e017a017c01500d6003401780130012) (ReplayFast.packedGroup 3 0x194028804300ba005c023818d06aa174c0d0400585c20134007805907b204b400c805b06f2118a001c00101c6003400f802a80030004002809f000a0054006826302460044012804d000e0b8c17082d50582014c885875d0202008c00183f3009d00960068011026900561048005800200a40068015009a00141058031005e020c1cc80530cee0092002c029002a00140069131004e0e641b48052804f064c006816d03fa01a40134029801a0054026803d03fa00a400a804d006600bc09e4033801a1d5c1314027809601b200ac027002a00cc1d4806a806707f403a8014805f003401b4015804e1acc006801f013a)) (q (ReplayFast.packedGroup 2 0x4037400f800202b2003c00101550016000803880070254000c021000600043dd81f70f56027c00681e103c6096c101824f00760184003804d000a1fb400d83a704ce0072003c001001a096c0164005801624f402487ae80070b5400080e30006000412781f7040a00340f081e304b6080c04b80050096) (q (ReplayFast.packedGroup 1 0x2c007855300be027c00487af09fa190400a4009801a002c003800900220102007c00b001a003c00440078026001a000c001010d005600080628023) (ReplayFast.packedGroup 0 0x18007009a001400040038026002c0014007800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34425 : (runProg 6 (evenMask 217) (s34425,get4 s34425 0) p34425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h84 h88 h90 h94 h96 h100 h102 h104 h108 h112
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have good : Claims4 f s34425 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4432 u91 91) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1006 84),Z5326,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2340,Z6723,Z2340,Z2340⟩,⟨Z3394,Z7266,Z3394,Z3394⟩⟩,⟨⟨(R Z166 u20 20),Z4762,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1185,(R Z5492 u124 124),Z1185,Z1185⟩,⟨Z2593,(R Z6870 u110 110),Z2593,Z2593⟩,⟨Z3593,(R Z7485 u110 110),Z3593,Z3593⟩⟩,⟨⟨Z365,(R (R Z4911 u76 76) u100 100),Z365,Z365⟩,⟨Z1712,(R Z5778 u100 100),Z1712,Z1712⟩,⟨(R u63 Z2815 63),Z6969,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3828,(R Z7765 u110 110),Z3828,Z3828⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5054 u76 76) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 Z2010 104),Z6165,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3095 u28 28) u44 44),Z7134,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4564 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,(R Z5374 u100 100),Z1053,Z1053⟩,⟨(R u38 Z2368 38),Z6749,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3458,(R Z7318 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z227 65),(R Z4800 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1296 26),(R (R Z5610 u91 91) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2652,Z6893,Z2652,Z2652⟩,⟨Z3651,(R (R Z7535 u88 88) u110 110),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z437 65),(R Z4949 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1787,Z5844,Z1787,Z1787⟩,⟨Z2881,(R Z7023 u110 110),Z2881,Z2881⟩,⟨Z3874,(R Z7812 u110 110),Z3874,Z3874⟩⟩,⟨⟨(R Z697 u30 30),(R Z5092 u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2116,Z6287,Z2116,Z2116⟩,⟨(R u127 Z3163 127),(R Z7168 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4664,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1086,Z5405,Z1086,Z1086⟩,⟨(R u113 Z2529 113),(R Z6789 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3505,Z7387,Z3505,Z3505⟩⟩,⟨⟨Z268,(R Z4837 u91 91),Z268,Z268⟩,⟨(R Z1470 u30 30),(R (R Z5650 u91 91) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2719 49),Z6915,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3699,Z7588,Z3699,Z3699⟩⟩,⟨⟨(R u26 Z476 26),(R (R Z4988 u76 76) u91 91),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u38 Z1873 38),Z5967,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2952 113),Z7051,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3986⟩,⟨⟨(R u79 Z747 79),Z5131,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2154,Z6547,Z2154,Z2154⟩,⟨(R u63 Z3232 63),Z7196,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4738 u76 76) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z1122 94),(R Z5444 u100 100),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u49 Z2546 49),Z6816,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3547,Z7421,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z315 15),(R Z4881 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u96 (R u94 Z1540 94) 96),(R Z5696 u124 124),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2775,Z6944,Z2775,Z2775⟩,⟨Z3745,(R Z7629 u110 110),Z3745,Z3745⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z5020 u76 76) u100 100),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u38 Z1934 38),Z6071,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7087 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u84 Z902 84),Z5177,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z2214 u44 44),Z6663,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,Z7219,Z3318,Z3318⟩,(R Z4306 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4468 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5346 u91 91),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6730,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3432,Z7271,Z3432,Z3432⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4767,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5498,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u49 Z2609 49),(R Z6879 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3613,(R Z7491 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R Z378 u40 40),(R Z4916 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1736,(R (R Z5786 u100 100) u124 124),Z1736,Z1736⟩,⟨(R u127 Z2837 127),(R Z6997 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3832,(R Z7772 u110 110),Z3832,Z3832⟩⟩,⟨⟨(R u79 Z656 79),(R Z5075 u91 91),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6195,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u63 Z3125 63),Z7142,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4584 u100 100) u124 124),Z35,Z35⟩,⟨Z1064,(R Z5379 u100 100),Z1064,Z1064⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6755,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3464,Z7353,Z3464,Z3464⟩⟩,⟨⟨(R u65 Z238 65),Z4806,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R Z5615 u91 91) u100 100) u124 124),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨Z2664,Z6899,Z2664,Z2664⟩,⟨Z3663,(R (R Z7542 u88 88) u110 110),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z447 65),(R Z4954 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1812 u100 100),(R Z5852 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u104 Z2891 104),(R Z7033 u110 110),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3878,Z7816,Z3878,Z3878⟩⟩,⟨⟨(R u94 Z714 94),Z5099,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2128,Z6347,Z2128,Z2128⟩,⟨Z3175,Z7172,Z3175,Z3175⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4700,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5411,Z1095,Z1095⟩,⟨(R u113 Z2533 113),(R Z6793 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3521,Z7396,Z3521,Z3521⟩⟩,⟨⟨Z285,Z4844,Z285,Z285⟩,⟨(R u94 Z1480 94),(R Z5665 u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2733 113),Z6919,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3706,Z7595,Z3706,Z3706⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4994 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1897,Z5999,Z1897,Z1897⟩,⟨(R u113 Z2958 113),Z7062,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3998 u91 91)⟩,⟨⟨(R u15 Z759 15),Z5137,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z2164 108),Z6567,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3239 63),Z7201,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4275 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4744 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,(R Z5452 u124 124),Z1133,Z1133⟩,⟨(R u49 Z2550 49),Z6842,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3564,(R Z7449 u110 110),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z331 79),Z4888,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5705 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2790,(R Z6950 u88 88),Z2790,Z2790⟩,⟨Z3767,(R Z7737 u110 110),Z3767,Z3767⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5034 u76 76) u124 124),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u38 Z1944 38),Z6095,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7093 u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,(R Z4057 u76 76)⟩,⟨⟨Z917,Z5182,Z917,Z917⟩,⟨(R u108 Z2223 108),(R Z6695 u110 110),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3323,Z7226,Z3323,Z3323⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R Z5351 u91 91),Z1038,Z1038⟩,⟨Z2354,Z6735,Z2354,Z2354⟩,⟨Z3437,(R Z7288 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z201 1),(R Z4789 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5508 u124 124),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u113 Z2623 113),Z6883,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3637,(R Z7500 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u104 Z392 104),(R Z4937 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1762 u100 100),Z5820,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2850 127),(R Z7005 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3860,(R Z7792 u110 110),Z3860,Z3860⟩⟩,⟨⟨(R u79 Z660 79),Z5081,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2083,(R Z6219 u110 110),Z2083,Z2083⟩,⟨(R u63 Z3138 63),(R Z7148 u110 110),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4588 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1074,Z5391,Z1074,Z1074⟩,⟨(R u49 Z2514 49),Z6762,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3489,Z7359,Z3489,Z3489⟩⟩,⟨⟨(R u38 Z256 38),Z4812,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1362 u28 28),(R Z5631 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2673 u20 20),(R Z6903 u88 88),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3675,(R Z7555 u88 88),Z3675,Z3675⟩⟩,⟨⟨Z455,(R Z4960 u76 76),Z455,Z455⟩,⟨Z1817,Z5861,Z1817,Z1817⟩,⟨(R u49 Z2920 49),Z7038,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3882,(R Z7839 u110 110),Z3882,Z3882⟩⟩,⟨⟨(R u15 Z728 15),(R Z5119 u91 91),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2136,(R (R Z6387 u88 88) u110 110),Z2136,Z2136⟩,⟨(R Z3200 u30 30),(R Z7184 u110 110),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4722 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5431 u91 91),Z1108,Z1108⟩,⟨(R u113 Z2537 113),(R (R Z6802 u88 88) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3531,(R Z7402 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R Z296 u102 102),(R Z4860 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1493,(R (R Z5670 u100 100) u124 124),Z1493,Z1493⟩,⟨(R u113 Z2744 113),Z6929,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,Z7603,Z3719,Z3719⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5000 u76 76) u124 124),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1920 u102 102),Z6023,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2977,Z7069,Z2977,Z2977⟩,(R Z4012 u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5154 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2176 108),Z6595,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3253 127),(R Z7207 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4287⟩⟩,⟨⟨⟨Z141,(R Z4750 u76 76),Z141,Z141⟩,⟨Z1168,(R Z5468 u100 100),Z1168,Z1168⟩,⟨(R u113 Z2570 113),Z6847,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3572,(R Z7457 u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z341 79),Z4897,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5765 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2800 u102 102),(R Z6956 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3793,Z7745,Z3793,Z3793⟩⟩,⟨⟨Z618,(R (R Z5040 u76 76) u124 124),Z618,Z618⟩,⟨Z1990,Z6119,Z1990,Z1990⟩,⟨(R u63 Z3037 63),(R Z7103 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4062 u76 76)⟩,⟨⟨(R u84 Z949 84),(R Z5192 u124 124),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2241 u111 111),Z6711,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3328,(R Z7253 u110 110),Z3328,Z3328⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4506 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z5358,Z1046,Z1046⟩,⟨Z2358,(R Z6744 u110 110),Z2358,Z2358⟩,⟨Z3452,Z7292,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z213 1),Z4794,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5595 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u113 Z2635 113),(R Z6887 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,(R (R Z7527 u88 88) u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z414 1),(R Z4944 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1771,(R Z5835 u124 124),Z1771,Z1771⟩,⟨Z2860,(R Z7012 u110 110),Z2860,Z2860⟩,⟨Z3864,Z7796,Z3864,Z3864⟩⟩,⟨⟨(R Z692 u30 30),(R Z5086 u124 124),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2107,Z6255,Z2107,Z2107⟩,⟨(R u127 Z3152 127),(R Z7159 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4644 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,Z5396,Z1079,Z1079⟩,⟨(R u113 Z2525 113),Z6777,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3496,Z7368,Z3496,Z3496⟩⟩,⟨⟨(R u38 Z262 38),(R Z4832 u91 91),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1447,(R Z5640 u91 91),Z1447,Z1447⟩,⟨Z2700,Z6909,Z2700,Z2700⟩,⟨Z3684,(R (R Z7563 u88 88) u110 110),Z3684,Z3684⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4981 u76 76) u91 91) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1834,(R Z5872 u124 124),Z1834,Z1834⟩,⟨(R u113 Z2940 113),Z7045,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3886,(R Z7850 u110 110),Z3886,Z3886⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5125 u91 91) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2144,Z6411,Z2144,Z2144⟩,⟨(R u94 Z3210 94),Z7189,(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4732 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,(R Z5437 u91 91),Z1112,Z1112⟩,⟨(R u49 Z2542 49),Z6808,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3540,(R Z7410 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z300,(R Z4865 u100 100),Z300,Z300⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5686,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u38 Z2767 38),Z6933,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3735,(R Z7619 u110 110),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5015 u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u38 Z1930 38),Z6039,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u26 Z2984 26),Z7081,(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z4030⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5170 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2187 u110 110),Z6619,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3265 63),(R Z7213 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4301⟩⟩,⟨⟨⟨Z159,Z4756,Z159,Z159⟩,⟨(R (R Z1177 u88 88) u95 95),Z5481,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u113 Z2574 113),(R Z6859 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3578,Z7466,Z3578,Z3578⟩⟩,⟨⟨Z349,(R Z4905 u76 76),Z349,Z349⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5772 u100 100) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2804 u102 102),Z6962,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3810,Z7756,Z3810,Z3810⟩⟩,⟨⟨(R u15 Z622 15),(R Z5046 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z2004 104),Z6147,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3082,Z7128,Z3082,Z3082⟩,(R (R Z4083 u76 76) u100 100)⟩,⟨⟨(R u84 Z999 84),Z5319,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2300,(R Z6717 u88 88),Z2300,Z2300⟩,⟨Z3359,(R Z7261 u110 110),Z3359,Z3359⟩,(R Z4362 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4444 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5342 u91 91) u100 100),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2341,(R Z6727 u110 110),Z2341,Z2341⟩,⟨Z3395,(R Z7268 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R Z167 u20 20),Z4763,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1186,Z5493,Z1186,Z1186⟩,⟨Z2594,Z6872,Z2594,Z2594⟩,⟨Z3594,Z7486,Z3594,Z3594⟩⟩,⟨⟨Z370,(R Z4913 u76 76),Z370,Z370⟩,⟨(R u38 Z1723 38),(R Z5780 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u63 Z2821 63),Z6970,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3829,Z7766,Z3829,Z3829⟩⟩,⟨⟨(R u79 Z646 79),(R Z5055 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z2013 104),Z6167,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7135,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R (R Z4114 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4572 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1057,(R Z5375 u100 100),Z1057,Z1057⟩,⟨(R Z2371 u48 48),(R Z6750 u88 88),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3460,(R Z7328 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z232 65),Z4801,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1297 26),(R (R Z5611 u91 91) u100 100),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2655,Z6895,Z2655,Z2655⟩,⟨Z3654,(R Z7536 u88 88),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4950 u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1788,Z5846,Z1788,Z1788⟩,⟨(R Z2883 u40 40),Z7026,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3875,(R Z7813 u110 110),Z3875,Z3875⟩⟩,⟨⟨Z702,Z5094,Z702,Z702⟩,⟨Z2121,Z6291,Z2121,Z2121⟩,⟨(R u127 Z3164 127),(R Z7169 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4668 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R Z5406 u124 124),Z1088,Z1088⟩,⟨(R u113 Z2530 113),Z6790,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3506,(R Z7393 u110 110),Z3506,Z3506⟩⟩,⟨⟨Z275,(R Z4839 u100 100),Z275,Z275⟩,⟨(R Z1471 u30 30),(R Z5651 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2727 113),Z6916,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3701,Z7589,Z3701,Z3701⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4989 u76 76) u91 91) u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u38 Z1874 38),(R Z5975 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2953 113),Z7052,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3987⟩,⟨⟨(R u79 Z748 79),Z5132,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2155,(R Z6555 u110 110),Z2155,Z2155⟩,⟨(R u63 Z3233 63),(R Z7198 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4739 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1125 u88 88),Z5447,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u49 Z2547 49),Z6817,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3550,Z7422,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z318 15),Z4882,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5697,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2781,Z6945,Z2781,Z2781⟩,⟨Z3756,Z7630,Z3756,Z3756⟩⟩,⟨⟨Z567,(R Z5029 u76 76),Z567,Z567⟩,⟨(R u38 Z1941 38),Z6079,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7089 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,Z4046⟩,⟨⟨(R u84 Z903 84),Z5178,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z2217 108),Z6667,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3319,(R Z7223 u110 110),Z3319,Z3319⟩,(R Z4308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4473 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5347 u91 91),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6731,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3433,(R Z7279 u110 110),Z3433,Z3433⟩⟩,⟨⟨Z194,Z4784,Z194,Z194⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5501 u124 124),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u49 Z2610 49),(R Z6880 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,(R (R Z7497 u88 88) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R Z379 u40 40),(R Z4918 u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5787 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u127 Z2840 127),Z6998,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3854,Z7773,Z3854,Z3854⟩⟩,⟨⟨(R u79 Z657 79),Z5076,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6199,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u63 Z3126 63),Z7143,(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4125⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4585 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R (R Z5380 u100 100) u124 124),Z1070,Z1070⟩,⟨(R u49 Z2509 49),Z6756,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3465,Z7354,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z239 65),Z4808,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R Z5616 u91 91) u100 100),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨(R Z2670 u20 20),Z6900,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3665,(R Z7544 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4956 u76 76) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1813 u100 100),(R Z5855 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u104 Z2897 104),Z7034,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3879,Z7817,Z3879,Z3879⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z5100 u124 124),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z2133,(R Z6363 u88 88),Z2133,Z2133⟩,⟨Z3177,(R Z7174 u88 88),Z3177,Z3177⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4704 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R Z5415 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u113 Z2534 113),(R Z6796 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,Z7397,Z3524,Z3524⟩⟩,⟨⟨Z287,Z4846,Z287,Z287⟩,⟨(R u94 Z1481 94),(R Z5666 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2738 113),Z6922,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3708,Z7596,Z3708,Z3708⟩⟩,⟨⟨(R Z507 u76 76),(R Z4995 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1911,Z6007,Z1911,Z1911⟩,⟨Z2961,(R Z7064 u110 110),Z2961,Z2961⟩,(R Z4000 u91 91)⟩,⟨⟨(R u15 Z760 15),(R Z5150 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2165 108),Z6579,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3241 63),(R Z7202 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4745 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1153,Z5453,Z1153,Z1153⟩,⟨(R u49 Z2551 49),(R Z6844 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3566,Z7450,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z334 79),Z4891,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5706,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2792,(R Z6951 u88 88),Z2792,Z2792⟩,⟨Z3769,Z7739,Z3769,Z3769⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5036 u76 76),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6099,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z3018,(R Z7094 u88 88),Z3018,Z3018⟩,(R Z4058 u76 76)⟩,⟨⟨Z935,(R Z5185 u124 124),Z935,Z935⟩,⟨(R u108 Z2224 108),(R Z6699 u110 110),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3324,Z7248,Z3324,Z3324⟩,(R Z4318 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1039,(R Z5353 u100 100),Z1039,Z1039⟩,⟨Z2355,Z6738,Z2355,Z2355⟩,⟨Z3439,(R Z7289 u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u1 Z206 1),Z4791,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1235,(R (R Z5588 u91 91) u100 100),Z1235,Z1235⟩,⟨(R u113 Z2632 113),Z6884,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,(R Z7522 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4939 u76 76) u91 91),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1763 u102 102),Z5823,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 Z2852 127),Z7006,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3861,(R Z7793 u110 110),Z3861,Z3861⟩⟩,⟨⟨Z669,Z5082,Z669,Z669⟩,⟨Z2096,Z6223,Z2096,Z2096⟩,⟨(R u63 Z3139 63),Z7149,(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4624,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,Z5392,Z1075,Z1075⟩,⟨(R u49 Z2515 49),Z6763,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3491,Z7360,Z3491,Z3491⟩⟩,⟨⟨(R u38 Z257 38),(R Z4826 u91 91),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨(R Z1363 u28 28),(R Z5635 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u84 Z2680 84),Z6904,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3680,(R Z7556 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z459,(R Z4963 u76 76),Z459,Z459⟩,⟨Z1821,(R Z5862 u124 124),Z1821,Z1821⟩,⟨(R u49 Z2921 49),(R Z7039 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3883,Z7841,Z3883,Z3883⟩⟩,⟨⟨(R u15 Z730 15),(R Z5120 u91 91),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2141,(R Z6391 u88 88),Z2141,Z2141⟩,⟨(R Z3201 u30 30),Z7185,(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨Z87,(R Z4724 u124 124),Z87,Z87⟩,⟨Z1109,(R (R Z5433 u91 91) u100 100),Z1109,Z1109⟩,⟨(R u113 Z2538 113),(R Z6803 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3536,(R (R Z7407 u88 88) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R Z297 u102 102),(R Z4861 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1499 u95 95),(R Z5671 u100 100),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2745 113),Z6930,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3721,Z7604,Z3721,Z3721⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5001 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1922 u102 102),Z6027,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u26 Z2978 26),Z7072,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4018⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5155 u100 100) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2177 108),Z6599,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3254 127),(R Z7209 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4288⟩⟩,⟨⟨⟨Z146,Z4752,Z146,Z146⟩,⟨Z1171,(R Z5470 u100 100),Z1171,Z1171⟩,⟨(R u113 Z2571 113),Z6848,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3574,Z7458,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z343 79),(R Z4901 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5767 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2801,(R Z6957 u88 88),Z2801,Z2801⟩,⟨Z3794,Z7746,Z3794,Z3794⟩⟩,⟨⟨(R u15 Z619 15),(R Z5041 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1998 u40 40),Z6131,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3056 127),Z7104,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4072 u76 76) u91 91)⟩,⟨⟨(R u84 Z950 84),(R Z5314 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6713,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3351,Z7254,Z3351,Z3351⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4508 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,Z5360,Z1048,Z1048⟩,⟨(R u38 Z2365 38),Z6745,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3454,Z7305,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z221 65),Z4796,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1283 u90 90) u91 91),(R (R Z5596 u91 91) u124 124),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R u113 Z2636 113),Z6888,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3645,(R Z7528 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z415 1),(R Z4945 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1772,Z5836,Z1772,Z1772⟩,⟨Z2872,Z7013,Z2872,Z2872⟩,⟨Z3866,(R Z7804 u110 110),Z3866,Z3866⟩⟩,⟨⟨(R Z694 u30 30),Z5087,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2108,Z6259,Z2108,Z2108⟩,⟨(R u127 Z3153 127),Z7161,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4143⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4646,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1080,Z5400,Z1080,Z1080⟩,⟨(R u113 Z2526 113),(R Z6779 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,Z7374,Z3498,Z3498⟩⟩,⟨⟨(R u38 Z263 38),(R Z4833 u91 91),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1467,(R (R Z5641 u91 91) u124 124),Z1467,Z1467⟩,⟨(R u49 Z2705 49),Z6911,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3686,(R Z7564 u88 88),Z3686,Z3686⟩⟩,⟨⟨Z472,(R (R Z4983 u76 76) u91 91),Z472,Z472⟩,⟨(R (R Z1839 u40 40) u44 44),Z5955,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2943 113),Z7047,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3978,(R Z7851 u110 110),Z3978,Z3978⟩⟩,⟨⟨(R u15 Z735 15),(R Z5126 u91 91),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2145,(R Z6435 u110 110),Z2145,Z2145⟩,⟨(R u94 Z3212 94),Z7192,(R u94 Z3212 94),(R u94 Z3212 94)⟩,Z4255⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4733 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1119 94),(R Z5440 u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u49 Z2543 49),Z6809,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3542,Z7415,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4866 u100 100) u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u94 Z1534 94),Z5690,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2768,Z6936,Z2768,Z2768⟩,⟨Z3739,Z7622,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5016 u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u38 Z1931 38),(R Z6047 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2997,(R Z7082 u88 88),Z2997,Z2997⟩,Z4032⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5171,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2189,Z6623,Z2189,Z2189⟩,⟨(R u63 Z3266 63),(R Z7214 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4302⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4758 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5486 u124 124),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u113 Z2575 113),Z6860,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3579,Z7467,Z3579,Z3579⟩⟩,⟨⟨Z353,(R Z4906 u76 76),Z353,Z353⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5773 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2805 u102 102),Z6963,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3813,Z7758,Z3813,Z3813⟩⟩,⟨⟨(R u15 Z630 15),(R Z5048 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 Z2006 104),(R Z6155 u110 110),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3092 u44 44),Z7129,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u84 Z1000 84),Z5320,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2319,Z6718,Z2319,Z2319⟩,⟨Z3372,Z7262,Z3372,Z3372⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4458 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5344 u91 91),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6728,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3397,Z7269,Z3397,Z3397⟩⟩,⟨⟨(R u84 Z173 84),Z4765,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1192,Z5496,Z1192,Z1192⟩,⟨(R u49 Z2597 49),Z6873,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,Z7487,Z3595,Z3595⟩⟩,⟨⟨(R Z375 u40 40),(R Z4914 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u38 Z1729 38),(R (R Z5781 u100 100) u124 124),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u63 Z2826 63),Z6992,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3830,Z7767,Z3830,Z3830⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5056 u76 76) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2016,Z6175,Z2016,Z2016⟩,⟨(R (R Z3097 u28 28) u44 44),Z7136,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4578 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1059,(R Z5376 u100 100),Z1059,Z1059⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6751,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3462,Z7330,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z233 65),(R Z4803 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1298 26),(R (R Z5612 u91 91) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2658,(R Z6897 u110 110),Z2658,Z2658⟩,⟨Z3658,(R Z7537 u88 88),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z441 65),(R Z4951 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1789,(R Z5850 u124 124),Z1789,Z1789⟩,⟨(R Z2884 u40 40),(R Z7031 u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3876,(R Z7814 u110 110),Z3876,Z3876⟩⟩,⟨⟨(R u94 Z703 94),Z5095,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2122,Z6311,Z2122,Z2122⟩,⟨(R u127 Z3165 127),Z7170,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1089,Z5407,Z1089,Z1089⟩,⟨(R u113 Z2531 113),Z6791,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R Z7394 u110 110),Z3517,Z3517⟩⟩,⟨⟨Z276,Z4841,Z276,Z276⟩,⟨(R u94 Z1478 94),(R (R Z5652 u91 91) u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2731 113),Z6917,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3703,(R Z7593 u110 110),Z3703,Z3703⟩⟩,⟨⟨Z492,(R (R Z4990 u76 76) u91 91),Z492,Z492⟩,⟨Z1885,Z5991,Z1885,Z1885⟩,⟨(R u113 Z2955 113),Z7055,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3988⟩,⟨⟨(R u79 Z751 79),Z5135,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2156,Z6559,Z2156,Z2156⟩,⟨(R u63 Z3237 63),Z7199,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4273 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4741 u76 76) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,Z5448,Z1129,Z1129⟩,⟨(R u49 Z2548 49),Z6839,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3551,Z7444,Z3551,Z3551⟩⟩,⟨⟨(R u15 Z320 15),Z4886,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5699,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2783,(R Z6946 u88 88),Z2783,Z2783⟩,⟨Z3763,Z7631,Z3763,Z3763⟩⟩,⟨⟨Z576,(R Z5030 u76 76),Z576,Z576⟩,⟨(R u38 Z1942 38),(R Z6087 u110 110),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z3015 u90 90) u124 124),(R (R Z7091 u88 88) u110 110),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,Z4048⟩,⟨⟨(R u84 Z906 84),Z5180,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z2218 108),Z6671,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3320,Z7224,Z3320,Z3320⟩,Z4309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4475 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5349 u91 91),Z1023,Z1023⟩,⟨(R Z2347 u111 111),Z6733,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3434,Z7281,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z199 1),(R Z4786 u91 91),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1205 u20 20),(R Z5506 u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u113 Z2621 113),Z6881,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3632,(R Z7498 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4919 u76 76) u124 124),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5788 u100 100) u124 124),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 Z2841 127),Z6999,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3858,Z7774,Z3858,Z3858⟩⟩,⟨⟨(R u79 Z658 79),(R Z5078 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6203,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u63 Z3127 63),Z7144,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4586 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1071,(R Z5381 u100 100),Z1071,Z1071⟩,⟨(R u49 Z2510 49),(R Z6760 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3467,Z7356,Z3467,Z3467⟩⟩,⟨⟨Z247,Z4810,Z247,Z247⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5629 u91 91),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R Z2671 u20 20),Z6901,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3670,(R Z7545 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z450 65),(R Z4958 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1814 u100 100),Z5856,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2907 u88 88) u128 128),Z7035,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3880,(R Z7837 u110 110),Z3880,Z3880⟩⟩,⟨⟨(R u15 Z726 15),Z5101,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2134,(R Z6367 u88 88),Z2134,Z2134⟩,⟨Z3194,Z7178,Z3194,Z3194⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4706,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),Z5416,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u113 Z2535 113),(R Z6797 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3525,(R Z7398 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z294,(R Z4847 u124 124),Z294,Z294⟩,⟨(R u94 Z1482 94),(R Z5667 u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2739 113),Z6924,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3713,(R Z7601 u110 110),Z3713,Z3713⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4996 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1918 u102 102),(R Z6015 u110 110),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,Z7066,Z2965,Z2965⟩,Z4002⟩,⟨⟨(R u15 Z763 15),(R Z5151 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 Z2166 108),(R Z6587 u110 110),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3242 63),(R Z7205 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4748 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R Z5465 u100 100),Z1154,Z1154⟩,⟨(R u113 Z2568 113),Z6845,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3569,Z7451,Z3569,Z3569⟩⟩,⟨⟨(R u79 Z335 79),(R Z4892 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5707 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2794,(R Z6953 u88 88),Z2794,Z2794⟩,⟨Z3773,Z7740,Z3773,Z3773⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5037 u76 76),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6103,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z3024 63),Z7097,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4059 u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z5190 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2225 108),Z6703,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3325,Z7249,Z3325,Z3325⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4502,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,Z5356,Z1044,Z1044⟩,⟨(R u38 Z2356 38),Z6739,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3445,Z7290,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z211 1),Z4792,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1236 26),(R Z5592 u91 91),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2633 113),Z6885,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,(R Z7523 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z406,(R Z4940 u76 76),Z406,Z406⟩,⟨Z1765,(R Z5826 u124 124),Z1765,Z1765⟩,⟨Z2855,Z7007,Z2855,Z2855⟩,⟨Z3862,Z7794,Z3862,Z3862⟩⟩,⟨⟨Z671,Z5083,Z671,Z671⟩,⟨Z2104,Z6227,Z2104,Z2104⟩,⟨(R u63 Z3140 63),Z7150,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4140 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4638,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z5394,Z1076,Z1076⟩,⟨(R u49 Z2518 49),Z6769,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3493,Z7361,Z3493,Z3493⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4828 u91 91) u100 100),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1364 u28 28),(R (R Z5636 u91 91) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u84 Z2686 84),Z6907,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3682,(R (R Z7561 u88 88) u110 110),Z3682,Z3682⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4964 u76 76) u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1822,(R Z5866 u124 124),Z1822,Z1822⟩,⟨(R u49 Z2930 49),Z7043,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3884,Z7842,Z3884,Z3884⟩⟩,⟨⟨(R u15 Z731 15),(R Z5121 u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2142,(R Z6393 u88 88),Z2142,Z2142⟩,⟨(R Z3202 u30 30),Z7186,(R Z3202 u30 30),(R Z3202 u30 30)⟩,Z4188⟩⟩,⟨⟨⟨Z88,Z4726,Z88,Z88⟩,⟨(R u94 Z1110 94),(R Z5435 u91 91),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u113 Z2540 113),(R Z6804 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3538,(R Z7408 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R Z298 u102 102),(R Z4862 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5684,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2750,Z6931,Z2750,Z2750⟩,⟨Z3722,Z7610,Z3722,Z3722⟩⟩,⟨⟨Z512,(R (R Z5013 u76 76) u100 100),Z512,Z512⟩,⟨Z1923,Z6031,Z1923,Z1923⟩,⟨(R u26 Z2981 26),Z7079,(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z4020⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5156 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 Z2178 108),Z6607,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3257 127),(R (R Z7211 u88 88) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4292⟩⟩,⟨⟨⟨Z148,Z4753,Z148,Z148⟩,⟨Z1174,(R (R Z5471 u100 100) u124 124),Z1174,Z1174⟩,⟨(R u113 Z2572 113),Z6854,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,Z7459,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z344 79),Z4902,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5769 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2802 u102 102),(R Z6958 u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3799,Z7747,Z3799,Z3799⟩⟩,⟨⟨(R u15 Z620 15),(R Z5044 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z2001 u40 40),Z6135,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3061 127),Z7105,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4076 u76 76)⟩,⟨⟨(R Z969 u91 91),Z5315,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6714,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3352,Z7255,Z3352,Z3352⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4512,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R Z5361 u124 124),Z1051,Z1051⟩,⟨(R u38 Z2366 38),Z6746,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3455,(R Z7310 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z225 65),(R Z4797 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1285 u90 90) u91 91),(R Z5597 u91 91),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨Z2645,Z6891,Z2645,Z2645⟩,⟨Z3647,(R Z7529 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z426 1),(R Z4946 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1783,(R Z5837 u124 124),Z1783,Z1783⟩,⟨Z2874,Z7014,Z2874,Z2874⟩,⟨Z3868,Z7806,Z3868,Z3868⟩⟩,⟨⟨(R Z695 u30 30),(R Z5089 u91 91),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2109,(R Z6279 u110 110),Z2109,Z2109⟩,⟨(R u127 Z3154 127),Z7162,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4648,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5401 u124 124),Z1082,Z1082⟩,⟨(R u113 Z2527 113),Z6783,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,Z7375,Z3500,Z3500⟩⟩,⟨⟨(R u38 Z266 38),(R Z4835 u91 91),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1468 u30 30),(R Z5642 u91 91),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2706 49),(R Z6913 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3688,(R Z7565 u88 88),Z3688,Z3688⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4984 u76 76) u91 91),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5959,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2946 113),(R Z7049 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3980,Z7852,Z3980,Z3980⟩⟩,⟨⟨(R u15 Z737 15),(R Z5128 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2146,Z6535,Z2146,Z2146⟩,⟨(R u94 Z3221 94),Z7193,(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4262 u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4735 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1120 94),(R (R Z5441 u91 91) u124 124),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u49 Z2544 49),(R Z6814 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3545,Z7417,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z308 15),(R Z4867 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1535 94),(R Z5691 u124 124),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u38 Z2769 38),Z6937,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3741,(R Z7627 u110 110),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5018 u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u38 Z1932 38),Z6063,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3008,(R Z7085 u88 88),Z3008,Z3008⟩,Z4038⟩,⟨⟨Z864,Z5175,Z864,Z864⟩,⟨Z2203,Z6627,Z2203,Z2203⟩,⟨(R u63 Z3269 63),Z7217,(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4303⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4760,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5487,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u113 Z2576 113),Z6861,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3589,Z7478,Z3589,Z3589⟩⟩,⟨⟨Z356,(R (R Z4908 u76 76) u91 91),Z356,Z356⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5776 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R Z6967 u110 110),Z2806,Z2806⟩,⟨Z3826,(R Z7763 u110 110),Z3826,Z3826⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5049 u76 76) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2007 104),Z6159,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3093 u28 28),Z7131,(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4094 u76 76)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z5321,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2338,Z6721,Z2338,Z2338⟩,⟨Z3378,Z7263,Z3378,Z3378⟩,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4464 u91 91) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1012 84),(R Z5345 u91 91),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6729,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3399,Z7270,Z3399,Z3399⟩⟩,⟨⟨(R u84 Z179 84),(R Z4766 u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1198,(R Z5497 u124 124),Z1198,Z1198⟩,⟨(R u49 Z2598 49),(R Z6878 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,Z7488,Z3596,Z3596⟩⟩,⟨⟨(R Z377 u40 40),(R Z4915 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u38 Z1730 38),(R Z5782 u100 100),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u127 Z2834 127),Z6993,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3831,Z7768,Z3831,Z3831⟩⟩,⟨⟨(R u79 Z648 79),Z5073,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2029 u111 111),(R Z6179 u88 88),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3124,(R Z7141 u110 110),Z3124,Z3124⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4580 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,(R Z5377 u100 100),Z1063,Z1063⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6754,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3463,Z7331,Z3463,Z3463⟩⟩,⟨⟨(R u65 Z237 65),Z4805,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1308 26),(R (R Z5614 u91 91) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2661,Z6898,Z2661,Z2661⟩,⟨Z3661,(R Z7538 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4953 u76 76) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1791,Z5851,Z1791,Z1791⟩,⟨(R u104 Z2888 104),(R Z7032 u110 110),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3877,Z7815,Z3877,Z3877⟩⟩,⟨⟨(R u94 Z705 94),Z5096,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2125,Z6327,Z2125,Z2125⟩,⟨(R u127 Z3166 127),Z7171,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4698,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1092,(R Z5410 u124 124),Z1092,Z1092⟩,⟨(R u113 Z2532 113),Z6792,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3519,Z7395,Z3519,Z3519⟩⟩,⟨⟨Z284,Z4842,Z284,Z284⟩,⟨(R u94 Z1479 94),(R Z5664 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2732 113),(R Z6918 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3704,Z7594,Z3704,Z3704⟩⟩,⟨⟨Z503,(R (R Z4992 u76 76) u100 100),Z503,Z503⟩,⟨Z1886,Z5995,Z1886,Z1886⟩,⟨(R u113 Z2956 113),Z7058,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3992⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z5136 u124 124),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R Z2162 u44 44),Z6563,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3238 63),Z7200,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4274 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4743 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,Z5451,Z1130,Z1130⟩,⟨(R u49 Z2549 49),Z6840,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3563,Z7445,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z328 79),(R Z4887 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5700 u124 124),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2788,(R Z6949 u88 88),Z2788,Z2788⟩,⟨Z3765,Z7632,Z3765,Z3765⟩⟩,⟨⟨(R Z586 u28 28),(R Z5033 u76 76),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u38 Z1943 38),Z6091,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z3016 u90 90),(R Z7092 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4052 u76 76)⟩,⟨⟨(R Z915 u90 90),(R Z5181 u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u108 Z2219 108),(R Z6691 u110 110),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3321,Z7225,Z3321,Z3321⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4484,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R (R Z5350 u91 91) u124 124),Z1025,Z1025⟩,⟨(R u38 Z2353 38),(R Z6734 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3436,(R Z7287 u110 110),Z3436,Z3436⟩⟩,⟨⟨(R u1 Z200 1),Z4787,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5507,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u113 Z2622 113),Z6882,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3633,(R Z7499 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u104 Z386 104),(R Z4920 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5818,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),Z7000,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3859,(R Z7783 u110 110),Z3859,Z3859⟩⟩,⟨⟨(R u79 Z659 79),Z5080,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6211,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u63 Z3128 63),Z7146,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4127⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4587 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,Z5390,Z1072,Z1072⟩,⟨(R u49 Z2511 49),Z6761,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3488,(R Z7358 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u38 Z251 38),(R Z4811 u124 124),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R Z5630 u91 91) u124 124),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨(R Z2672 u20 20),Z6902,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3672,(R (R Z7553 u88 88) u110 110),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z452 65),(R Z4959 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1815 u100 100),(R Z5860 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2912,Z7036,Z2912,Z2912⟩,⟨Z3881,(R Z7838 u110 110),Z3881,Z3881⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5117 u91 91) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2135,(R Z6379 u88 88),Z2135,Z2135⟩,⟨(R Z3199 u30 30),Z7180,(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1107 94),(R Z5417 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u113 Z2536 113),(R Z6798 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3530,(R Z7401 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R Z295 u102 102),Z4848,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u94 Z1483 94),(R Z5669 u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2743 113),(R Z6928 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,Z7602,Z3716,Z3716⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4999 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1919 u102 102),Z6019,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u26 Z2969 26),Z7067,(R u26 Z2969 26),(R u26 Z2969 26)⟩,(R Z4010 u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5152 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2171,Z6591,Z2171,Z2171⟩,⟨(R u63 Z3247 63),(R Z7206 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4285⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4749 u76 76) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z5466 u100 100),Z1167,Z1167⟩,⟨(R u113 Z2569 113),Z6846,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3570,Z7452,Z3570,Z3570⟩⟩,⟨⟨(R u79 Z340 79),Z4893,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1659,(R Z5761 u100 100),Z1659,Z1659⟩,⟨Z2797,(R (R Z6955 u88 88) u110 110),Z2797,Z2797⟩,⟨Z3774,(R Z7744 u110 110),Z3774,Z3774⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5039 u76 76),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1977,(R Z6115 u88 88),Z1977,Z1977⟩,⟨(R u63 Z3025 63),Z7098,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4060 u76 76)⟩,⟨⟨(R Z941 u20 20),Z5191,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2231,Z6707,Z2231,Z2231⟩,⟨Z3327,Z7251,Z3327,Z3327⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4504,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1045,Z5357,Z1045,Z1045⟩,⟨(R u38 Z2357 38),Z6740,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3451,Z7291,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z212 1),Z4793,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1239 26),(R Z5593 u91 91),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u113 Z2634 113),Z6886,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,(R Z7525 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4942 u76 76) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1770,Z5831,Z1770,Z1770⟩,⟨Z2859,Z7008,Z2859,Z2859⟩,⟨Z3863,Z7795,Z3863,Z3863⟩⟩,⟨⟨Z689,Z5085,Z689,Z689⟩,⟨Z2105,Z6231,Z2105,Z2105⟩,⟨(R u127 Z3151 127),Z7151,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4141⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4640,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5395 u124 124),Z1077,Z1077⟩,⟨(R u49 Z2524 49),Z6771,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,Z7367,Z3495,Z3495⟩⟩,⟨⟨Z261,(R Z4831 u91 91),Z261,Z261⟩,⟨(R Z1366 u28 28),(R Z5637 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6908,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3683,(R (R Z7562 u88 88) u110 110),Z3683,Z3683⟩⟩,⟨⟨(R u26 Z465 26),(R Z4965 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1828,(R Z5868 u124 124),Z1828,Z1828⟩,⟨(R u49 Z2932 49),Z7044,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3885,(R Z7849 u110 110),Z3885,Z3885⟩⟩,⟨⟨(R u15 Z732 15),(R Z5124 u91 91),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2143,(R Z6399 u88 88),Z2143,Z2143⟩,⟨(R Z3203 u30 30),(R Z7188 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4253⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4728,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1111 94),(R Z5436 u91 91),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2541,(R Z6805 u88 88),Z2541,Z2541⟩,⟨Z3539,(R Z7409 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R Z299 u102 102),(R Z4863 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5685 u124 124),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2753,(R Z6932 u88 88),Z2753,Z2753⟩,⟨Z3724,Z7611,Z3724,Z3724⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5014 u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u38 Z1929 38),Z6035,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u26 Z2983 26),Z7080,(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z4024⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5169,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2182,(R Z6615 u110 110),Z2182,Z2182⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z7212 u88 88),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩,Z4296⟩⟩,⟨⟨⟨Z152,(R Z4755 u91 91),Z152,Z152⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5472 u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u113 Z2573 113),Z6855,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3577,Z7465,Z3577,Z3577⟩⟩,⟨⟨(R u79 Z346 79),(R Z4903 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5771 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2803 u102 102),Z6961,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3800,(R Z7755 u110 110),Z3800,Z3800⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5045 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2002 u40 40),Z6139,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3068 u91 91) u124 124),Z7106,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,(R (R Z4081 u76 76) u100 100)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5317 u100 100),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2295,Z6716,Z2295,Z2295⟩,⟨Z3357,Z7256,Z3357,Z3357⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4560 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1052,Z5362,Z1052,Z1052⟩,⟨Z2367,Z6747,Z2367,Z2367⟩,⟨Z3456,(R (R Z7316 u88 88) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z226 65),Z4798,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1286 u90 90),(R (R Z5609 u91 91) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2647,Z6892,Z2647,Z2647⟩,⟨Z3649,(R Z7530 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z434 65),(R Z4947 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1786,(R Z5841 u124 124),Z1786,Z1786⟩,⟨(R Z2880 u40 40),Z7015,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3873,Z7807,Z3873,Z3873⟩⟩,⟨⟨(R Z696 u30 30),Z5090,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2115,Z6283,Z2115,Z2115⟩,⟨(R u127 Z3162 127),(R Z7167 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1083,Z5402,Z1083,Z1083⟩,⟨(R u113 Z2528 113),Z6784,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3501,(R Z7384 u110 110),Z3501,Z3501⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4836 u91 91) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1469 u30 30),(R (R Z5645 u91 91) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2707 49),Z6914,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3697,(R Z7566 u88 88),Z3697,Z3697⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4985 u76 76) u91 91),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1871,Z5963,Z1871,Z1871⟩,⟨(R u113 Z2947 113),Z7050,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3985⟩,⟨⟨(R u15 Z741 15),Z5130,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2153,Z6539,Z2153,Z2153⟩,⟨(R (R Z3224 u110 110) u128 128),Z7194,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩,(R Z4264 u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4736 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1121,(R Z5442 u91 91),Z1121,Z1121⟩,⟨(R u49 Z2545 49),Z6815,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3546,(R Z7419 u110 110),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z309 15),Z4876,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1536 94),Z5695,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u38 Z2773 38),Z6943,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3742,(R Z7628 u110 110),Z3742,Z3742⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5019 u76 76) u100 100) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u38 Z1933 38),Z6067,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z3012 u124 124),(R Z7086 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩,(R Z4042 u124 124)⟩,⟨⟨(R Z887 u20 20),(R Z5176 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2212 u44 44),(R Z6659 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,Z7218,Z3317,Z3317⟩,Z4304⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4761,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1181 u95 95),Z5491,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u113 Z2577 113),Z6862,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3591,(R Z7483 u110 110),Z3591,Z3591⟩⟩,⟨⟨Z359,(R Z4909 u76 76),Z359,Z359⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5777 u100 100) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2814 63),Z6968,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3827,(R Z7764 u110 110),Z3827,Z3827⟩⟩,⟨⟨Z643,(R Z5050 u76 76),Z643,Z643⟩,⟨(R u104 Z2009 104),Z6163,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7133 u110 110),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4096 u76 76)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z5325 u124 124),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2339,Z6722,Z2339,Z2339⟩,⟨Z3392,Z7264,Z3392,Z3392⟩,(R Z4424 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34425 ok34425)
