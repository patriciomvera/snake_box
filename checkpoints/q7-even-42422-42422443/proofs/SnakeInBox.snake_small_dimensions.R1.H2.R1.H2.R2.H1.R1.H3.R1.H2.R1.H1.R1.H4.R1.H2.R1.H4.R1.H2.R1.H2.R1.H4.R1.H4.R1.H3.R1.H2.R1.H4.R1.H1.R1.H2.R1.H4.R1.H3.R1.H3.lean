import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s15101 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1004413780195098684) (lf 155655) (lf 155655)) (lf 15638012103) (lf 8121147447) (lf 9150593946049359642640)) (node (node (lf 10330428900450345598984) (lf 91264834125832) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101553310987325458780586000) (lf 2105567) (lf 918820093407363100)) (node (node (lf 15436529831) (lf 1044943972181000204) (lf 15436529831) (lf 15436529831)) (lf 139103322218715) (lf 3522871) (lf 7600977402648716738632)) (node (node (lf 33539064487979) (lf 1044936275599589432) (lf 33539064487979) (lf 33539064487979)) (lf 136904835915977) (lf 3277173) (lf 122607492284424))) (node (node (node (lf 5033517067) (lf 134148203995204) (lf 5033517067) (lf 5033517067)) (lf 128657491869899) (lf 66528306077753) (lf 7379517368183718068248)) (node (node (lf 103364831715482) (lf 1044938474622779400) (lf 103364831715482) (lf 103364831715482)) (lf 1761367) (lf 2105597) (lf 100063074762796)) (node (node (lf 164930771066922) (lf 846777889042399252) (lf 164930771066922) (lf 164930771066922)) (lf 1826911) (lf 3293511) (lf 9298140907827865796680)) (node (node (lf 12685107357) (lf 134148203872324) (lf 12685107357) (lf 12685107357)) (lf 16980467917) (lf 3539325) (lf 122607894986764))) (node (node (node (lf 13892722831) (lf 120952655151184) (lf 13892722831) (lf 13892722831)) (lf 44535523106831) (lf 16980599019) (lf 963853890657894424)) (node (node (lf 1319055) (lf 1044950569250865160) (lf 1319055) (lf 1319055)) (lf 2040033) (lf 3490065) (lf 117655261069356)) (node (node (lf 11289920813158002606098) (lf 1098987168514752532) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1153045214564941984) (lf 3293523) (lf 1117004865827897420)) (node (lf 581699) (lf 62129856913489) (lf 7379400270195359711248) (lf 122607894986772))) (node (node (node (lf 151734483853330) (lf 97859890413576) (lf 151734483853330) (lf 151734483853330)) (lf 53331750412361) (lf 17249050813) (lf 1116978477548273692)) (node (node (lf 10805813393) (lf 97861903990796) (lf 10805813393) (lf 10805813393)) (lf 9224371956933029675162) (lf 3522847) (lf 7527172402059630149686)) (node (node (lf 135801968418983) (lf 6936804527508742930474) (lf 135801968418983) (lf 135801968418983)) (lf 16577798375) (lf 3440993) (lf 1008926170815397978)) (node (lf 1035945575865450695) (lf 16846315731) (lf 7896107262643771342864) (lf 1004418176765280294)))) (node (node (node (node (lf 2617368583) (lf 1099000917242314812) (lf 2617368583) (lf 2617368583)) (lf 58829979623499) (lf 16712130791) (lf 7379400274593406222360)) (node (node (lf 6107389979) (lf 1044928579017981960) (lf 6107389979) (lf 6107389979)) (lf 63228026216531) (lf 2023663) (lf 8265069172313467502620)) (node (node (lf 7046897673) (lf 134148203872268) (lf 7046897673) (lf 7046897673)) (lf 139103053766813) (lf 3350935) (lf 918844282663174216)) (node (node (lf 102816351084699) (lf 8560280143281303289912) (lf 102816351084699) (lf 102816351084699)) (lf 136355080093896) (lf 3408249) (lf 14965833736))) (node (node (node (lf 42333143965709) (lf 1098987168514957382) (lf 42333143965709) (lf 42333143965709)) (lf 44535388921869) (lf 136905775456441) (lf 7527172385566955733016)) (node (node (lf 120958896808090) (lf 115454224400392) (lf 120958896808090) (lf 120958896808090)) (lf 16577650899) (lf 3162371) (lf 918844280247222316)) (node (node (lf 11142328850567594852366) (lf 101160438923284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 778319) (lf 3391821) (lf 1117002666804641864)) (node (node (lf 1548445) (lf 1044950569250865232) (lf 1548445) (lf 1548445)) (lf 16913350860) (lf 7516553251) (lf 111057050353676))) (node (node (node (lf 44531361882121) (lf 134155384815696) (lf 44531361882121) (lf 44531361882121)) (lf 100949364644900102929432590) (lf 16846315707) (lf 9298167903037351002136)) (node (node (lf 1826971) (lf 97859890479116) (lf 1826971) (lf 1826971)) (lf 2039961) (lf 3293461) (lf 136347495825452)) (node (node (lf 16308986035) (lf 1099005860212703252) (lf 16308986035) (lf 16308986035)) (lf 876579) (lf 3490135) (lf 8265123242996786741326)) (node (lf 1459208065542299714) (lf 13577380161132323209296) (lf 8264843985735028801552) (lf 122609103093780))) (node (node (node (lf 3691192343) (lf 108856348868616) (lf 3691192343) (lf 3691192343)) (lf 53331750412305) (lf 9445872513900345000124) (lf 9150422815860589019164)) (node (node (lf 1319065) (lf 909828284765110284) (lf 1319065) (lf 1319065)) (lf 53332555817037) (lf 3309867) (lf 8265069186607118663734)) (node (node (lf 1107986675685179542) (lf 9002839868166017318962) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16040911015) (lf 3539297) (lf 1117015860944175200)) (node (lf 126458200178887) (lf 68727597867123) (lf 9150485859658302554128) (lf 1044928579018416170)))) (node (node (node (node (lf 40133852274697) (lf 122609103093828) (lf 40133852274697) (lf 40133852274697)) (lf 99740291179273090748661770) (lf 16577880247) (lf 9297861658262689251352)) (node (node (lf 1286173) (lf 846777889042399240) (lf 1286173) (lf 1286173)) (lf 12470512453668770955282) (lf 8658067577) (lf 1008892085954936860)) (node (node (lf 32438747504683) (lf 828755793682972692) (lf 32438747504683) (lf 32438747504683)) (lf 139103322218701) (lf 3227973) (lf 927851481917931592)) (node (node (lf 1126003273486385306) (lf 8560181066288524214332) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7181262891) (lf 3506553) (lf 122609640030216))) (node (node (node (lf 9887797121270329483274) (lf 945866978798223434) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 44535388872717) (lf 17249018089) (lf 9150485864056349065240)) (node (node (lf 221207) (lf 108857020432392) (lf 221207) (lf 221207)) (lf 1761481) (lf 3285391) (lf 1117002666804314156)) (node (node (lf 16040452267) (lf 891816085010481172) (lf 16040452267) (lf 16040452267)) (lf 1827023) (lf 3178833) (lf 8265069198701746569292)) (node (lf 516151) (lf 7584210991) (lf 6715299469142098378768) (lf 120952655151116))) (node (node (node (lf 10035389081661512712200) (lf 1098993765584724050) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 1071978770998051014) (lf 2072701) (lf 837755296490553372)) (node (node (lf 999887088542466190) (lf 127550328307724) (lf 999887088542466190) (lf 999887088542466190)) (lf 67626206978131) (lf 3473689) (lf 8264979110216524578862)) (node (node (lf 16443220147) (lf 8117396146029278461990) (lf 16443220147) (lf 16443220147)) (lf 1990891) (lf 3440987) (lf 1117005965339525198)) (node (lf 1630279) (lf 8255332435) (lf 918813493921415184) (lf 122610311200788))) (node (node (node (lf 14429905047) (lf 93461307097096) (lf 14429905047) (lf 14429905047)) (lf 44535388905489) (lf 1007727) (lf 8265042150715703230492)) (node (node (lf 319523) (lf 1098979471933243404) (lf 319523) (lf 319523)) (lf 68725718605853) (lf 3408175) (lf 8043681238323460374586)) (node (node (lf 66524279136281) (lf 9002920932959310135346) (lf 66524279136281) (lf 66524279136281)) (lf 9076870068535266164902) (lf 3285391) (lf 122606687084582)) (node (lf 40136939708425) (lf 139104933028083) (lf 7896134284241535614992) (lf 1044957721042681906)))) (node (node (node (node (lf 2885787659) (lf 120952655151172) (lf 2885787659) (lf 2885787659)) (lf 129207314800843) (lf 9150697582724241866934) (lf 1008889885857513496)) (node (node (lf 33537050976269) (lf 103358656905224) (lf 33537050976269) (lf 33537050976269)) (lf 1810643) (lf 8658034785) (lf 9298275991627431346204)) (node (node (lf 15704899755) (lf 1098971775351734292) (lf 15704899755) (lf 15704899755)) (lf 14832738461) (lf 3162439) (lf 8265105225299742343240)) (node (node (lf 68723570860077) (lf 1044943972181000260) (lf 68723570860077) (lf 68723570860077)) (lf 1925291) (lf 3375485) (lf 134148203995144))) (node (node (node (lf 5301739535) (lf 1044957722653294666) (lf 5301739535) (lf 5301739535)) (lf 14832738507) (lf 8389615707) (lf 8265069170114444247064)) (node (node (lf 516111) (lf 115454224498696) (lf 516111) (lf 516111)) (lf 16711950551) (lf 3178765) (lf 112157702848556)) (node (node (lf 1071952929991475342) (lf 1098981670956531732) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 12987084341976450695200) (lf 3162451) (lf 8265123241897275113548)) (node (lf 1515681) (lf 16040911055) (lf 684626315713904656) (lf 134148203995148))) (node (node (node (lf 5570453523) (lf 1099005860212703327) (lf 5570453523) (lf 5570453523)) (lf 8781650092016033906830) (lf 16980599005) (lf 963856087935975452)) (node (node (lf 2214797329) (lf 91264028819468) (lf 2214797329) (lf 2214797329)) (lf 138003542139091) (lf 3522845) (lf 900815590502498350)) (node (node (lf 2007229) (lf 91264834371622) (lf 2007229) (lf 2007229)) (lf 7852564549) (lf 3277149) (lf 9150566962934502342742)) (node (lf 98531217821732469624815622) (lf 16846332147) (lf 7379517363785671557136) (lf 1004400584578973734))) (node (node (node (lf 18143619751945) (lf 5368872968) (lf 18143619751945) (lf 18143619751945)) (lf 62128917192777) (lf 115457138689183988937637950) (lf 7600977378459460927516)) (node (node (lf 127005875364007) (lf 1098981670956531724) (lf 127005875364007) (lf 127005875364007)) (lf 12839492374438441861196) (lf 3309875) (lf 8265105217603160948794)) (node (node (lf 16711622839) (lf 846777889579302968) (lf 16711622839) (lf 16711622839)) (lf 66528037642313) (lf 3482023) (lf 127558314950719)) (node (lf 57729796874309) (lf 2040053) (lf 8265105194513416765456) (lf 1004418177973239864))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 103360469008444) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15570903238) (lf 7986896983) (lf 9298167898639304491024)) (node (node (lf 101165808427158) (lf 93463052107784) (lf 101165808427158) (lf 101165808427158)) (lf 101553901283135817486237712) (lf 2056439) (lf 9150503880653881835548)) (node (node (lf 3825524745) (lf 1044946171204288524) (lf 3825524745) (lf 3825524745)) (lf 14832853197) (lf 3359035) (lf 7896125307828606435400)) (node (node (lf 94905178124558541550665754) (lf 909828285167910968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136355080093896) (lf 3309941) (lf 122607894986760))) (node (node (node (lf 24740957888523) (lf 1004418178912763974) (lf 24740957888523) (lf 24740957888523)) (lf 1679437) (lf 13872528070710259515448) (lf 9297978751853001097240)) (node (node (lf 120957017759898) (lf 1098981670956531720) (lf 120957017759898) (lf 120957017759898)) (lf 12618104422856248672278) (lf 17249018081) (lf 1116992771199516716)) (node (node (lf 164930771066892) (lf 101159633616916) (lf 164930771066892) (lf 164930771066892)) (lf 794719) (lf 3162443) (lf 1008916275210747976)) (node (node (lf 16980091067) (lf 1099005860212703300) (lf 16980091067) (lf 16980091067)) (lf 16913350860) (lf 3359103) (lf 122608163454988))) (node (node (node (lf 13892968591) (lf 122610311200848) (lf 13892968591) (lf 13892968591)) (lf 61028197556239) (lf 16980599003) (lf 8265123213309972791320)) (node (node (lf 1826977) (lf 1044956066809085960) (lf 1826977) (lf 1826977)) (lf 1843353) (lf 3522833) (lf 119854284357676)) (node (node (lf 11289920815357025861650) (lf 1098989367538040852) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 843877) (lf 3342675) (lf 8043744299713359953998)) (node (lf 614467) (lf 1657395039200723048) (lf 7526974222785304559632) (lf 6375899156))) (node (node (node (lf 151734483877909) (lf 101158827950088) (lf 151734483877909) (lf 151734483877909)) (lf 62127843434569) (lf 16980549853) (lf 1134992876326191132)) (node (node (lf 1319069) (lf 1098976173398310924) (lf 1319069) (lf 1319069)) (lf 9224371956933029609626) (lf 3424553) (lf 900819988549009462)) (node (node (lf 828762948696850582) (lf 891806189405896746) (lf 828762948696850582) (lf 828762948696850582)) (lf 15638257863) (lf 3473761) (lf 9150593986731289870426)) (node (lf 117661570236615) (lf 16846315699) (lf 8043681215233716191248) (lf 1004423674323501094)))) (node (node (node (node (lf 4765048839) (lf 108858027065412) (lf 4765048839) (lf 4765048839)) (lf 58829040082955) (lf 16712130775) (lf 7526974227183351070744)) (node (node (lf 12550643867) (lf 846774590507466760) (lf 12550643867) (lf 12550643867)) (lf 12470512453668972421186) (lf 2023647) (lf 927827292662120476)) (node (node (lf 162734700691494) (lf 828753594659684372) (lf 162734700691494) (lf 162734700691494)) (lf 15101305037) (lf 3547567) (lf 9150503904843137646664)) (node (node (lf 846779546229620890) (lf 891816085010546748) (lf 846779546229620890) (lf 846779546229620890)) (lf 16644907208) (lf 3424633) (lf 122608834625544))) (node (node (node (lf 42334217707533) (lf 1099000917913403462) (lf 42334217707533) (lf 42334217707533)) (lf 51132458688581) (lf 16712130745) (lf 7600959361861928157208)) (node (node (lf 120958896832669) (lf 120952453627912) (lf 120958896832669) (lf 120958896832669)) (lf 16577650887) (lf 3187075) (lf 927851479636181036)) (node (node (lf 11142328850567594819598) (lf 1044936275599491092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1843423) (lf 3490125) (lf 1135017065582559304)) (node (node (lf 2072765) (lf 1044956066809086032) (lf 2072765) (lf 2072765)) (lf 2064588) (lf 7516741676) (lf 6375997452))) (node (node (node (lf 10035389073414974177288) (lf 1004423677276291154) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 131405532717255) (lf 16846250203) (lf 1116976278525575192)) (node (node (lf 1237135) (lf 101158828015628) (lf 1237135) (lf 1237135)) (lf 15101141145) (lf 3326229) (lf 138546787516460)) (node (node (lf 133053390700723) (lf 9002812839971183280166) (lf 133053390700723) (lf 133053390700723)) (lf 106994141370981130044981282) (lf 3539287) (lf 1008919573745631310)) (node (lf 11953940561512800755778) (lf 1657395039200673872) (lf 702640714223419408) (lf 6375997460))) (node (node (node (lf 5838675991) (lf 5368807432) (lf 5838675991) (lf 5838675991)) (lf 62127843434513) (lf 1056891) (lf 7527172387765978988572)) (node (node (lf 1319057) (lf 101160438923276) (lf 1319057) (lf 1319057)) (lf 68725987057755) (lf 3391789) (lf 9298276005921082507318)) (node (node (lf 1515577) (lf 9002857882564526833714) (lf 1515577) (lf 1515577)) (lf 16577781959) (lf 3162467) (lf 1135030259722092640)) (node (lf 1646665) (lf 68727597867109) (lf 9298059812248247402512) (lf 1004411580500721714)))) (node (node (node (node (lf 4899086345) (lf 6375997508) (lf 4899086345) (lf 4899086345)) (lf 120410416455883) (lf 16577781975) (lf 819738698689380376)) (node (node (lf 15944730714125) (lf 101159633616904) (lf 15944730714125) (lf 15944730714125)) (lf 14698602707) (lf 8658067569) (lf 9150593952646429409308)) (node (node (lf 90068884478223274941366282) (lf 846770192460890132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123709890863261) (lf 3260741) (lf 9150512912042392404040)) (node (node (lf 1126002723126591642) (lf 1044938474622943292) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1958123) (lf 3539321) (lf 120952655151112))) (node (node (node (lf 9887797121271134789642) (lf 990902975072010314) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 51132458639373) (lf 141303956185273) (lf 9298059816646293913624)) (node (node (lf 221199) (lf 1044943972181000200) (lf 221199) (lf 221199)) (lf 2040023) (lf 3326211) (lf 1135017065582231596)) (node (node (lf 11745419407) (lf 909830483788398612) (lf 11745419407) (lf 11745419407)) (lf 1843297) (lf 3211601) (lf 927853680941187148)) (node (lf 516143) (lf 7449731119) (lf 7379382255796850196496) (lf 122610311200780))) (node (node (node (lf 10738606222) (lf 1044957723861254236) (lf 10738606222) (lf 10738606222)) (lf 999912930287337614) (lf 114852675792889672658288700) (lf 900805692213264412)) (node (node (lf 2214830105) (lf 134148203380748) (lf 2214830105) (lf 2214830105)) (lf 104576584825608357357961242) (lf 3490073) (lf 7527172397661583638574)) (node (node (lf 2007219) (lf 846767994779959334) (lf 2007219) (lf 2007219)) (lf 16242262246) (lf 3490139) (lf 1135020364117442638)) (node (lf 47834058006599) (lf 8255332403) (lf 927820693310373904) (lf 127558314950676))) (node (node (node (lf 117659959230615) (lf 101158828015624) (lf 117659959230615) (lf 117659959230615)) (lf 62128917192781) (lf 974959) (lf 900805694897848348)) (node (node (lf 352291) (lf 103358656905228) (lf 352291) (lf 352291)) (lf 68725987057741) (lf 3457327) (lf 8265042167208377647162)) (node (node (lf 8120639513) (lf 1098976173398556722) (lf 8120639513) (lf 8120639513)) (lf 1908841) (lf 3375473) (lf 122607895044152)) (node (lf 57729796874311) (lf 16980549875) (lf 8265069165716397735952) (lf 122607895085112)))) (node (node (node (node (lf 5033271307) (lf 122610311200836) (lf 5033271307) (lf 5033271307)) (lf 1053962173398221003) (lf 2039929) (lf 83570400264216)) (node (node (lf 51129237020685) (lf 891816085010481160) (lf 51129237020685) (lf 51129237020685)) (lf 2007251) (lf 8657969249) (lf 900819985864507436)) (node (node (lf 15704998059) (lf 828760191729549332) (lf 15704998059) (lf 15704998059)) (lf 16980353181) (lf 3211591) (lf 963880278936961096)) (node (node (lf 68723570860061) (lf 1044946171204288580) (lf 68723570860061) (lf 68723570860061)) (lf 16040943787) (lf 3391869) (lf 134155384815624))) (node (node (node (lf 5301723147) (lf 1098989367538212938) (lf 5301723147) (lf 5301723147)) (lf 14765629642) (lf 8389615675) (lf 927825093638864920)) (node (node (lf 86441664369572614215221262) (lf 120952453726216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 15101255833) (lf 3293453) (lf 1008919572671741996)) (node (node (lf 1433745) (lf 5369266196) (lf 1433745) (lf 1433745)) (lf 106390194929471084095471648) (lf 3195219) (lf 9298140910026889052236)) (node (lf 2105529) (lf 16040911023) (lf 9150269686876188377104) (lf 134155384815628))) (node (node (node (lf 15944596496403) (lf 1099005867393450088) (lf 15944596496403) (lf 15944596496403)) (lf 44535523156041) (lf 16980598973) (lf 981870486713892892)) (node (node (lf 6509830169) (lf 91264834125836) (lf 6509830169) (lf 6509830169)) (lf 138003407855819) (lf 3359007) (lf 8265105211006091182126)) (node (node (lf 134153036562610) (lf 909818389563260966) (lf 134153036562610) (lf 134153036562610)) (lf 7047274567) (lf 3318163) (lf 1008923971792142422)) (node (lf 118211393167559) (lf 16443662547) (lf 7379535378184181071888) (lf 1004403883113906214))) (node (node (node (lf 31337759285257) (lf 127550328307720) (lf 31337759285257) (lf 31337759285257)) (lf 53331750363153) (lf 2105595) (lf 7896125283639350624284)) (node (node (lf 12215238823) (lf 108856349327372) (lf 12215238823) (lf 12215238823)) (lf 12839366271999406604316) (lf 3326259) (lf 1008908578629353530)) (node (node (lf 1515673) (lf 8560136028093227171896) (lf 1515673) (lf 1515673)) (lf 8121098345) (lf 3506545) (lf 14965374984)) (node (lf 44535120437257) (lf 2072821) (lf 8265123208911926280208) (lf 1004423675531460664))))) (node (node (node (node (node (lf 2617319431) (lf 1004418178241675324) (lf 2617319431) (lf 2617319431)) (lf 1663051) (lf 7986667575) (lf 1116971880479064080)) (node (node (lf 3959660571) (lf 891806189405683720) (lf 3959660571) (lf 3959660571)) (lf 101553901350691461164236816) (lf 2056431) (lf 9298077833243826683932)) (node (node (lf 7046897703) (lf 115454224498700) (lf 7046897703) (lf 7046897703)) (lf 16980353243) (lf 3473723) (lf 8043699260418551283784)) (node (node (lf 94905178124558541550600218) (lf 990893079265935416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16644907238) (lf 3252619) (lf 122608163454984))) (node (node (node (lf 42333143932939) (lf 1004423676470984774) (lf 42333143932939) (lf 42333143932939)) (lf 44535388921925) (lf 13872528070710259417144) (lf 7379535382582227583000)) (node (node (lf 990895282853224602) (lf 108856349327368) (lf 990895282853224602) (lf 990895282853224602)) (lf 12618104422856248573974) (lf 2105593) (lf 900822184887795756)) (node (node (lf 1433647) (lf 891813885987192852) (lf 1433647) (lf 1433647)) (lf 778331) (lf 3195211) (lf 9150593976835685220424)) (node (node (lf 12685107357) (lf 1044943972181082182) (lf 12685107357) (lf 12685107357)) (lf 2064618) (lf 3383707) (lf 6375899148))) (node (node (node (lf 1187857) (lf 127558314950736) (lf 1187857) (lf 1187857)) (lf 61028197523471) (lf 16980598971) (lf 9298140881439586730008)) (node (node (lf 1269911) (lf 1099005860212703240) (lf 1269911) (lf 1269911)) (lf 2040009) (lf 3178773) (lf 123152819290156)) (node (node (lf 12550856883) (lf 127550328799252) (lf 12550856883) (lf 12550856883)) (lf 876645) (lf 3359063) (lf 8265105228598277226574)) (node (lf 680003) (lf 1657386792662138960) (lf 7600761199080276983824) (lf 14965833748))) (node (node (node (lf 1677910035) (lf 103358119641096) (lf 1677910035) (lf 1677910035)) (lf 44535523123217) (lf 16980549821) (lf 7527055294175667142684)) (node (node (lf 15100813469) (lf 846777889042399244) (lf 15100813469) (lf 15100813469)) (lf 9224371956382669815962) (lf 3522857) (lf 9150485880549023481910)) (node (node (lf 1107986675685277862) (lf 1044928579018194986) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15638257831) (lf 3490145) (lf 1135026961187209306)) (node (lf 126457663258823) (lf 16309182643) (lf 8265042144118633463824) (lf 1099000915765919782)))) (node (node (node (node (lf 1677795335) (lf 122608834625604) (lf 1677795335) (lf 1677795335)) (lf 99740291233317385855918146) (lf 16712130743) (lf 8043483061248158040088)) (node (node (lf 14698127515) (lf 97861903990792) (lf 14698127515) (lf 14698127515)) (lf 12470404365078690807826) (lf 1958111) (lf 981870488190664732)) (node (node (lf 1333122668064718856) (lf 846767993437601812) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 16980386013) (lf 3178821) (lf 7896134315027861192776)) (node (node (lf 1126003273486450858) (lf 103359462277180) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1925227) (lf 3449251) (lf 122609103093768))) (node (node (node (lf 42334217805837) (lf 111057050402890) (lf 42334217805837) (lf 42334217805837)) (lf 42336231399437) (lf 17249018101) (lf 8265042148516679974936)) (node (node (lf 270351) (lf 127550328700936) (lf 270351) (lf 270351)) (lf 9076798001593970114710) (lf 3219847) (lf 1008916274136809516)) (node (node (lf 11745452199) (lf 1098979471933243412) (lf 11745452199) (lf 11745452199)) (lf 1827035) (lf 3359055) (lf 9298276015816687157320)) (node (node (lf 16980091037) (lf 1099005860212703312) (lf 16980091037) (lf 16980091037)) (lf 1957999) (lf 5756068777307456864272) (lf 115455096930316))) (node (node (node (lf 10035389081661512728588) (lf 1044950569250971730) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 113813078204559) (lf 16846250171) (lf 9298275989428408090648)) (node (node (lf 1826967) (lf 103358119706636) (lf 1826967) (lf 1826967)) (lf 1117015867253129368) (lf 3375385) (lf 7379517380278345973806)) (node (node (lf 1515699) (lf 828753595465138214) (lf 1515699) (lf 1515699)) (lf 1925351) (lf 3359067) (lf 9150593980134220103758)) (node (lf 1459221259681833026) (lf 7852679251) (lf 9297861653864642740240) (lf 14965932052))) (node (node (node (lf 5838921751) (lf 127550328242184) (lf 5838921751) (lf 5838921751)) (lf 53331750395977) (lf 1056879) (lf 7600959364060951412764)) (node (node (lf 15100813457) (lf 945857082320945164) (lf 15100813457) (lf 15100813457)) (lf 53332555816989) (lf 3506477) (lf 7527172404258653405242)) (node (node (lf 3825655833) (lf 1098976173398458418) (lf 3825655833) (lf 3825655833)) (lf 16577781927) (lf 3260771) (lf 9298276029010826690656)) (node (lf 44535120453701) (lf 1675405039932162148) (lf 8265060158517142978576) (lf 1004418177570586674)))) (node (node (node (node (lf 4899151881) (lf 14965932100) (lf 4899151881) (lf 4899151881)) (lf 129206509478091) (lf 16577781943) (lf 900803493190008856)) (node (node (lf 51129237069845) (lf 101160438923272) (lf 51129237069845) (lf 51129237069845)) (lf 16309248211) (lf 8658067553) (lf 1116978477548830748)) (node (node (lf 90068884532266470469812234) (lf 93463857414164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 139103322218653) (lf 3293509) (lf 9298086864632337252424)) (node (node (lf 1548349) (lf 1098981670956695612) (lf 1548349) (lf 1548349)) (lf 2056427) (lf 3187075) (lf 122610311200776))) (node (node (node (lf 1171471) (lf 1004423676739420234) (lf 1171471) (lf 1171471)) (lf 100344237589254090412032012) (lf 16712016057) (lf 9298077831044803428376)) (node (node (lf 188431) (lf 111056043720712) (lf 188431) (lf 188431)) (lf 1761433) (lf 3211529) (lf 963882476215304236)) (node (node (lf 16040452263) (lf 103359462211604) (lf 16040452263) (lf 16040452263)) (lf 12987084341976450695248) (lf 3244369) (lf 8043744298613848326220)) (node (lf 1548473) (lf 16040943823) (lf 7526956208386795044880) (lf 127550328922124))) (node (node (node (lf 3422724115) (lf 1098999263142862940) (lf 3422724115) (lf 3422724115)) (lf 1071978770998050958) (lf 14020102025499227422780) (lf 918820090991181852)) (node (node (lf 2214830097) (lf 828753594659684364) (lf 2214830097) (lf 2214830097)) (lf 104576584825608357357895706) (lf 3375389) (lf 8043681231726390607918)) (node (node (lf 1548473) (lf 8560136018197622521894) (lf 1548473) (lf 1548473)) (lf 7852597349) (lf 3539291) (lf 8265123247394833252438)) (node (lf 98531217821735768226848834) (lf 7718199347) (lf 1008885487811002384) (lf 134148203995156))) (node (node (node (lf 1253401) (lf 103358119706632) (lf 1253401) (lf 1253401)) (lf 53331750395921) (lf 974943) (lf 9150485866255372320796)) (node (node (lf 417827) (lf 103359462211596) (lf 417827) (lf 417827)) (lf 53332555702301) (lf 3162419) (lf 900822187572265018)) (node (node (lf 1515703) (lf 9003001997752602951730) (lf 1515703) (lf 1515703)) (lf 7584161895) (lf 3441009) (lf 122608163479612)) (node (lf 44535120453641) (lf 2007283) (lf 927820695592353808) (lf 1004411580903374904)))) (node (node (node (node (lf 2885804043) (lf 127550328922180) (lf 2885804043) (lf 2885804043)) (lf 128656686547147) (lf 66528440393833) (lf 1116976278525018136)) (node (node (lf 85837127663781805736280084) (lf 103359462211592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 2007261) (lf 17249050873) (lf 927841584031383596)) (node (node (lf 128655344124075) (lf 97861903990804) (lf 128655344124075) (lf 128655344124075)) (lf 139103053652125) (lf 3227975) (lf 8265123239698251857992)) (node (node (lf 68723570745373) (lf 120952453726276) (lf 68723570745373) (lf 68723570745373)) (lf 16846250155) (lf 3416479) (lf 14965440524))) (node (node (node (lf 5301723143) (lf 115455096930384) (lf 5301723143) (lf 5301723143)) (lf 1695823) (lf 8255135803) (lf 9298086838244058185752)) (node (node (lf 1319067) (lf 127550328799240) (lf 1319067) (lf 1319067)) (lf 14430052505) (lf 3326221) (lf 113257214492716)) (node (node (lf 1425552) (lf 127550328700948) (lf 1425552) (lf 1425552)) (lf 12987084341976450596896) (lf 3227987) (lf 1008918474234003532)) (node (lf 140750106329248) (lf 16040714415) (lf 9297843639466133225488) (lf 122606686879764))) (node (node (node (lf 1243008891927830546) (lf 1342275592) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 53331750412365) (lf 17249050869) (lf 1008892084880769052)) (node (node (lf 6509830161) (lf 1044926379994693644) (lf 6509830161) (lf 6509830161)) (lf 9224371956933029675210) (lf 3440927) (lf 7379535399074901999670)) (node (node (lf 93696104730989123407855638) (lf 1044926379995037734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6912794663) (lf 3375457) (lf 9150593984532266614870)) (node (lf 127007486189767) (lf 16577880275) (lf 7527172381168909221904) (lf 122606687125542))) (node (node (node (lf 10330320810210796666888) (lf 134148203380744) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 62127843385361) (lf 2105591) (lf 8043699236229295472668)) (node (node (lf 126456052433063) (lf 127550328700940) (lf 126456052433063) (lf 126456052433063)) (lf 15101305051) (lf 3424567) (lf 9298167921729048674362)) (node (node (lf 2039993) (lf 909828284765208632) (lf 2039993) (lf 2039993)) (lf 7584161865) (lf 3539313) (lf 14965440520)) (node (lf 57729259970569) (lf 2023543) (lf 9298140877041540218896) (lf 1099000916973879352))))) (node (node (node (node (node (lf 4764803079) (lf 1004423675799896124) (lf 4764803079) (lf 4764803079)) (lf 50033081294923) (lf 16712130803) (lf 702645107706527768)) (node (node (lf 6107144219) (lf 93463857414152) (lf 6107144219) (lf 6107144219)) (lf 1728595) (lf 2056415) (lf 8043708243428550230044)) (node (node (lf 7046750217) (lf 127550328799244) (lf 7046750217) (lf 7046750217)) (lf 14832853149) (lf 3522875) (lf 8265060189303468556360)) (node (node (lf 103916399583387) (lf 1044936275599687736) (lf 103916399583387) (lf 103916399583387)) (lf 15638249672) (lf 3375481) (lf 6375899144))) (node (node (node (lf 24740957921293) (lf 1044957722384859206) (lf 24740957921293) (lf 24740957921293)) (lf 51132727140427) (lf 16712130793) (lf 8264979098121896673304)) (node (node (lf 990895282853224602) (lf 5369266184) (lf 990895282853224602) (lf 990895282853224602)) (lf 14430134471) (lf 2105569) (lf 102262098051116)) (node (node (lf 11142328850567594852390) (lf 909828284765110292) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 778327) (lf 3260747) (lf 9298167929425630068808)) (node (node (lf 16980091067) (lf 1044946171204337738) (lf 16980091067) (lf 16980091067)) (lf 1917132) (lf 3441023) (lf 14965833740))) (node (node (node (lf 44531361898505) (lf 134148203995216) (lf 44531361898505) (lf 44531361898505)) (lf 100949364644900102929465358) (lf 16846315739) (lf 1008889886931681304)) (node (node (lf 1269903) (lf 93461307097100) (lf 1269903) (lf 1269903)) (lf 1646745) (lf 3277077) (lf 1117015860944044076)) (node (node (lf 16308953267) (lf 134148203872276) (lf 16308953267) (lf 16308953267)) (lf 942181) (lf 3424599) (lf 963883577471844430)) (node (lf 11953940561512800755778) (lf 1657395039200723024) (lf 8043483056850111528976) (lf 122608834625556))) (node (node (node (lf 1677910023) (lf 4563501064) (lf 1677910023) (lf 1677910023)) (lf 62128917192783) (lf 16980353213) (lf 7379535384781250838556)) (node (node (lf 10805780625) (lf 101159633616908) (lf 10805780625) (lf 10805780625)) (lf 1810525) (lf 3162411) (lf 9298059833138968330294)) (node (node (lf 1107986675685277846) (lf 8560181056392919564330) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16040911047) (lf 3514795) (lf 9298276025712291807322)) (node (lf 126458200129735) (lf 2007157) (lf 900799097828081680) (lf 1004423674591936554)))) (node (node (node (node (lf 1677860873) (lf 111057050353732) (lf 1677860873) (lf 1677860873)) (lf 99739700883462732043010058) (lf 16577880279) (lf 8264843990133075312664)) (node (node (lf 14698373275) (lf 1098976173398310920) (lf 14698373275) (lf 14698373275)) (lf 12470512451469747699730) (lf 1153058960071049438) (lf 9150566931048665137180)) (node (node (lf 162734700691464) (lf 1098969576328445972) (lf 162734700691464) (lf 162734700691464)) (lf 15101304989) (lf 3195205) (lf 8265069196502723313736)) (node (node (lf 1126003273486450842) (lf 1044938474622844988) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7449960523) (lf 3473785) (lf 14965932040))) (node (node (node (lf 9887797112474236461066) (lf 122609103142986) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 51132727140421) (lf 16712114409) (lf 900803495874592792)) (node (node (lf 778273) (lf 134148203773960) (lf 778273) (lf 778273)) (lf 1843415) (lf 3260675) (lf 109958679560236)) (node (node (lf 11745452175) (lf 103358656905236) (lf 11745452175) (lf 11745452175)) (lf 1827031) (lf 3490127) (lf 7896134317226884448332)) (node (lf 516155) (lf 7584211023) (lf 684626311150501904) (lf 122609640030220))) (node (node (node (lf 10035389081661512728584) (lf 1044957723190165586) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 131405532717199) (lf 16846119099) (lf 783712100156801052)) (node (node (lf 1826959) (lf 5368872972) (lf 1826959) (lf 1826959)) (lf 51133398278219) (lf 3424537) (lf 7379535394676855488558)) (node (node (lf 1548467) (lf 828753596270444582) (lf 1548467) (lf 1548467)) (lf 1990887) (lf 3391835) (lf 9298167932724164952142)) (node (lf 1459221259950268482) (lf 7852679219) (lf 900799095143497744) (lf 122609640030228))) (node (node (node (lf 12282175639) (lf 134148203315208) (lf 12282175639) (lf 12282175639)) (lf 62127843418185) (lf 1056863) (lf 8043681221830785957916)) (node (node (lf 1843361) (lf 1044936275599491084) (lf 1843361) (lf 1843361)) (lf 68725718605901) (lf 3359023) (lf 7600959380553625829434)) (node (node (lf 8120639543) (lf 9002902918560800620594) (lf 8120639543) (lf 8120639543)) (lf 15503777959) (lf 3309923) (lf 1135043453861691504)) (node (lf 57729259987013) (lf 1675407238955417700) (lf 918813496337596432) (lf 1004423675128807474)))) (node (node (node (node (lf 9740205143287027277830) (lf 115455096930372) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 129207314784459) (lf 16577650871) (lf 927825091356885016)) (node (node (lf 51129505521685) (lf 1044936275599491080) (lf 51129505521685) (lf 51129505521685)) (lf 133055538446547) (lf 8658034801) (lf 1134992876326748188)) (node (node (lf 12483674283) (lf 1044928579017981972) (lf 12483674283) (lf 12483674283)) (lf 16980353229) (lf 3342661) (lf 8043744296414825070664)) (node (node (lf 33539064438813) (lf 108857020432452) (lf 33539064438813) (lf 33539064438813)) (lf 1925323) (lf 3219847) (lf 127550328922120))) (node (node (node (lf 3154255887) (lf 1044946171204460618) (lf 3154255887) (lf 3154255887)) (lf 12249052440094493458444) (lf 9445854497302812360888) (lf 7896134288639582126104)) (node (node (lf 778263) (lf 1044946171204288520) (lf 778263) (lf 778263)) (lf 15101255881) (lf 3326217) (lf 1008918473160097836)) (node (node (lf 131403384971407) (lf 1044938474622779412) (lf 131403384971407) (lf 131403384971407)) (lf 12986944728738600452128) (lf 3260753) (lf 8265105227498765598796)) (node (lf 2105533) (lf 16040943791) (lf 8264825971336519286800) (lf 127558314950668))) (node (node (node (lf 5570207763) (lf 1099000919389798492) (lf 5570207763) (lf 5570207763)) (lf 1071978770998018190) (lf 16980599029) (lf 927827290380140572)) (node (node (lf 6509830173) (lf 846767993437601804) (lf 6509830173) (lf 6509830173)) (lf 121510733439179) (lf 3391773) (lf 8265042160611307880494)) (node (node (lf 2007225) (lf 909818389160558630) (lf 2007225) (lf 2007225)) (lf 7047258181) (lf 3244381) (lf 981902374027870294)) (node (lf 98531217785703672605851654) (lf 16577896691) (lf 79172353753104) (lf 134155384815636))) (node (node (node (lf 13745439023113) (lf 4563566600) (lf 13745439023113) (lf 13745439023113)) (lf 62127843418129) (lf 909407) (lf 9298059818845317169180)) (node (node (lf 3691372583) (lf 1044938474622779404) (lf 3691372583) (lf 3691372583)) (lf 68725987057693) (lf 3277107) (lf 9298059835337991585850)) (node (node (lf 12416639129) (lf 9003056040948131495986) (lf 12416639129) (lf 12416639129)) (lf 7584161893) (lf 3457393) (lf 122608834625599)) (node (lf 57729259986953) (lf 16980582645) (lf 9150512881256066826256) (lf 122607895183416)))) (node (node (node (node (lf 5033287691) (lf 127558314950724) (lf 5033287691) (lf 5033287691)) (lf 128657491853515) (lf 70926621122665) (lf 7379481339386699038744)) (node (node (lf 85837127663781805736280076) (lf 990895278289027080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16376365266) (lf 17249050849) (lf 1008906378532012076)) (node (node (lf 33538124898317) (lf 1098976173398310932) (lf 33538124898317) (lf 33538124898317)) (lf 9298167940976811278492) (lf 3260743) (lf 981894677446475848)) (node (node (lf 1548475) (lf 127550328799300) (lf 1548475) (lf 1548475)) (lf 15772246187) (lf 3506557) (lf 122607492284428))) (node (node (node (lf 5301985295) (lf 122609640030288) (lf 5301985295) (lf 5301985295)) (lf 44535523139655) (lf 16980599027) (lf 8265105198911463276568)) (node (node (lf 1319063) (lf 134148203872264) (lf 1319063) (lf 1319063)) (lf 1843401) (lf 3457297) (lf 1008923970718318636)) (node (node (lf 1466419) (lf 134148203773972) (lf 1466419) (lf 1466419)) (lf 17248821469) (lf 3277139) (lf 9298167931624653324364)) (node (lf 565315) (lf 1076488969238724782) (lf 702640709660016656) (lf 122606955347988))) (node (node (node (lf 151734215417874) (lf 91262015340552) (lf 151734215417874) (lf 151734215417874)) (lf 62127843434573) (lf 17249050845) (lf 85769423519772)) (node (node (lf 10805813401) (lf 846774590507466764) (lf 10805813401) (lf 10805813401)) (lf 8191345281055680184474) (lf 3490079) (lf 8264979114614571089974)) (node (node (lf 93696104730989123407757334) (lf 9002812842170206535722) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040927463) (lf 3408225) (lf 9298167937122211463254)) (node (lf 127008023109831) (lf 16577880243) (lf 7600959357463881646096) (lf 122606687223846))) (node (node (node (lf 10330428900450345598996) (lf 846767993437601800) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 62128917192721) (lf 2105583) (lf 8265060165114212745244)) (node (node (lf 15436464295) (lf 108857020432396) (lf 15436464295) (lf 15436464295)) (lf 123709890977997) (lf 3506487) (lf 9298276008120105762874)) (node (node (lf 16711622809) (lf 101160439021624) (lf 16711622809) (lf 16711622809)) (lf 8121032777) (lf 3178869) (lf 122606686879752)) (node (lf 57729796874249) (lf 8121147479) (lf 1008885488885170192) (lf 122608163520572))))))
set_option maxRecDepth 524288 in
private def p15101 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4bc0c84a6d8052035413a89b789de01364db804c94d7004404045978672165c22940b9822202e2534c29309060b82533c08b0149299618c80c501bd298e202815c94c3084c530457d81aa009c2be4a6188f611fc52fc2e314bb031c4dd44d989b2027a52cc0c705c5293e018854f897a145a27bc1db04a111b607784a708d9045e08c8117073e293a076c0ed0a350c461888340895f08e412a40678a9e157a032c06700ca050427b84ae881f02140cd8a58814f023405343df881e123a1d9c3df091d04a61d9812889df0bdc24a828e8257158c2b884bf0aba13bc01b83b113b204ac083804e94b7021452cc43b030911e623c85470549039624f80e494af00440274a55893e0c4451649e9802227a2529c0cb0105294621e820705a928de17b80d704fe009c4f38a370ac602cc25f804c949f023c17144d989b21682526c08905a9292e1b280fe949301ac0404a47811a0b8a522c36f03cd290e06380529483021c178843905a928fe284859e947b0df418a4a3781ae28da06fc0df014528ee1098254939715cc2778503139604a205cc43b08aa02e42cc84ef025128e6076846d86160d021e5c08f089e0b8a1e2c59f0aca0ce218ac3cb08da0f12072c31501c928de4f389dd93ba027a51ac4bf009d28ce4ed83c89463021404f4a2f813e27741474a2d81da0d0203ec0b500f927a602884bf0ac60cf24edc5a5067903960728340939702cc0c245a7887611522d2c5650af5130e261804e8b470d8c1c4459d8a7e144a2cdc43905a5165e2b7855e8b2b10e422a458d83d2080a2c2c4950672157c2b784548afb01341e384c3898615f22c0c359144115e621c850a8aef00e40274567892a156e17b83388aa70c8c4e541cb837e072a095c1b30255146e19589e88a170c944ed433b8382146a094c1b30251044e0798112851f0c8c19d41d5838207520ecc1c103b1057e0d8815e8423070c10841278366049a0a1c0f5028507160e2828e83af07040eb428b838a0a2a146c1c505190b5619282d4848f0ca412344dd8a161372283c50b0a0d1406285850089cb142c27244c38a16130a05dc567017514ae2b3852a8a5f159c29745098ace154a260c5670981134e2b384d28007142400144bd8a1212f225bc509096d13ee28484fa8977156c25d45418ab615022b8c5790aed13ce2bc84f28a8f16342a3456f8b3a166a2a7c59d0a9d14a62ce852889d71674275456b8b4a15aa259c5a5096515362d2854c8a8b16942a2452d8b4a14b2281c5a50a0515b62b885808ab315c42ac45578b0a155a29ac5850a6914ce2cb853289c3165427044a98b2a12a229cc5950a7111e62d384788ad7168c23c434b8ada0d2a270c56b0695137e2b7834a8177137c05d44dd89c202ea26dc4dd017512ce26d80ba800712cc00144af895e000a254c4a90005060e0d78182830b06bc0c242d3864a0b4a151c32705450a9619382a484930ca4124473184de1cc2107c1c3041d08360e1820c85230714148433986460ce219ac32306690cde1918336940705ec50149e781ba279a515c3e5052d273e0df89ce815706bc05542598662096216ec32d05b9094e198825284a30cc412842578662095a156c32f05590b9619682e485c30cb417042df865a0b7a171c32d05c50d061958340945301fc513c561099f163426749df86de277a512c9f30399288e02b8a0c89c7163427144ff89fe15262b3854889fb163427e4a2187da073428ac5150b05287e02a8a0c825f04bc08c4a1d8992160a50dc36d06ca10da50cc36f03d107360df81cc942f0d9408044d98a161362073c0e701052856222818c867b0c8c19e4a138ac2162e2c6858a94232284436809910f5283e1b28384941b06fc02f89f30399282e06180cd010528261b68369091d050607a8140940f11140c74a05894206f2501c0e9140306ac0de412b806e04aa4ffc445032127de1cf811a822b27dc08a49fd87760edc1a9411581e6006408a49fb8bba19ac01386a893f307f41ab81cc93ef139c25c45158ab61452264c55b099127d60b983ec93e7145c265c509099527c61b7810093df0d9422049ed819604e24f5c4a701de06f24f4c4a70681279e191849b04fe0cea4f2c4f5098910ce220849d091d10a62148433091d13d62ca84f493c70104029415d836205720e5c1cb002e12d625a850e93c3010c0f449df826a03fa277c5a509dd27762af84d78b3a135a220c441087e0d4a4edc08705a927661d883c884ab0cc4021825493af0e5c1d345658ace1592055c43d0112060a054c0a9017a02aa4eac05500c112d62cb84b493a715142d284cc838f06fc0e341cf837e073a258c4b10b020fba4e8c41700e2059a4e7c359039d273602b80609397035c05d833909b616942ae44c78ae2131a4e4c06b07fe271e0408425138b134c2b385909387109c218848e9383270449c8157124127060ac8155125926fe0ac814f123d1136226818c84ab0ef412a49bd86620ef412c49bb86620952290c55b0a41148e23c83c90b4616942b945198b2a148a255c4ab0a31139e2ca84e6937312b4292453f896214fa28dc35b03ad13de25884f6895b12b428d49b78ac612fe2bc84be846f00ac11b40b9817202cc21d818508aa26d628185a50b3126ce383827f0bb91cc613c82630e6126c639182750bcd26be137827304be1c3a0e4c1bf0391) (q (ReplayFast.packedGroup 6 0x13fa1f2c05700aa1dfc3b283e50eed1dfe197832d00ae0a5c3b24779865e0cb41e683cf0eca28ac3bbc32f06621de223cc057038a017c14883ed07de01ac20f843908f11dc619783310eee28643b847798fd628643ec4765865e0cc43f08a1910451a5e19783310f1628643bf4687865e0cc43fa8a190fb519263d087a68c8b191434b43478f3a0cb41988221068d19163b282ed0ed5002e11f800a8bc307f40e345558732046a2a8c54f038d0d1e00f87c900360d1c3e28357045a07bc0e3850d095614643e6823f001608443de83910f7e04b60968a72868f007c3e38331065e0d1a258c4d70abe0ce21a3ca190f7a041c3be42cf8fba286440641cf83a2080a094c32f06621f9450c882a80bb1f8c50c8824807b0e641d2401f8fa6207c00f82cf10a600f414d884f00ba073c28b84cb0251017600f805d059e0a6c427805710a600f440f8347052214fc28985e103910b3e14e801e80bb007c02e829d10a5017602e801f065e0cb416784b080bb007c197832d00ba12c642783db052d017641c84b100ba214a258c5e1103e00f40e4851709961f4c094c7b70136273201ec81f044608ac094400b80160d740eb401f903e007c111803c803f207c42d8359039e144c2b68551079a0fb442d85510fa60a1c258801f053d142606d849906720e3e509842480bb08e4541401f85ce01741e68359039e143429c8057038a0ffc03585130ada145c26585190ef20c844e683ef01a610e4248801f02e61092121c14f0379007e04385910b0e142405d856b0a16007c121838f04211546258885b06b2073c289856d0a1a13d428b805d0ef20cbc190832d109e28ac3f887d30a0f0f3c2658359037e275402a83ef07da034c04383d30286050417882d3033601a42a8855509fa141c26e8a7d0012296a258c85b06b2073c289856d0a2e132c28684f5037e01743bc832f065a12c44278a2b0fe203d41e7829910a61f4c4ea805507da034c04a814109b60bdc1f744db86560cbc190832d06621d543a4806d0c2e00ec2a384da8963216c1ac81cf0a1a14e41e6829100ae1f4a1f1c06b01b61254514833883c705cc4e440df8962144a02ec7b70c92017414d884e80bb0a74429864510720b3c02e80c901be0f8c197832d06621f4c04d82c70d0e19bc0e981e3104d1e8e11681ce8c93216c197832d0fa619243d18a2b0fe2207c02a86348f47216c3e98649109e015c31a881e8c93191441c822910891916196833104430e5c110463d865a0cc431bc39f0441178640f884503d607b4550882680bb17843e9829d10b60a644278057103e01741118635939e16f6551851680bb16f422885e106560cb418f80910c6a0a6414e87d3103e213c42d89cf00ae017231ac81f007b2a0c3d18838807700ec01e84a88b7b0cb419885bd150620e431b86450c7a081c31a46378fa61784231885b0bc20a6440f884f06b2015c1e686368b7b178418b8845019e0cac06183310c7a192413480530b792aae197832d14552a86197833103c52a0611981ce943b0fec234463780be28741f745e1890e120431b85e1035611a22f0c85306560cb42f0860c8c6f214c195832d0bc20fec306c60d0c6e190c17b86448c6f0bb417886488bc3030c06481a9014904a65418838807f00fc094405d93e601721f1ca81108a0f8c163863687c70cac198832f07c6178438c82690e192a0606780c300a51e8e11288448c8316941e4463786560cbc19886370c7e190413388448f431e843db479f865e0cb402b80550f5e28ac3cf47a195561e8c5408357155a1e840ab814d0f3a1eec3cf83cf00aa073428685170a2613d42658aa095572aac556c1090ef52aae0da87a095070cb4198821b872e086a540c1fd0ef5281e1d583a5072e08ea1e9c3d30876050a336c2f30846284c19c4611834e281a307ca83150219b2306c60d0c22183a521c0bd14850f461e883d503052aa604c89cc954f110c16e4aa587320e9a10ec39704392a8e265805e954315b40a189d503360fba00ec43507050026078801d0012000a54fc07b03fa283254ec07b03f628324dcc42107d912ee25d8a988a4326e410844df8a42137a28fc4b10a3d0ea61a683a895370d341d34a99803200c254bc1810d492a5602b89f5879a071227cc397074513261e78055152a050427c84f5099215fc4fa805e952b05b40b78a9380be28741f64a91854e08041b181e6951f0f5402c81c4951b15b41f644ff89fe0a922f8c5f1151a1c3c13585e4951b09fc13385de8be3179c38882690e450f8e1f1827b04c217c21f1c5f904ca1d121d9c3e307652a2e1f989fc89a70ffc03582a4896b12d40e444cd87fe01ac24c80db00fe133426985450b220a9421281d106e6080a2cbc4950b2d0c4624f83109513021421d81828a3703bc28d415f880a01b40af4a87833a044452d4a8585ee027a30bc06b07fe0a8a2b4c2670c2d140628085688e270a6c15646018c0209e41338712950709e4130868a9503099c3394a7f81ae021c17689dd93ba0ce253ec17100d210040af407180e20ab2308c2eb0c2129ee06d808094f30ffc211475182f6020a302c3190145180639482610ea117de2fb87690c0a09a43a845f78bee09fc135874c8bef180413385f694ef0ef4021825694c701b45314a7584fe1c92539c399023129c62818184949b10f45264a6f818e) (ReplayFast.packedGroup 6 0x22ca4f4c00f0c110f86007862487bb0f841ee45dd8c52003c2ee4285850a144629a851087af0f641eb848e813f03540ce8027013d102622389e8880f10242038352957312940be84fe878f0ebc13583c693b70ffc21244ff835213fa4ecc9db13b129ae06c8a6a956f0e042204a5b8936296a55ac1db14ed296e06e827f06790f761ee848e8a5f0dac24743c98be20e0a0e9c49714b5020e1d7849706f20f242ba857b0a8e074a037c06f0105074e29781d295670de42124ab1869a0e9226cc0d5033a009c26c4a55872a0e92214c34d072a10a41c249998ec21dac1788690834f11140d3415d82e2057239ec44313310dbe1b780fe8cdb1244336406580d20192399c37b06fe1c8c38f82ed0ce51cc624c833884b71cf4398825b04c21cca4e2c35f077d1d2e4fb823a8e7b1cc439e825b8e6209b412d874a8ddb0be42ab851084bf1bbc376825f0de9217e0b4814a883b1abc20e86ac8fc321b4082885e8bdf2a840be85f501d606ac4e28393090a11fc2448a3713c617bc1d38a550fc12abe1e2862e90d321a40f7886c8c970dfc1be864a8e031c043844aad8cbe2a8e1338656954303ac0d58a04938b04ec07589e313892a7e02b835914192a261b480fe943b06ac50e49c58726280c1df877113892a161e683ee935f0d7c1c3495d935e1c1a4a7c94f0212040c4ae494f930e041c4a74895930e253c083889494ff25fc44a81fd130d263612e87108e830dfc1be87408a0b24f40fd887a89e713cc450889903f22272279c4f303fe07f44c644f3931e07ec4c941a7834e064201fc50509e600fa52dc379079126be4d787228e03099c38047e18fc2287241cc83914a3169418a41278222049a480c1f112011efe3df83c2948f084c1294a37817e032c029476986f20f0a300c6010ed21d341318724930708b44c14a2f85e60a3a4dac0dd00520bd4517455b8922156a207c9b5081d28ce1c983a2871f12641ff838e94630514518818e9443037424c827b071d0f161e28a210c590f1613c82630c710a9617b83c48493097c34441d387fe074c12482a48eff0e6c08c406d80da1dfa055c13f015528c6062816694570c0c16e4a2989220bcc19c49b5936a169a3bfc2ed010e154a258c2f709621dfa510c2670c55280e1a78351077d27e607f816493d30a5410982dc93a70e4c1d249c586ce080a4dcc3190151027606983390ac2157c26784d7013a01fa4d2c35f0709213e1c983a6876b0ee41da40ed861603b22a2c84f07fe15142c38424866b12541798334878b0f142d349998612291a2c4c5890845265e24c833c916700a432948b181de0c42452c4670a35174e13f85d282f305e421b45d384ce174a415c2791055216e4e98080909f01ac4274853805a0bd4429415d80d20572429c0d7032e28c2427c1d307fe0a922c4c56f0b11211624d833c9073126c19a482b86f22092124c0b50491209e20081710849209624d8a32903f098c13c86ba901b0a4c16647f180ae07123f5c081138a108a3f1c2790ba9136604384d90b2902c621a838a813b02c404e47e1859a0a6415647df89320e3a3edc4990fb3036c19e4187830e046a1c7c38f06791f4e20084248f9309a435e47bf8b1615d20a1c3cf00aa050a3dec055083d1ede06c89e88f430d544dc477f81ae2a123b8c35f0ee11d9613d87648a97035c2a5447985da11e23a8c0e90ea11de60448a50882f067451b4071882e01c23bbc19b151113be06b84ee8bff06fc4fc45f58942280a2f0c3570bc117c61af8361091d0576200815c84cb09942f845f3811a0b82132c5f50be6099413e874a8be717d42f982630bfd1dc61c983528beb09ec13c82610be917be1b381e48bdb17b413d827904da17ba2f6c7710bfe09bc2f6477184fa09c439e476584ea09fc38446ab8eee1aac3b881f70ec91aae3bb86ab114e07cc45647778ef21dc43bb87648ef31aac45247778ee207fc4cb47658eca267a3b8c1fb03fa07c44d2476583fe07d44cc46ab8d5622f40f788b08d5707e40f688b28d2f0dbc2204071853601c22a5c2ed06710ed61da83528a0f00e413583af049113fe07181bc88f3021c23c44db81ae027223cc0d7013d107e1e78140883b099c355440580ae01543f643e593e601821e0c5450b0d057e1a883a482530fe41664097893229fa04ac09506ae0b3a04ac0970eca0a6c04b876506620cbc0af8a19059e06fc34b89f90a2615b428b850d03fa0dcc1a3809505321f8a04bc2cf037e1a5c4fc850d02521ddc29c84f503fa0dcc1a383e5080a01ec04b412982a60a1c198832f02be286416781bf0d2e27e428785330a2615b428b84cb0a1a14e40fe8373068e0f943b8832b06420cb40948095053e1de40e2829109b601e403b8a21139a0fbc20f841d0122021c2288479054a0c7c2a5854504461f7c26e855d0782011c19c828489b70b3c34b81fd06e610141a3415f859e06fc34b89f90a2615b428b850d03fa0dcc1a383e509fe025441282990eca057c3bb8a0d0d2e0dcc1a3807b029a1a1a0afc1bf13f2143429c84f503fa2a7c506809780ee057a04ac129099613d416781bf07ca1dc41978321065a0b9c14f828714561de43bb80f513aa288450683ef0282025404b850705ee136a27fc2cf0d2e07f41b98347080a01ec0ab8686880b0f9450642cf865e0cc4167415f87aa05040e2815f080a))) (q (q (ReplayFast.packedGroup 6 0x77e22e83a283ab094412689ba81970b9415c811d0642083c06581df04960f5c29240cb823a0fd419f82b903aa0c94191820f023a0ed412b80cb008217ec156871d04e21ce410a835308261c4a156c2b10571093e158871c841f0ae408e824f041e09441ed83b4849f04741fa83b50646075419f83250572076c38e89bb008217ec13e876083ab0ae4127829303a9093e15c82b7018e093c53482ac856f0ae408e8295056e0f6429242b785720c8414982e1018a0adc24782ab04ad0ae619f811d064a0c9c191875505f20ae43af83f308860ed452f821906a60d0c180825686870c8c193833f023a0ae43af83250eaa0be422180c705360b8215cc2f9067e0c8c19383250eaa1d6c1a182b90812084c1da8a5d07950ae619f832706461d6c228873704ee17e402082b9067e0c8c1938451064a1d5410c83a286870c9419183270eaa0ee41a182130e6e09bc13b87190bf207742984343864a0c8c1938755068604721e5c44706a6086417143438536075217cc33f064e0c8c192875506061cdc182875b04ee17e402084f905710b9614e811c85bf023c227818e82ff05fc07481bc85b707ec0fa880a85b30d0c16c881c855b032c190848f055a077c22342ad855a0b6c12842dd82e21faa15cca3313750a561dc81df04ad085e10b8a2a849b031c12682e4843f07741dc8256841f0944129848901960ab2106c25104a6121452c41d585ba0b7c2428a5c823b0cfc10f8329064e0c8c0ea820f023a1d143a78293060a2a9a08ec33f041a0c9c19182950a4e047214ac2b50566087c158820f0a6e083c19f880d03aa087c1068321064611fc24282dd07920c0c18285410e7d083e19f820d064a0c9c191875505620a520eac33f041a0c9419181d50562083c14ac71d056a0acc32182f90ec5083e19f81d5056208341948323041e1c3c15a82b30c720be43a6420f843e075429b821f03aa1144242829305ba0c0c51941d5867e087c10681d506520c9419383230eaa1d1408e82c50eba0fac1078485076a0a5415c82e5018e094a107c32706460cfc08e83290e8a0c943aa821f041a07544dd8251018e077415c820f052a0b8c1ca8352823b0c9c191833f043e0ca43a282550db60c943aa820d0e3215644dd8251008217e40f38271069a0d8c39b830307961be408e85110fd11566193832306521d141928755090a0ed43ad829504de0b741818736867f0afc19f4541906e089440e420f83d608340ea82010572083c40e433f855e146c17e8325064e1c5c19f830b0e690cfe1938325067d14de12889bb054e077c06382e5088f111c2258352843f087c4eb4527858e0b1431f875d02e611d423784250b1e15c423b846f064e0c8c1e1875a89ef0c9c194826f0e8d087e27b82130a4e087c19383290646146c3a24527855e149c27b821306520c8c159874c8a4f0ac427b82af041a0c8c10983290e1e0ad417c863889ef087c27b82af0a4d14d61ac8a808a4f0c941918527043e13dc10682b50562190c19183250ec61c7417cc01505f114c602082568a4f087c15984f7864a0c9c191851b0ea90be60b982f8857307ac100881d109a0d6415c433f84de1d5a180c3210a5d0bee1b1825685f311d405780b708de271a15bc48904960ab210fc2b7072e08e410f428b86520c94191828a85b307ec3cb42b786060c1427c428b855e1d22106c20d05f208ec11181d5056e1e9440782d70a4e14fc1458299102d0ade10682f90476088c0ea835503f2071c286853905160c040fc82d9056d0be610682fb03aa07e41aa8223038e143c29982390a62088c0fc832303aa0d540e385130ab20e5c19282f885f7083411c8223064a0c8c3d288190f0e13dc29b8559067e0bea17cc2f908a20e92298c7b10f2613de194832303fe13da292c39706a5147629a851c8a23044435f44f780920a02106c343041a144216cc2d905ad08360ea820d045e08944eb883306aa0ae415bc29910610aa62a08582841b0754194832706460adc1d582a9050201141d3884f071a0e5c292820d004e27ec33c84f70cf51496192832301ca1cf439c420d86aa0ca419287a9041a0b6628c82d885530d54154451186861e9435a85310a32149416b85108d6b1ad402487868d6b0ca419182810a4b08a4288c9d7101d0d0e0fc81ff0f0d0ade19383230d6a1aa415b86b6867f026c3e1430185321eb216bc329064a1492107c329064a0b5c41b8225038e143428c820f00361ed216cc50d038d0ae60e6859d05150aa628881c685170f341928327051507560ea882104621ee20eac82105522aec194832706460ae40e3834306ae216410088290f3207543dc851d009214d414042b995760ca4191850f0a660a043cc80490f710aa63ea8abb064a0c8c15488550392144c2ac82fb01361ee2154c7d515762af442882b90a1a14641928321064e0c8c41d87050e0e1c0c16c8301067e0aa4519848e90770ca4192823910761ee4292c01b041d0ae63ea8abb157a214419483250646071c1a2835710b20ae411c883b0f7208342928533050201243cc42b9864a0c8419383230e0a1c1c38182d9067e0ae41e44abd839216741464abb904207ec3cc43d581360bea146c325064e015c146414187aa0502085c0f70fa6042c272859292cb103424741e381b2003c0f14963881610da441c96312ca07dc44148b38056) (ReplayFast.packedGroup 6 0x28c0118321065a0cc410d81550c9203240df8357053a0a640c7855903fa17fc28685170a3214e426582cf0eea20044048805045a006c1e68057043227340ef87f10c6a160425484910872034c049859500ee0ffc1a480f10b3e16642b58211012a091405d42cf813201840a68404831f1e143c8878d155227cc38140c9818603240508331065a028c011821b003e033c32487ff0f12204404c8053102a01242e28107047e0b3a08dc43502aa121c064814d031e123406780c301e6283c08d813900a604f2382c7890b021e6a381c3570f451be6051829d00451a163fe86850fad17364e7850d09ea01542e6468580f61e6a33ec07b0c6917361e787bd06b2273c31a851302e22a322dec5bd0391171e1b283868653026c19441ed83da20540f8878e86a3012412641ed83da07d43c440b7865e0cc410080b6844f17342e382eb0b91028e05182e7065a0cc40f040a385ce030c06480a3044e0b9c2438308845f0b243414227844e0cac196822f0e7e1ce4178867e845f08bc34282eb0cf908be17682f70e7508ae1a883a6844f089c541822e844f08ac1138814845f2044117882e8ab30014003809488ab124c0ce8454866b1de412e854d0aba0cd2211c175084628c40b3847b0ab11ba60be8aa083ab05640ea40ad80f602b236dc027136d027e26b809e807f044401f8a8689b30bc426c430989422872052c0e3035a023418480a489bf137c0eb429180ae0a4235fc48908fe10da261c0d90022130c0e9452f86ce14ba10dc23904351aee109858c88e308041c3446f83f20d0a152c0d70549059606b816485df0bbc2374301880211c216dc49705b505de06d830080df05dc037411d894a0472204c303081101c603887ca8d6b01c4409466d80e22102321c0710f5518fe038882c8c7b01c441e45f980e2211a152c4950549174606d866c80cb03d403245af84b625722c7c27b0f6d156e069855a8b1b01044dd4583856216322bcc0711005013613a804c8ab302fc0de40a781c6029a074c0e91409153e1098a5e876f0edc09c44ff82ea13fa2a0c1110762272c1e14423890611f40cf8423031d14de24c87d289930d6426443c193b60f0426945278e4e19c4178871c8a4b09fc13985d088ab0bdc22a451f8a3e22640fb898e8a3f07c40f788a08a230d640e64259806a096227cc48508d113de0fe896689e310340b444eb892a0ce2273c48308d111c61bf816f1441091e2388246893f127c51644dd8932152a26aca270e610cee1aa851f06751316186851a897305ac20f44b181b628a20d2c1a514cd128e53e83d9020e209a23bc47b037911d60bd89ea88df081c2bc442d8a3214343d1408b8116062a0b2c495096103160a2816502c6120c062428f83e223fa026c04d051d02e60cc80b8884702f40de441f81c606b450241e3892e0dec0f1440f8336169a205c04313790fd62068165143627e21f6c0db0ab614040ae43e588be116424743df8336103a057c08505ea065c01680ae87b70e4c1ca848e87b301a40b88a7a8797175c3e486c487730fc41a943a386d6102c0f443438462071a19fc23909f100c600c8031097212f4273851702260d140e3432984660f940e3430f80d6216c269430186fa126c13c89d885ff03744cb42f9944a018a172c2e5002600542d742e58b9e003c30a41db83b614c2037c0e900dd0b8645985ce85bb0e7c08c42db87fe2aca0bfc4a502fd0b6619783de85ab29c426a42b982ea0402099c3b3029502b61e680571525014609980fe8097012c0568050856f06c403484dc818b03140c742ad85d2081c033c28f00ce0b52145c4eb09e101b624c806c849f09d44da424b95620e12110c27f14a2279a0a0c30f0a35016602c8140841f083c47388eb044a23a2107c20f12fe08a44be420f8462260a017c231038e153c01741e1844208ea079c34d0709017620681668047210c40d820f0f661e5402480f30a2e132c25e824f0fa2078402e802300c103ce40d820f01e60722107c84304621eca079c24b1035017e0798019095101760df81e100ba215c1ac820f139e143428b851309ea132c2b6805f00c20fb404c8807029e05543f787fb02e2107a02ec1e102a605643f7880701ea026403084c5095201743ca425784d61aea127c0311532006c3f3863d1069093652781c680bb0cbc1988005000e0172125c84303f61e5210cc7a30a2a2a120f0c05700aa0782107c3cf079a07863f78aab1095077e1e68290823b05f450040cb8776123a057c0d713b901c619383250652032c038828b0e8501c603880af05fe146a05bc36303c102be03882af057e032c19483270e1a13dc397407181960ca419183270e8a0ac4038832706460ca406587450e1e0acc2d182d880e30c8c0658329064e1d1415a832301960ca40ef870f064e1d1408e83e708ea02bc05b846f0c72083c3a6807105b60b74374420f8646032c194832705661d120efc32301960ca419382b10e8907560a9818e8197083c065811d03aa0a7453041d5823a032c107847f08f60a6c0ea821903bd083e06584a706460c94107824b064e1d5415a81730c85092e19283270646092c3aa824f041e09342c78571049611dc192846f06461da43b0424d823a0f9c23a846f0845092e25380ca841f032c1078325064e0c8c3aa84a30eb1083e15780cb023a0c94191842d0ec5)) (q (ReplayFast.packedGroup 6 0x16b624085c904d61a22244c48309120b622cfca7713e2010a2cec197033a1bda28cc0dd0db50c8608f8a9885c30b844fd42ab85561062170c32105c1079e0f3851884d319742df82690cad13ae329819b0d4902de06e84ea80e701cc05b459b81ba035c2d64599832e1bfa2cac19d033219a2178c2f10ec50fce1f983528b030df436445698c3215a430d44fb89f618740b786128ae72a94427813880870ef4021452f82da05cc3724043808604e2212c52f0fc2042408188dc834f10944c040bd940a02f40d345678c4205bc31844198186007c20c4559800216f22a7ca77027914ce317837b0c6114be4778863020e2352283c3030a9d0f1e283852d0ae60f1a293c1310efd14961cb83b50b19148617885fa8a3f0d8c1c3448f891e0e9228ec0eb094a06f228cc3b504a1143e0cc85848a170e040644021922624344988021126508961188224842b117422b83da83bb077410a835284c31b1413086bc89f705cc0b686a289ef05b437544f18d620dec35744db8422115c1d2444b8e82112a24ec49d086d10f6250843c89af2abc1e2863b04c2191a245c25b091512a64cf84a9134d132e24e832a8993123c1d344b5893a11a2254c22d120d06360c688db045a256a247c34d070d123635c85250d6d122e3808706869f0d3c1c241858c1e19c40c28690890f0df41bf869489031a2c2e582690d21112e385837b0e111126340867904ce19fa201c68106f61a0a131c333080506260fd8188812b07ec04a408384c6020a0a4c4490291104624b8410855b035c2b342178896085a10dc4a10435042e0b7810a83630974156406d836201b208dc393023506364ac8957045223620a4c149031911e645d899d03fa26aa004c2ed00110b6616c80c2854b066c152447585ea0cda21ec443018510ce21988a102062552219c109020a21fa214ca3702d103f606680fc884b253408388928307149c0c1867705da1c82211c31b01510896112890281cf28dc073434381c2290c30241e993c607a2142ca7f05070a0c0ff81fb13010a0e44981f9112d08fe1a182310509002e005823f050500861c88021047e14840054415896a005a0c7c167031d104e24b842488231264248876a880b0e24558846108b6072a201c64505ee0bac34643e5939e0f8e2ce8a9487bb08441d24179894a05e21edc34901850ece1d9886903fa24021ebc49d01e10f4617b83e28793030c066834902010ece47d88fd03ee219a1c1c39508920d4a16cc2d908260d4a19ac2f30669063e0c7829e86e329dc31b4351803e07921a4c41508220d4a1a3c2b108310ce624b84990e450cc622d846101850cbe15580c2865b17bc4e941ef910607bc27b888483df07bc0f888888657101c21b4321805a00ac2e042cf8a3e0b3c4c5431f88d2120c1b8844085f310640f640c981920e92067c0cf02c208441a942d3890611ec21b42838a3a0a0a167c99103fa226a064c40701910a8e22e81668513280c3b84115822a2a62140c4f102d20d841c141c384c609843b5418584c61a220c1c2f705d619ba093c0c114a501961d8812680b3228c0248994803705140cf8422801310f406b87310aba153428581c3010e0b4c2af84d70a06158427e81af093211e426d818503060f4400d805b00ca2a3c2a98543001213ec53e8058842f0a4c10b42458b2a28fc2cd4243833e11d20c4c23106a102de0c480b6848327544f98510843711140d1846882f310340bc421993de295200fc01f0a5d084600f83da83db007c1f241df803e270a099c01f0265032e00f80ca8397007c1e4418f803e0f720b3c01f07ad046e00f842881e3007c4b240d1803e17c2067c01f0765033600f8a088193007c21940c3803e123a05bc01f01a1028e1448403054502560248231039501e621a802381e60e9a00fc01f01460a64011406186b2287a00fc095003e1fe437c8095003e1ff41e680c90f0602dc0f587f30f820d642c0851100ae14342898a0d0a7215b43f883ef092201840e88687020e0f02030c0a300460cb419586f9012a007c3fe83cd0fe60d640648783016e07ac28885130ada0fbc22887c100ae145c265806101220c7c111850d0a720a442c08491010e1fc41ff8a0d00ee01e428785330fea080c0f5877301460c841b984250fee16442b280bb0672011c1208280816f1ff4051802309020cac197848b05320b343fc841b086e0f343f980b70b0207c43fa401f8df2025405180230902122c00f82990236030c21b82c5016e040c06680cf0fc9033620d80cd0f8a1f3c3e383cd03e21602066c1030916120421b841b019a1f74067ca1b070d03361ac84c9015a208c3f681f10f5e0be40a780991009030e37c80a300460a6408d832b01920cbc16681eb031e007c04a80cf019a1204061848b00a603c402485bb02de16c4121816681e31e743d387bb0f3e03c20c7c7cd109220fc54f88148237028c0118299003e1be404a807b0d0a0d1c3e287cf016e0f343e381f102e6160200fc6f9012a1204245879b0236007c21b84210df21e6c06480a300460cac1978299059a1e440f583cd0e09046e37c879b0146008c14c8791079a02dc3c580c906560cbc08d82cd083607b4382411b8ef6028c011877d05321e443c486f90f3607ac288878f0a2e08c426585cd15521e040a7878481e30d6454e40c99416025608d8347003e) (ReplayFast.packedGroup 6 0x18e471818712be03c408f896b137e223c0c4896900f625b4031897508ce0cfc4b985fb009207ec089c5590829018e447818912d201ec04d823300c6131c28985e1039225dc0f581f10a3e25ba078c18712be06244b4888f02b6044c1968109020625dc4a58365070a086450b843101e1044e00c81ab074a0eac1c68223027a0494089897309d2012425d41878732074c4b581870aaa184401e41d3831206540ad418982aa25ac4718189023e16044af418982aa25ac48f818912ee238c04c859500820c7403c418982aa25ac44788e312da0d5c2c0895f023e00640c48972803b0d8c100801c8257102c02183bd065e2912020c0410c0e039c2df82c70586194c32e827b0cbe04ac33080410c0e039c2df80dd108a158c2b885ba825708f4020c0410ca604ac32e84f101b6197c2d88844808304ac32e8041058a19840e9865904de09a40ed8aac84df0b1433081730256197424c80db067a15842c5865f06f6104c239882483a705cc095865d01b6074c1c7837b0cbd074e0b9812b0cba126402082690cbe0dec13381d284d316fc095865d04fe197a121c06b14d504ae15f865304d204ac32782430b7e004401b80d9055e1964035817308da29ac32a84d104e228d2121c24304d30b0433042438cbe0df41578659008205cc24b854503a70f0432b81d10a6104ae095865f0582198415781e30cb104ae09d85be8083197c134812b0cc2010432983ad03a615ec2b2826f0b7e0af430382430106196415d8a5b0cb90af613785bf04d204ac33083ad0082194c0e9857b0982004406c83490aee00dc2d6426f84d204ac33083ad0082194c0e9857506f2039c30384e3002a05cc08742698082194c23f84f10cba197c13e826f0b7e28e432a412b82560b0432e412b86660b42020c59d0256010407382cb04d2197432b85c50b7d010615e80408257181c15f812a85a304ac11ec2c90c0d04ae32e812b0cc20b142d7412b8cba197c06d83ad1056194c06d82c50cbe19841bd8173056219640208aa3071d010632c8327075a08f41de865f0c9e06cc15f865d093604ac26a827f0caa16fc07380410c0e0b1433083ff06f605cc4ed8509078216442c381d10a9215ac523861705a2196a095c65f0b3a0ffc09585bf01ce181c3ed85610b160dec0b984128487195c303824302561972121c3bd0c9e06cc32f8497075a0b2c15d86530cb20de419383ff0a46090c2fa86510876198a095c657077a193c32f849701ba04ac17f45c581ba17142bb82c7001e181a2e2c4bf0ac60bfa2d7c65f09360eb432984f10fb20df432045ad8c9e0ef432b459d858a198226ac2730cbd10f6273843c80ff036c26a807e8b37046c064438393fe0e0a011c2c50045166622181e08b2b046c1d245518a3a2a8412540338aa200ca2c1c5e9004e19d21a0c4af068116060ab8555007a2a9418b821a863b0c7405445698d5e173c13f86ac89d712642b4439d873a0462136c26d09d61aa22b4c49b0d91149623987de89e313c4329450f8a4a0e9a278c2790cbd13ae35782730d590e0e558803d0705038607084f084db09b427544f194860282136c26d04de1b12275c6b704f21ae2243c0e70ad10be61158a9b05f11136243867506f619ca20cc45708ba10621d9c46108b60cc409a85f0859f110425a41ef859e07bc08f83b2849309243484149889a052226dc4db0b3a19dc0cc866689b713ac35940e782f6039a1bfc4f106fe160206fc35901bd120e4f1825a86a7120c23d84da829305241a942f18e660bc226fc547039e134a261c5950b321a62245c48b11ed0d1e16284c303760d1a261c1b5031d12a618b80bc8917219408388d6890b10ec2874469833a1612155c395055608421dcc01f08d10d1e0ba83fb1562057c1a34225844a12a2065c3b9080e032a171c89d1326041c4a94229890a0b8a112c2250451096e12d848a88230ccc2084137873604da0e0c1c109bd0d2613e84c285e30bc4349869905d61a3a0a3c147069205a44fe89ec831f166c246818f017a160c27383cb887a078212bc3cb0ba6095c2ea459b817a0c5c2c1c18f1562092c2c1429f8b361cc20c7c0bd027a29dc55a825503ba08e40af818f053d0d1e1a383dc863f128418f448d89f2274a240c4810b5a09fc24085c50b5911a61d0835285e30bc417b82ed0ecd063e27c85af0942063a05ec023017a2a6c11583ab109e110410184a102ea18d42344275891a188413a82730bad18d622f8459055607b205ec15b154a213c54d83ab094202f45028133018204f406785728b37036c2cd4137826e0462310c5d504ee1b12244c47d09110e0e1c181908b9b0dec2e6461d93c2286409c405980b223e2309c25506de18822f6c3b513750a5e2f68612831f063c14b460f8c1e18740fc81fb118918c649d894503fa21e2178c2f10ed9184e30989b104ee09cc2f245af887a0c14273448b8b5e122c139898c8c432a2412840c7818e0304050461d915e07fc4d146198e561c9c13387148823104424a849b0edd17c62f880c28c2717b44d987088c1f26b44d081fd117d13e623f84f889cf11f427345c584ce17122fdc971045a238a2f8c0cd077d173624b87bf0825172e2e581f903f622da2e5c9a703fa22d21edc9f113be0f6a114c99b045223f22e4c0d1070916f622084688b770dec18a404b8052012a2d8c5a51479)))) (q (q (q (ReplayFast.packedGroup 6 0x4020a4c46508c602a20a1c45708ba1722038c071096502c6058856904f609f4362413784fe16ea078c2d30969036622e83b880e301c407880d9053618f206cc0f1053a0a3429e85570c860c9419180d907aa19b2078c1370bf2190c31f86b506b203c209bc5f90c861ad41cb83a5072e114409b866d04720e9a09bc325064614d411986ec81e308b421682d681b3190c33682330d69011e0d48046816b0c1c2f94081802203642b08563099e12fc04080b501e104ae34b83da824704fc1f380c6804f1abc013867281e3036452b40e581b6034c33f40e190560de413c852481bf07742f640c78066056a05dca7705ba04da058c5690fc6175a048c875012224dc019810912410246019892110ea024411e40a1840204f2048c103121a285c10c8a0f07ae04d4525408b8ee21afa03cc35708dd01662ee8013002a16d2023c0e3014100ce0ab814d02aa00cc0238581012201e40f68347027a02c40be81750b3e0994045805900821134165886c80b3031c0728058811713cc045409182ae05340aa8033008e16040f68347012205f40ba813d0162167c508837f0176227443284f304ca11b417040bb81320674433886b10c221bc0fc83cf00ed022e45188990482222a03cc88d117e2274443818113aa27940a1404780f20eac0238155084501e60aa89b9008d016655883a5027a0ae41db4047808e0d1c02c822b0a1e0082023c1ed00b20e9c1cb839509922a6c02385810d5604f40dd812b03c9011e0f68059074e0e5c1d5814d02aa16040a4803302ae04f412a817d02ea05ec023825280ef037c288405983da05340aa8581029200cc0ab8347027a05f40ba817b037602c42cf82e5008e07bc0f2835100f22ac2023c34702d6022c0d780e1032e021402385e70bd217642ef8401075e1732023c579004e035402c88f311be048c47a806109da011c03b80ba81c327a42e0403382fa00ca045c34707c2176a019c03303da0d1a019c15501e20384078809102aa00742c0810b02ae018c045887510f6217443b887910e20d54019408b81e202440aa801d0b02042c0ab80630316022c468893d128a245c1ac80338462006408f80328117055400e8581029a042c07880910316022c0da818d123a245408f8a96831b0074085804903c217a20c5c8cd122624bc49b893500320d5c024802e81e305340aa801d0b02042c0c681ed02ea05ec0dc813d0b3e03c417281490316233449b89350b0601240f0c37b0bcd062e26d818b0622065c240844d1289052650a8ab1029103c643a887b10ba03c4438418d831a07840f6c1b913c600820f0c2e110ba23340dac8c9118e06040c5418d942a0ea40a4418b8bb605ec1f04121879e0d5c016410b8c62141431881ff057903c608f837e803b007421a838b134a03cc1a3853101e20e9a07bc9f705ba0b7c1b840c983f6071a016c3ef0a2a17fa010c02d01e20324075805301ee2ac40f286ab00a200d40da80e11486088c18581bb0276039c0a6817d02ea062c1d284db06920e5c2bc82e3091608ec01082e7147218640c2841d0c021244049810b068a1bd2085c0d3081e0f7c2d08111056e1b3207bc02d01e206d407b813b02ae05d419680fb062e0c7a07bc02d019206ec1a8807988b21662016c0c9061606d409d80eb15360eac03c8053029a087402881e5018e05f40ba8a150d56042c112837f089a00b424581970dba097c36780f7031903260dd813b02422a6c42780c900f208ac101817505560e9a090c1b5037603c40ab817d02ea0cb4090823b03c20e5c21e83a482430cb4101815f02420aac1d240c985a210ac10880c881e304ec08d83a5051203c41b081ed07950d2630a861f0c5618cc304803f0c490b2e08f8888821b0d2437d86e90dfa124c09d86d10762039c31381eb002a0df41e1857509c6043436f848f05950d2616286f2821b05b407b810c82630e6c0984117873a045a127c0b3049d09ce21c85e284930924139825d0d150d1637782670de50cfe24b84930e590cbe2338200864f0c34166431d8912101c166430b827629ca17fc8a513d5042e17c83ab02761b4c10087090dd205d4385844b0dc2125c08542f983560eaa05cc49301710b461c983be84c3207c13041c383861862165c3f902f1070e0e1875304f21d3a15ec87b03f221da08ac62d0b6609fc317406391a60b2c43e893f057a251c02482d11292018c496824d1272045448c812d0206243a126c1ab047b08f41254115832a047c01881250aa204f2031c87d128e012415e82cb127e05ac0a689c10b02018c48c81810032047c08a824c85a321f44a38049057a24fc2f08517097a0be449689c10b020b4217cc10910f90b461908918859721f449f81eb03fa07c44a4851f12810af649f8223045a0e9c1cb894285770c2c166428b88720bac2c2426f81ca0eaa131c263133109a617b852082df05bc27b864c82df05cc0b7862284a717d4172413784a204dc129423d8862109c1ee413182622712100c4a10311076e158802308c2116c101801f01d607a2011c4a10046057c10082c50b922694221853103c1074e1ac83ee82bf119c22f815f031303ac0de415f862e17bc15882c502ea0be2090c15f062e08aa08ac34502290196249819900c902e61d880b880cb044421d8541020a04841458064830f0bdc23440f18b360e1202eca3700b9) (ReplayFast.packedGroup 6 0x32c0c740e181421b0c23686c5019a126400486c107fe013c30d80db07822724284838f03ea0bb43578041083e0d0c1a340cd819a1b2c36486e9035605f418b8063006103363648ab9008211b436282a5001f0024360804f0c360ab42b084cf094a01ac353817d033e006c0c486a10bae05b40078a7a80fb0b04364404f85860334027806f0d41013e07385d70d8a0c0416386ae8013002415a861a80130acc36482af00120ac401981a906fe0e2c0b98987137209b2004c2af00121b2c02086c5092a0acc364855b0ac2133c27e858b009e05d403e404f80121b2c362804105661b242ad855d0a0615842c584fd099e1254027807d89461a82027c0df13a1002615980e10d920104275833301a60a8407286a101e2133c0778563097e05d400d80a115421a9c36185d700120ac435780b10b1e0044027809900f903961fd80e501e31584077c4dd01421b0a072c4fd02ba04fc0d580c681c30abc36240df827e05143bb86a681a3298c2808730819b0b2436440cb83da0622064c495049e29b2062ca7914261cc2061c46d075502fe20289af091e109c198407780ee17a205dc161030609f413140ab84ca10241da85071562111a04fc51909de02cc04f855e8143110c1828308813b125451740958c9614ca047c0ab018d022e197849e801727ac00540798922162422940778e5a1c9433a84170e5101d60318a05018227ac250800b027a0ef4162818f08ae0a8c03a821505b2106453b407587320e5c30983b680c7281406084a100c601dc03a813d0ae60e8418b807907022adc06582ce80f3050c0c7407780c62814060813d077a26ec4eb839714ee142c1a780de80c7171c50280bf050212841c3838b135e03442178062801701dc03a8a050042030409e85730742128403c8a8b09422814060813d0ae60e8403c800b040501e6195818e80ef01d45028021018204f42b983a1062e03a4250831d00ee04e406184450e9501de1dd83f3091900860108aa080eb128403a813b00ee116c0aa4075806606ac03a8079094208440a683fb02b501d603a813c80f304f409a84a108820f2203bc021040101d607c836d069a0ecc1b4807509420334031c44500c501d622b80e480e729d439440638266031a02cc31700b2018c2318451053223c447388ed079a01da02cc46708c6018c22f807300b2258c18d820100e90166045807300f2119c02c408b80f2018c23382c504020b8203cc06308ce118c18d807501ce057c1934075817a0b82039c07302be01cc03a846708c612a203ac2c500e70c5c22f845901a20e2442781de80c7117c22c81eb00c6072c1424063850a0c5c22c846303be08ac045403187ee03c200ac015139100b606d8499067a15842a384d3099e0ffc52481f70fbd005e208833c80170d4c22e816701b100160c8885e800324a4491887303f6001449583570016071c289856d1196005c4908159029e018c48d83cf005a249c0008911035600f2016c397074a11440e940019196005c4908001000a24ac43981fb06ae002c0ac8063029e246c1e780f5038e14340df839106ea138200bc00512560d5c43981fb0016071c28b84bd0092041c485812d06422442005c23111950016465800501c208f412680a1124229dc08f891102621554250844503be1722002c8731196012411881fb01c208f412680a1024a29dc018891106162a9445882568003232c1188001125621cc0fd8049000a244411e824d01422484092811f00610016439804903f600044958231025a242c00280e10a4e249405d835d0016249c1cf89f70c6e04bc047844f03be07541c5806306b2032411f80950a1a0ccc03a84ab033e076407b80c50542133403980eb0bed000603c8517097a12dc28684f503f20d5c118887301de0124485823f025a244400c8a99005e047c06b89c11242053c48d83cf005a048424a8187013a0f4c0008016805b0d5c17b802c81df041c43940e588ba030a070c36308e1020e130841c80b30fdc24e831b09cd00e6072868100b219ec04185c303c600e2041c68101c2039402c867b07fe106c20184130b22159407380eb0c16020c15f867f0fb6278c0ab40838d02038407280590cf60ffc20d8403082616442a480e70c16134c0e8866b010619e429883ad0b99038607780e480b30ac433580e501c2170c073868101de182c1bc80590b26139400a810e81c3039407782b10cd60394157867f01ba038434040e582f60ccc117860b01ca199409d81370b8503960bd86810d0605dc072417b8d060b0433f41378d0219fc52d827f0ac615c418a840306fa0396162866a80b3016433f80e501c103be0b980398072182a02cc2db055e19ea01cc5f50755004e20d804500260e14125838b06c20d7c0a18331031d004e0c0817b026e0dec07780130c5a004c02282e506f6125c09e851b03160c542bd852b00b209543158039075e15f4304831304dd01661738045040a08e411b8058831709ac13b862b095e18a2077c045117a04f4135827d04ee04543158629094e03bc1a0418186f6003c0b98033112d05ee022837b02f6003c0b98347112d05ee15f8045027a05ec12a8a77072e0e9c11c81dd074a10fc184417b826e125c31c81cf078d04de09b85a514b503f621b82d3081a03f20b0c22704d217f4176860282af09242244155819a03fa0a6c16106da)) (q (ReplayFast.packedGroup 6 0x27417980c90abe19cc2b780450342169c37a4015807e1c8c00f80a10e5600540468672808f011c050872a808f065401f8723003e01143398015802a000a022c307014d007e022801f04c900fe2f38a430142011c1d583030e5619cc09d86d900f21c443578117007e1bd42278021032101e610982290d75011e0508046803f01143b283030812084c53080ab041a2a9c221801f0526079a032c19502fd017e391867302ca1caa02dc69f04ce1a72010c021140e053c0ac80510042274c1d283970b1a2ac452a83ab061600240198a371486064c1c3813b036e079407f86ab07ba058c1fe846d01ce04ec1a482e70446022c0ca81c3030a020c03f805f034e10941818601059a00040e4809306720a8402d850d0a72019421c824513ea01e2032c6f10e3e02e436a40518042011e1a183aa805f00bc0b58a43146e039c075813b13c6014405184fb008e2a8428e84a502b2067c03286ab04060d240b6869a814728dc01780eb13c601440b58a4301ce028c28e820113d605bc023800900c3022c0738061030a067427940a3946e00bc07589e300a206dc05181eb0d560d440d58a548147002402f4065874610da02fc0eb13c604ec52180e700c2011c08e819f069205b436686e30dce019436e405182d605a40b1847d029e0622017c16b00a100660df808b008a006402f805b005d027e1858382811700cc045402181d6278c010408b8012022c028807081170e2c05f8431031101460758aa115620144029407381160eaa030c52f0acd01262e0827f0ce5007627988a1131e00cc4bd8993012223dc03d82310092044a003c007006601ca003c01d10d6029452580a5009624240518905009e233c1b2809f026a285c0038a9111fe07c403080cf11c1029646d886b020623aa051c8eb119e013c1ac809f015a288c20d81eb0b460a3a04fc03310d623ac03d88ce811b038c046860481131144061408584e617aa039c073120d003e0078114810300cc20f407f85820b2403f83c504ca034c09d80330a3a020c0cf808104ce0bdc24286ee81031c3c36b803f021901fe16082c900fe135c0bc816d0dc501fe16082c900fe00cc26b82650e46034c14581950a3901fe16482c1056601fc17b82ad01ae1584267825b09ae099438d871f027612940198a49060603f44a88107131101fe160872280fb29dc07d4075801200cc03a407391d604244354071929e22544408105117901ae004818e809f01ac126804e80d7013c002c04b0009013e4cf88a7006604244bf4005803a013450780c701e60d3c4d2838506c2013c035813d0312290c51b847b000901ae0a381390296030423b8a6e809f01341c580f3023204ec0c7404d858a123c019851d00c5012e2178143047900ee24a82f3009900b608880af10a602140cb846b05a9009603985e880470bac05b401585ee027a007c00f04f609f4323400f8b7209e42db40098012080c15881ed01d607a41b58ab106ce0cc410040098012046c01183a4801315440ed823c800f10c45074003809e186c001800900e200b400385d7009e186c06986b9058a1abc0088271009612fc2b182c108ea1b12003c003000e0b1402780090c35001e001804f0c36001c004c1730d91001e01686b900e2001c36282f5009e186c069826d066e1574281800302d6129428e813b02da0fe40d586a10d96037c1fa40078006032c03e40038006001c1868009093e175a004c071005a1ae4027861b00121b0415f86af0022090c13884d1097e012a003c6cb05821b2424882bf0d92013c30d807101a6002436086af06fe0052001c04f0c3601c401686b900121b042d585a90d8a0bd401d86cb055a12542af856f00061b24207800e8007034c1568561099e29242af85290aba15342c5854707a2016c24a82f507fe17441f483eb0c2e134c4ed800703ee0d6c03582910a8614ec29f8003095a144c1a5802503ae0734105825d046901ae52082ef0412070201dc6c500e200b435c82f500121b04027861b01a601ac2d585a908a20284361808701021b2427583ff018a1cc403f80f10a12157402d84cf0a8e0d542968a4909a6028c1f7800703ee0cec2bf820704ba06c401d824681031b14038802d0d720bd4027861b01a61ba42eb8275066e0b1404086ae80e301040388ab90d9101c6020807102821b12038c0710d96022435084a109fd022602780710d9612e424c861b01b600b435c80090d8202940d686c305d20222038c499009e186c06d80090d8200b435c82f3035201c435081710113034409180c480e3013c30d802d0d7212c400486c10ac2151c26981d10aba153417980db00d6006c27f86a708fe06bc05486c3066a293404486bd040a096403840a980121b04027861b005a1ae4258856109fe11ec2a38617050e02d2016c02d0d9611b436280cd009e186c06d80a905ce0c6439880410ac2133c27e858b01c21a8400d82a50d4d03860b883d914fa041c29b40a988da033402780090d82186c36280e1005a1b2c24c80db01de1a8405482f701ca0fb406286a7027e0f9c0cf80c681df006c35380e5015301040d480a881cb00b4365846d054a1b12070c0cd0197013c0b9861a805b0334027861b02e6028436180cd009e186c23686c501b6002436080e106e6032c357802d03fe07cc18740cb8942126420d84df0ac2152c02081ad0292) (ReplayFast.packedGroup 5 0xdc01d841f003a00e4085809b08f100ee019846700b212e400e8039021602642794037806608b410785cb0972007201ac46500e900ae1f8845701b200aa000c001009100c60008084801f0004007402f800201da016c001017500ae000854e80530004031402780020582012c0010161008e000829e8043000405e401f80020a5a00ec00105c1006e00082648033000409e400d80021752004c0010bd500162f280018066000400480bf009a0e2a000c051003e022c000800d0032000c00289f100fa121c0b6805a800b001400d817902a2017200dc51d000b0064006800101ce13ec09d8aa100360dbc010800504061aac26d4019800200640108005803a04240024019832a1474006813b01f60004006801901d606540de847f02760dbc298801f0116039c00d84c302e6080c26b4019832a0802006c02104020034000802101ce03ac0de847d003210a427d40198002008400680eb037a11f400f80e7085205bc00489e300c10006000800d80421472000c023004200241858a430002027c006820109b5003600a808b01ce2394002801d12c225e411881c906ee0254286800d0031008e141808a803f03b40394005803e222c0488055000a007444c84f306ae031c4328329053a227a00fc0050066224401780050066224400f8203086627c40a98179031d007e44e800509e600cc448801f086604f4096815313d6099401281790b3d007e002801d0066224421081531145005601986af0056008c3398029003e1c8c00a871f006a08042f38027005a018c37a8031032e025c39440358d5e008c339872b033a007c39180d7002a0a2c38f402d87f6086a015c0230042179c0138195002a1c7c0118673010e007c0d5805e804702041d5802301021caa011c3430d5e008c53287508047007c391862f01b6005438f82eb0872038c01485e70352069437a8023033215742cb850307ce023a014c02b02761b640d980eb003e1c8c073862f01b6022c014872b002a1c7c2418053068600d4016828a8057005438f80290e5610e400f8723092a0b9c2f380dd007e1c2414b803b0362019c388820504aa1b6401b802a8077007c39180dd016600ae01d802b000500fe00a871f063219cc00f87230bce00a4395849509b21aba016c0150e3e19cc043801f0e4600a4395849505ce066c37a801b0dc600b431780690aa500b6339872b03361bd400d86e3003e1c8c00a871f00ca1ca415a806d0e3500a618b8709063619cc00f8723005a179c14b8029000d00b609d80330db2080435781a3005a1bd200fc089098a1caa00ac01505fa146a00ac0150e4602843958495008e00fc00f80dd0e12))) (q (q (ReplayFast.packedGroup 4 0x1e82003c0190d560a9c00882a1003a0d5c0fc88bb117208e414e85cb000e21e430783e30f45004600c82a1003a088c46188ad11820a7443d83e51189003600c82b505660084005802d0c1a0bc40c18027002222f2001c0190562006415980210082007c01280030016006415a800d002e158c2b8837f0629003600186c70026003200fc0d701aa003200dc2b10031002e1fd803303562814060801d09420c5c00c85bd052a002a00cc01f007a274c55883a5072e006c00c82550c39006e00d804b040600cc00f803d13a62ac400d802b0251006e00d8021835226e400e401b803e006c11e8202803700a400f8ab113a600f400e8033070e006c010802b057605e4558838700660404038402b824e01bc08081390031008600f8ab1070e00a400d8021006600ac0c188bb130a04244d5402b803e2ac41c386aa8053007c1d2839713a6094200fc01f0016119400e846107420c5c10d874b003229dc0958042803f002c014801d003e0e8401983170056132c16784f905f500a6019802901d20b32014c01d0016007c1d0806b043e0fca005c0330015008600e80330032008451d800b835600a40054021940e0c0c00e40098e4e09fc004401f80660304502401d803a0eac01a801d058a007417c8020803b007c1d584c9074e0e5c003804f0066) (ReplayFast.packedGroup 2 0x4004803108a90016010800b0e4e1c7433884d90009001e00c801d044600cc14286ab054e001c008800f03f611e44d4829d128a183c02b867c801f00cc14280070022006415a804f001e01ec49e401183fe07f4027400780321aac1538033050a0a840088007115622a414e810b0c1e015c1e681c50552)) (q (ReplayFast.packedGroup 1 0x2c24740018036002c00c801d0002085c1d24001800600340038019056a0acc010800b002a00bc19f80050046157c2b7837b002a008400588390442) (ReplayFast.packedGroup 0 0x803301860bfc000c01b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15101 : (runProg 6 (evenMask 217) (s15101,get4 s15101 0) p15101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h20 h82 h84 h86 h88 h96 h104 h106 h108 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s15101 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6504,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u108 Z1852 108),(R u63 Z3025 63),Z4899⟩,⟨⟨(R Z590 u44 44),(R (R Z6772 u68 68) u104 104),(R Z590 u44 44),(R Z590 u44 44)⟩,Z2052,(R u127 Z3251 127),(R Z5162 u120 120)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z7006 u70 70),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,Z2377,Z3579,Z5753⟩,⟨⟨Z1452,(R Z7649 u98 98),Z1452,Z1452⟩,Z2681,Z3847,(R Z5980 u68 68)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6567 u98 98),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1923 u69 69) u97 97),Z3086,Z4981⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z6836 u68 68),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,Z2189,(R u127 (R u96 Z3294 96) 127),(R (R Z5349 u86 86) u120 120)⟩,⟨⟨(R (R (R Z1098 u18 18) u24 24) u54 54),(R Z7107 u74 74),(R (R (R Z1098 u18 18) u24 24) u54 54),(R (R (R Z1098 u18 18) u24 24) u54 54)⟩,Z2401,Z3649,Z5782⟩,⟨⟨(R u96 Z1529 96),(R (R Z7753 u98 98) u104 104),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R u118 Z2787 118),Z3879,(R Z6056 u70 70)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z6639 u104 104),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1984,(R u127 Z3152 127),(R Z5044 u120 120)⟩,⟨⟨(R u79 Z744 79),(R Z6871 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u108 (R u106 Z2280 106) 108),Z3397,(R (R Z5405 u86 86) u120 120)⟩,⟨⟨(R Z1259 u26 26),(R Z7144 u74 74),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R Z2504 u104 104),Z3704,(R Z5814 u120 120)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z2865,Z4758,(R Z6124 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),(R (R Z6718 u68 68) u70 70),(R (R (R Z484 u2 2) u26 26) u42 42),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,Z2035,(R u118 Z3218 118),(R Z5086 u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R Z6964 u70 70) u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2344,Z3467,Z5608⟩,⟨⟨Z1382,Z7423,Z1382,Z1382⟩,(R u113 Z2622 113),Z3760,(R Z5863 u120 120)⟩,⟨(R Z1812 u97 97),(R u113 Z2955 113),Z4862,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z6532,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1879,(R u127 Z3049 127),Z4911⟩,⟨⟨(R u15 Z634 15),(R Z6790 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2095,(R u127 Z3257 127),Z5168⟩,⟨⟨(R u20 Z990 20),(R (R Z7021 u70 70) u104 104),(R u20 Z990 20),(R u20 Z990 20)⟩,Z2384,Z3613,(R Z5758 u120 120)⟩,⟨⟨Z1490,Z7682,Z1490,Z1490⟩,(R (R Z2697 u84 84) u114 114),Z3859,(R (R Z5992 u68 68) u98 98)⟩⟩,⟨⟨⟨Z262,Z6599,Z262,Z262⟩,Z1928,Z3106,Z5012⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z6842 u68 68) u98 98),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R u108 Z2218 108),Z3317,(R Z5373 u86 86)⟩,⟨⟨(R Z1153 u24 24),(R (R Z7111 u74 74) u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3672,(R Z5786 u120 120)⟩,⟨⟨(R u96 (R u90 Z1538 90) 96),(R Z7820 u104 104),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,(R u118 (R (R Z2804 u86 86) u114 114) 118),(R (R Z4301 u86 86) u120 120),(R Z6071 u70 70)⟩⟩,⟨⟨⟨Z366,(R Z6652 u104 104),Z366,Z366⟩,Z2002,(R u127 Z3163 127),Z5053⟩,⟨⟨(R u79 Z750 79),(R (R Z6888 u70 70) u74 74),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u108 (R u106 Z2284 106) 108),Z3418,(R (R Z5415 u86 86) u120 120)⟩,⟨⟨(R u90 Z1268 90),(R Z7171 u74 74),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u49 Z2520 49),Z3722,Z5828⟩,⟨(R (R Z1734 u2 2) u42 42),(R Z2884 u24 24),Z4764,(R Z6140 u74 74)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R Z6722 u68 68) u70 70),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2039,Z3226,Z5136⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z6974 u70 70),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,Z2350,Z3524,Z5628⟩,⟨⟨(R Z1392 u95 95),Z7577,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2633 113),Z3764,(R Z5869 u120 120)⟩,⟨(R (R Z1817 u67 67) u97 97),Z2966,Z4866,Z6339⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6540 u98 98),Z159,Z159⟩,Z1894,(R u127 Z3057 127),Z4920⟩,⟨⟨Z671,(R Z6818 u68 68),Z671,Z671⟩,(R Z2108 u42 42),(R u63 Z3265 63),(R Z5187 u120 120)⟩,⟨⟨Z1025,(R Z7070 u74 74),Z1025,Z1025⟩,Z2388,Z3635,(R Z5765 u120 120)⟩,⟨⟨(R Z1497 u95 95),Z7702,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2719 49),Z3863,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z6607,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1937,(R u108 Z3114 108),Z5019⟩,⟨⟨(R u15 Z731 15),(R (R Z6849 u68 68) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u108 (R u106 Z2270 106) 108),Z3324,(R Z5380 u86 86)⟩,⟨⟨(R u88 Z1159 88),(R Z7119 u74 74),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3689,Z5792⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u63 Z2815 63),Z4738,(R Z6087 u70 70)⟩⟩,⟨⟨⟨(R Z379 u24 24),Z6671,(R Z379 u24 24),(R Z379 u24 24)⟩,(R Z2024 u104 104),Z3177,(R Z5076 u86 86)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z6898 u70 70) u74 74),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2301,Z3436,Z5450⟩,⟨⟨(R u90 Z1321 90),Z7339,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2534 113),Z3737,(R Z5835 u120 120)⟩,⟨Z1765,(R u49 Z2929 49),(R Z4790 u86 86),(R Z6156 u74 74)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R (R Z6733 u68 68) u74 74),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2043,(R u63 Z3238 63),Z5153⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6981 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2358,Z3538,Z5667⟩,⟨⟨Z1404,Z7611,Z1404,Z1404⟩,Z2645,Z3823,Z5890⟩,⟨Z1822,Z2992,Z4877,Z6440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R Z6555 u98 98),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1911,Z3068,(R Z4948 u86 86)⟩,⟨⟨Z688,(R (R Z6829 u68 68) u98 98),Z688,Z688⟩,(R u108 (R u106 Z2163 106) 108),(R u63 Z3270 63),Z5192⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z7081 u74 74),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,(R u106 Z2392 106),Z3642,Z5775⟩,⟨⟨Z1509,(R Z7738 u98 98),Z1509,Z1509⟩,(R u118 (R u113 Z2733 113) 118),Z3873,(R Z6027 u68 68)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z6620,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u118 Z1958 118),(R u63 Z3127 63),Z5032⟩,⟨⟨(R u15 Z738 15),(R (R Z6863 u68 68) u104 104),(R u15 Z738 15),(R u15 Z738 15)⟩,(R u108 Z2274 108),Z3372,(R (R Z5387 u86 86) u120 120)⟩,⟨⟨(R Z1181 u95 95),(R Z7127 u74 74),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2477 u44 44),Z3697,Z5807⟩,⟨(R u96 (R u88 Z1649 88) 96),(R u127 Z2849 127),(R Z4748 u120 120),(R Z6099 u70 70)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z6707,(R u1 Z426 1),(R u1 Z426 1)⟩,Z2029,(R u118 Z3211 118),(R Z5082 u86 86)⟩,⟨⟨(R u15 Z763 15),(R (R Z6922 u70 70) u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2327,Z3458,(R Z5470 u120 120)⟩,⟨⟨(R u90 (R u82 Z1332 82) 90),(R (R Z7355 u98 98) u104 104),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,(R u49 Z2549 49),Z3746,Z5855⟩,⟨Z1789,(R u113 Z2943 113),Z4828,Z6244⟩⟩,⟨⟨⟨Z576,(R (R (R Z6741 u68 68) u74 74) u104 104),Z576,Z576⟩,Z2047,(R u63 Z3247 63),Z5157⟩,⟨⟨Z961,(R Z6991 u70 70),Z961,Z961⟩,(R Z2369 u42 42),Z3560,Z5694⟩,⟨⟨(R u96 Z1427 96),(R Z7633 u98 98),(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2664,Z3830,Z5942⟩,⟨Z1830,(R u106 (R u90 Z3007 90) 106),Z4890,Z6472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z6507 u104 104),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z1867 u68 68) u98 98) u104 104),(R u63 Z3030 63),Z4900⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z6783 u68 68) u98 98),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,Z2053,(R u127 Z3253 127),Z5163⟩,⟨⟨(R u20 Z978 20),(R Z7013 u70 70),(R u20 Z978 20),(R u20 Z978 20)⟩,(R u106 Z2379 106),Z3589,Z5755⟩,⟨⟨Z1470,(R Z7660 u104 104),Z1470,Z1470⟩,(R (R Z2694 u114 114) u120 120),Z3848,(R Z5984 u68 68)⟩⟩,⟨⟨⟨Z255,Z6580,Z255,Z255⟩,Z1924,(R Z3094 u44 44),Z4990⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z6838 u68 68),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R Z2212 u44 44),(R u127 Z3296 127),(R Z5350 u86 86)⟩,⟨⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R Z7108 u74 74) u98 98),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,(R u63 (R u15 Z2411 15) 63),Z3661,(R Z5783 u120 120)⟩,⟨⟨(R u96 Z1530 96),(R Z7767 u98 98),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R u118 (R Z2800 u114 114) 118) u120 120),Z3880,(R Z6060 u70 70)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z6640 u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1993,(R u127 Z3153 127),Z5047⟩,⟨⟨(R u79 Z746 79),(R Z6878 u68 68),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u108 (R u106 Z2281 106) 108),Z3399,(R (R Z5409 u86 86) u120 120)⟩,⟨⟨(R Z1260 u26 26),(R Z7151 u74 74),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2509 49),Z3706,Z5823⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z2881 u24 24) u54 54),Z4759,(R (R Z6131 u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),(R (R Z6719 u68 68) u70 70),(R (R (R Z485 u2 2) u26 26) u42 42),(R (R (R Z485 u2 2) u26 26) u42 42)⟩,Z2036,(R u118 Z3220 118),(R Z5087 u86 86)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z6970 u70 70),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2345,Z3510,(R Z5614 u120 120)⟩,⟨⟨(R Z1388 u95 95),(R Z7444 u98 98),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u113 Z2623 113),Z3761,Z5864⟩,⟨(R (R Z1813 u67 67) u97 97),(R u113 Z2956 113),Z4863,Z6280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z6535 u98 98),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1881,(R u127 Z3050 127),Z4912⟩,⟨⟨(R u79 Z647 79),(R Z6807 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2104 u42 42),(R u127 Z3258 127),(R Z5169 u120 120)⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z7056 u74 74),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,(R u106 Z2385 106),Z3620,Z5759⟩,⟨⟨(R Z1494 u95 95),(R Z7688 u98 98),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R (R (R Z2699 u84 84) u114 114) u120 120),Z3860,(R Z5996 u68 68)⟩⟩,⟨⟨⟨Z263,Z6600,Z263,Z263⟩,Z1929,(R u108 Z3107 108),Z5013⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6844 u68 68) u98 98),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R u108 Z2223 108),Z3318,(R Z5374 u86 86)⟩,⟨⟨(R Z1154 u24 24),(R Z7115 u74 74),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u127 (R u79 Z2437 79) 127),Z3677,(R Z5787 u120 120)⟩,⟨⟨(R u96 (R u90 Z1539 90) 96),(R Z7827 u104 104),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120),(R (R Z4303 u86 86) u120 120),(R (R Z6075 u70 70) u104 104)⟩⟩,⟨⟨⟨(R Z376 u24 24),Z6660,(R Z376 u24 24),(R Z376 u24 24)⟩,Z2015,(R u127 Z3164 127),(R Z5054 u120 120)⟩,⟨⟨(R u79 Z751 79),(R (R Z6889 u70 70) u74 74),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u108 Z2286 108),Z3420,(R (R Z5416 u86 86) u120 120)⟩,⟨⟨(R (R Z1287 u73 73) u81 81),Z7331,(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩,(R u49 Z2524 49),Z3724,(R Z5832 u120 120)⟩,⟨(R Z1735 u2 2),(R (R Z2885 u24 24) u54 54),(R Z4765 u120 120),(R (R Z6143 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R (R Z6724 u68 68) u70 70) u104 104),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2040,(R u63 Z3232 63),Z5148⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z6975 u70 70) u104 104),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z2351,Z3528,Z5652⟩,⟨⟨Z1394,Z7587,Z1394,Z1394⟩,(R u113 Z2634 113),Z3765,(R Z5870 u120 120)⟩,⟨Z1818,Z2976,Z4867,Z6416⟩⟩⟩,⟨⟨⟨⟨(R u20 Z160 20),(R (R Z6543 u98 98) u104 104),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1899,(R u127 Z3061 127),(R Z4939 u86 86)⟩,⟨⟨Z676,(R (R Z6819 u68 68) u98 98),Z676,Z676⟩,(R u106 Z2110 106),(R u63 Z3266 63),Z5188⟩,⟨⟨Z1046,(R Z7071 u74 74),Z1046,Z1046⟩,Z2389,Z3637,Z5766⟩,⟨⟨(R Z1499 u95 95),(R Z7715 u104 104),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u118 (R u113 Z2727 113) 118),Z3864,(R Z6015 u68 68)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z6615,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1942,Z3115,Z5020⟩,⟨⟨(R u15 Z732 15),(R Z6853 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u108 (R u106 Z2271 106) 108),Z3327,(R Z5381 u86 86)⟩,⟨⟨(R u88 Z1161 88),(R Z7120 u74 74),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2454,Z3690,(R Z5793 u120 120)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u63 Z2826 63),Z4741,(R Z6088 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z6692,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,(R Z2025 u104 104),Z3200,(R Z5078 u86 86)⟩,⟨⟨(R u15 Z759 15),(R (R Z6900 u70 70) u74 74),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2318,Z3437,Z5464⟩,⟨⟨(R u90 (R u82 Z1323 82) 90),(R Z7346 u104 104),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3739,(R Z5836 u120 120)⟩,⟨Z1770,(R u49 Z2930 49),(R Z4791 u86 86),(R Z6160 u74 74)⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6736 u68 68) u74 74),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z2044,(R u63 Z3241 63),(R Z5154 u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6982 u70 70) u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2362,Z3540,Z5668⟩,⟨⟨(R u20 Z1414 20),(R Z7617 u104 104),(R u20 Z1414 20),(R u20 Z1414 20)⟩,Z2647,Z3826,Z5906⟩,⟨Z1824,(R u106 Z2997 106),Z4879,(R Z6456 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R Z6556 u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1918 u97 97),Z3071,(R (R Z4949 u86 86) u120 120)⟩,⟨⟨Z689,(R Z6830 u68 68),Z689,Z689⟩,(R u108 (R u106 Z2165 106) 108),(R u63 Z3272 63),(R Z5342 u86 86)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R Z7095 u74 74),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,(R u106 Z2393 106),Z3644,(R Z5776 u120 120)⟩,⟨⟨Z1510,(R Z7745 u98 98),Z1510,Z1510⟩,(R u113 Z2739 113),Z3874,(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z6627,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R (R Z1972 u70 70) u98 98) u104 104),(R u63 Z3128 63),(R Z5033 u120 120)⟩,⟨⟨(R u15 Z741 15),(R (R Z6865 u68 68) u104 104),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u108 Z2275 108),Z3378,(R Z5393 u86 86)⟩,⟨⟨(R u96 (R u88 Z1216 88) 96),(R (R (R Z7130 u74 74) u98 98) u104 104),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,Z2478,Z3699,Z5810⟩,⟨(R u96 (R u88 Z1650 88) 96),(R u127 Z2850 127),Z4749,(R Z6100 u70 70)⟩⟩,⟨⟨⟨Z460,Z6708,Z460,Z460⟩,Z2031,(R u118 Z3212 118),(R Z5083 u86 86)⟩,⟨⟨(R u15 Z765 15),(R (R Z6925 u70 70) u104 104),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2338,Z3460,Z5495⟩,⟨⟨(R u90 (R Z1337 u74 74) 90),(R Z7370 u104 104),(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,(R u49 Z2597 49),Z3756,(R Z5857 u120 120)⟩,⟨Z1796,(R u113 Z2946 113),Z4839,Z6248⟩⟩,⟨⟨⟨Z579,(R (R Z6745 u68 68) u74 74),Z579,Z579⟩,Z2048,(R u127 Z3248 127),Z5159⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z6992 u70 70) u98 98),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,(R Z2370 u42 42),Z3561,(R Z5702 u120 120)⟩,⟨⟨(R u96 (R u90 Z1432 90) 96),Z7640,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,(R u20 Z2665 20),Z3831,(R (R Z5956 u68 68) u70 70)⟩,⟨Z1831,(R u106 (R u90 Z3010 90) 106),Z4894,Z6480⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z6512,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1871,(R u63 Z3037 63),(R Z4901 u120 120)⟩,⟨⟨(R u15 Z621 15),(R Z6784 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2056,(R u127 Z3254 127),Z5164⟩,⟨⟨(R u20 Z979 20),(R (R Z7016 u70 70) u104 104),(R u20 Z979 20),(R u20 Z979 20)⟩,(R u106 Z2380 106),Z3594,Z5756⟩,⟨⟨Z1471,(R Z7669 u104 104),Z1471,Z1471⟩,(R (R (R Z2695 u84 84) u114 114) u120 120),Z3854,(R Z5988 u68 68)⟩⟩,⟨⟨⟨Z256,Z6588,Z256,Z256⟩,Z1925,(R Z3096 u44 44),Z4992⟩,⟨⟨(R Z720 u74 74),(R (R Z6839 u68 68) u98 98),(R Z720 u74 74),(R Z720 u74 74)⟩,(R Z2214 u44 44),(R u127 (R u96 Z3297 96) 127),(R Z5353 u86 86)⟩,⟨⟨Z1129,(R Z7109 u74 74),Z1129,Z1129⟩,(R u63 (R u15 Z2417 15) 63),Z3663,Z5784⟩,⟨⟨(R u90 Z1532 90),(R Z7779 u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120),Z3881,(R (R Z6063 u70 70) u98 98)⟩⟩,⟨⟨⟨Z353,(R Z6644 u104 104),Z353,Z353⟩,Z1996,(R u127 Z3154 127),Z5050⟩,⟨⟨(R u79 Z747 79),(R Z6882 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 (R u106 Z2282 106) 108),Z3412,(R (R Z5412 u86 86) u120 120)⟩,⟨⟨(R u90 Z1262 90),(R (R Z7155 u74 74) u104 104),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2510 49),Z3716,Z5824⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z2882 u24 24) u54 54),Z4760,(R (R Z6132 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u15 Z513 15),(R (R Z6720 u68 68) u70 70),(R u15 Z513 15),(R u15 Z513 15)⟩,Z2037,(R u118 Z3221 118),Z5093⟩,⟨⟨(R u79 Z788 79),(R Z6971 u70 70),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2347,Z3515,Z5615⟩,⟨⟨(R Z1389 u95 95),(R Z7450 u98 98),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2624 113),Z3762,(R Z5867 u120 120)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u113 Z2958 113),Z4864,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u20 Z149 20),(R Z6536 u98 98),(R u20 Z149 20),(R u20 Z149 20)⟩,Z1892,(R u127 Z3051 127),Z4916⟩,⟨⟨(R u79 Z648 79),(R (R Z6811 u68 68) u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z2105 u42 42),(R u127 Z3260 127),(R Z5184 u120 120)⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z7057 u74 74),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,(R u106 Z2386 106),Z3632,Z5762⟩,⟨⟨(R Z1495 u95 95),(R (R Z7690 u98 98) u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2700,Z3861,(R Z6000 u68 68)⟩⟩,⟨⟨⟨Z267,(R Z6603 u104 104),Z267,Z267⟩,Z1931,(R u108 Z3109 108),Z5017⟩,⟨⟨(R u15 Z728 15),(R (R Z6845 u68 68) u98 98),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2241,Z3320,(R Z5378 u86 86)⟩,⟨⟨(R u88 Z1156 88),(R Z7117 u74 74),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3680,Z5788⟩,⟨⟨(R u96 Z1542 96),(R Z7831 u104 104),(R u96 Z1542 96),(R u96 Z1542 96)⟩,Z2806,Z4733,(R Z6079 u70 70)⟩⟩,⟨⟨⟨(R Z377 u24 24),Z6663,(R Z377 u24 24),(R Z377 u24 24)⟩,Z2016,(R u127 Z3165 127),Z5056⟩,⟨⟨(R u79 Z753 79),(R (R Z6890 u70 70) u74 74),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u108 Z2293 108),Z3432,Z5433⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R Z7333 u98 98),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u113 Z2530 113),Z3733,Z5833⟩,⟨(R (R Z1736 u2 2) u42 42),(R u49 Z2920 49),Z4767,(R (R Z6144 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R (R Z6728 u68 68) u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2041,(R u63 Z3234 63),Z5149⟩,⟨⟨(R u79 Z793 79),(R Z6976 u70 70),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2352,Z3533,Z5663⟩,⟨⟨(R u20 Z1402 20),(R Z7596 u98 98),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u113 Z2635 113),Z3771,Z5871⟩,⟨Z1819,(R (R Z2989 u26 26) u42 42),Z4872,Z6428⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),(R (R Z6544 u98 98) u104 104),(R u20 Z161 20),(R u20 Z161 20)⟩,Z1900,(R u127 Z3062 127),(R Z4942 u86 86)⟩,⟨⟨Z678,(R (R Z6822 u68 68) u104 104),Z678,Z678⟩,(R u106 Z2115 106),(R u63 Z3267 63),(R Z5190 u120 120)⟩,⟨⟨Z1048,(R (R Z7075 u74 74) u104 104),Z1048,Z1048⟩,Z2390,Z3639,Z5767⟩,⟨⟨Z1500,(R Z7717 u104 104),Z1500,Z1500⟩,(R u118 (R u113 Z2731 113) 118),Z3866,(R Z6016 u68 68)⟩⟩,⟨⟨⟨Z300,Z6616,Z300,Z300⟩,Z1946,(R u108 Z3117 108),Z5028⟩,⟨⟨(R u15 Z735 15),(R (R Z6856 u68 68) u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u108 (R u106 Z2272 106) 108),Z3352,(R Z5384 u86 86)⟩,⟨⟨(R u88 Z1162 88),(R (R Z7121 u74 74) u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R Z2475 u44 44),Z3691,Z5802⟩,⟨(R u96 (R u88 Z1643 88) 96),(R u127 Z2846 127),Z4742,(R Z6091 u70 70)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z6699,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z2027 u104 104),(R Z3201 u54 54),(R Z5079 u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z6920 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2319,Z3451,Z5468⟩,⟨⟨(R u90 (R u82 Z1325 82) 90),Z7350,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,(R u49 Z2543 49),Z3741,Z5853⟩,⟨Z1786,(R u49 Z2932 49),(R Z4795 u86 86),(R Z6167 u74 74)⟩⟩,⟨⟨⟨Z565,(R (R Z6737 u68 68) u74 74),Z565,Z565⟩,Z2045,(R u63 Z3242 63),Z5155⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6985 u70 70) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2363,Z3553,(R Z5669 u120 120)⟩,⟨⟨(R u96 (R u90 Z1421 90) 96),Z7629,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R u20 Z2654 20),Z3828,Z5910⟩,⟨Z1825,(R u106 (R u90 Z3001 90) 106),(R Z4880 u120 120),Z6460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z6559 u98 98),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1920 u69 69) u97 97),Z3073,(R Z4950 u86 86)⟩,⟨⟨Z694,(R (R Z6832 u68 68) u104 104),Z694,Z694⟩,(R u108 (R u106 Z2174 106) 108),(R u127 Z3291 127),(R Z5344 u86 86)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R (R Z7100 u74 74) u104 104),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2394,Z3645,Z5779⟩,⟨⟨Z1520,(R (R Z7750 u98 98) u104 104),Z1520,Z1520⟩,(R u113 Z2744 113),Z3875,(R (R Z6032 u70 70) u74 74)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R Z6631 u104 104),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1977,(R u63 Z3140 63),Z5035⟩,⟨⟨(R u79 Z742 79),(R (R Z6866 u68 68) u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u108 Z2277 108),Z3380,(R (R Z5394 u86 86) u120 120)⟩,⟨⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R Z7134 u74 74) u98 98),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,(R Z2479 u44 44),Z3701,(R Z5811 u120 120)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R u127 Z2852 127),Z4750,(R Z6108 u74 74)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u42 42),(R (R (R Z6713 u68 68) u70 70) u74 74),(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,Z2032,(R u118 Z3214 118),(R Z5084 u86 86)⟩,⟨⟨(R u15 Z767 15),(R Z6929 u70 70),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2342,Z3463,Z5588⟩,⟨⟨Z1364,(R Z7380 u104 104),Z1364,Z1364⟩,(R u49 Z2610 49),Z3758,Z5858⟩,⟨Z1797,(R u113 Z2952 113),Z4859,(R Z6256 u98 98)⟩⟩,⟨⟨⟨(R Z587 u44 44),(R (R Z6747 u68 68) u74 74),(R Z587 u44 44),(R Z587 u44 44)⟩,Z2049,(R u127 Z3249 127),Z5160⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z6998 u70 70) u98 98),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R u106 Z2375 106),Z3575,Z5704⟩,⟨⟨(R u96 (R u90 Z1433 90) 96),(R Z7644 u98 98),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u20 Z2666 20),Z3832,(R (R Z5960 u68 68) u74 74)⟩,⟨Z1834,Z3018,Z4897,Z6492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z6520,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1873,(R u127 Z3045 127),(R Z4905 u86 86)⟩,⟨⟨(R u15 Z622 15),(R (R Z6786 u68 68) u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2083,(R u127 Z3255 127),Z5167⟩,⟨⟨(R u20 Z980 20),(R (R Z7019 u70 70) u104 104),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u106 Z2381 106),Z3596,Z5757⟩,⟨⟨Z1481,(R Z7670 u104 104),Z1481,Z1481⟩,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3858,(R (R Z5991 u68 68) u98 98)⟩⟩,⟨⟨⟨Z261,Z6592,Z261,Z261⟩,Z1926,(R u108 Z3105 108),Z4998⟩,⟨⟨(R Z721 u70 70),(R (R (R Z6841 u68 68) u98 98) u104 104),(R Z721 u70 70),(R Z721 u70 70)⟩,(R u108 Z2217 108),(R u127 (R u96 Z3300 96) 127),(R (R Z5360 u86 86) u120 120)⟩,⟨⟨(R Z1151 u24 24),(R Z7110 u74 74),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u63 (R u15 Z2420 15) 63),Z3666,Z5785⟩,⟨⟨(R u90 Z1533 90),(R Z7800 u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120),Z3883,(R (R Z6064 u70 70) u98 98)⟩⟩,⟨⟨⟨Z360,(R Z6651 u104 104),Z360,Z360⟩,Z2001,(R u127 Z3162 127),(R Z5051 u120 120)⟩,⟨⟨(R u79 Z748 79),(R (R Z6886 u70 70) u74 74),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 (R u106 Z2283 106) 108),Z3417,(R Z5413 u86 86)⟩,⟨⟨(R u90 Z1265 90),(R (R Z7157 u74 74) u104 104),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u49 Z2511 49),Z3719,(R Z5825 u120 120)⟩,⟨(R Z1733 u42 42),(R (R Z2883 u24 24) u54 54),Z4763,(R Z6136 u74 74)⟩⟩,⟨⟨⟨(R u15 Z517 15),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u15 Z517 15),(R u15 Z517 15)⟩,Z2038,(R u118 Z3223 118),Z5128⟩,⟨⟨(R u79 Z789 79),(R (R Z6972 u70 70) u98 98),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2348,Z3517,Z5616⟩,⟨⟨(R Z1390 u95 95),Z7458,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2632 113),Z3763,Z5868⟩,⟨(R (R Z1815 u67 67) u97 97),Z2965,(R Z4865 u120 120),Z6336⟩⟩⟩,⟨⟨⟨⟨(R u20 Z158 20),(R Z6539 u98 98),(R u20 Z158 20),(R u20 Z158 20)⟩,Z1893,(R u127 Z3056 127),Z4917⟩,⟨⟨(R u79 Z660 79),(R Z6817 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2107 u42 42),(R u127 (R Z3263 u95 95) 127),Z5185⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z7067 u74 74),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,(R u106 Z2387 106),Z3633,Z5764⟩,⟨⟨(R Z1496 u95 95),(R Z7694 u98 98),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2712 49),Z3862,(R (R Z6004 u68 68) u104 104)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z6604 u104 104),(R Z269 u2 2),(R Z269 u2 2)⟩,Z1935,(R u108 Z3111 108),(R Z5018 u120 120)⟩,⟨⟨(R u15 Z730 15),(R (R Z6847 u68 68) u98 98),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u108 (R u106 Z2269 106) 108),Z3323,(R (R Z5379 u86 86) u120 120)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7118 u74 74) u98 98),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3686,Z5790⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u63 Z2814 63),(R Z4735 u86 86),(R Z6080 u70 70)⟩⟩,⟨⟨⟨(R Z378 u24 24),Z6664,(R Z378 u24 24),(R Z378 u24 24)⟩,Z2019,(R u127 Z3166 127),(R Z5073 u86 86)⟩,⟨⟨(R u79 Z755 79),(R (R (R Z6894 u70 70) u74 74) u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2300,Z3434,Z5444⟩,⟨⟨(R u90 (R u82 Z1319 82) 90),(R Z7336 u104 104),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,(R u113 Z2531 113),Z3735,Z5834⟩,⟨(R (R Z1737 u2 2) u42 42),(R u49 Z2921 49),(R Z4789 u86 86),(R Z6148 u74 74)⟩⟩,⟨⟨⟨(R u79 Z544 79),(R (R Z6730 u68 68) u70 70),(R u79 Z544 79),(R u79 Z544 79)⟩,Z2042,(R u63 Z3235 63),Z5152⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z6979 u70 70),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2356,Z3536,Z5664⟩,⟨⟨(R u20 Z1403 20),Z7604,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2636 113),Z3773,(R Z5872 u120 120)⟩,⟨Z1821,(R (R Z2990 u26 26) u42 42),(R Z4873 u120 120),Z6436⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R Z6547 u98 98),(R Z163 u2 2),(R Z163 u2 2)⟩,Z1905,(R u127 Z3063 127),(R Z4944 u86 86)⟩,⟨⟨Z684,(R Z6826 u68 68),Z684,Z684⟩,(R (R Z2135 u73 73) u97 97),(R u63 Z3269 63),(R Z5191 u120 120)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R Z7079 u74 74),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,(R u106 Z2391 106),Z3641,Z5774⟩,⟨⟨Z1508,(R (R Z7734 u98 98) u104 104),Z1508,Z1508⟩,(R u118 (R u113 Z2732 113) 118),Z3868,(R Z6019 u68 68)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z6619,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1948 u54 54),Z3119,Z5030⟩,⟨⟨(R u15 Z737 15),(R Z6860 u68 68),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u108 Z2273 108),Z3359,(R Z5386 u86 86)⟩,⟨⟨Z1171,(R Z7125 u74 74),Z1171,Z1171⟩,(R Z2476 u44 44),Z3692,Z5803⟩,⟨(R u96 (R u88 Z1647 88) 96),(R u127 Z2847 127),Z4747,(R Z6092 u70 70)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z6700,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z2028 u104 104),(R u118 Z3208 118),(R Z5080 u86 86)⟩,⟨⟨(R u15 Z762 15),(R Z6921 u70 70),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2326,Z3452,Z5469⟩,⟨⟨(R u90 (R u82 Z1329 82) 90),(R Z7354 u98 98),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,(R u49 Z2544 49),Z3745,(R Z5854 u120 120)⟩,⟨Z1788,(R u113 Z2940 113),(R (R Z4796 u86 86) u120 120),(R Z6168 u74 74)⟩⟩,⟨⟨⟨Z567,(R (R (R Z6738 u68 68) u74 74) u98 98),Z567,Z567⟩,Z2046,(R u63 Z3244 63),Z5156⟩,⟨⟨(R u20 Z922 20),(R Z6989 u70 70),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2364,Z3559,Z5671⟩,⟨⟨(R u96 Z1426 96),Z7631,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u20 Z2660 20),Z3829,Z5918⟩,⟨Z1828,(R u106 Z3003 106),Z4881,(R Z6468 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),(R Z6560 u98 98),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1922 u69 69) u97 97),Z3082,Z4956⟩,⟨⟨Z695,(R Z6835 u68 68),Z695,Z695⟩,(R u106 (R (R Z2187 u74 74) u98 98) 106),(R u127 Z3293 127),(R Z5348 u86 86)⟩,⟨⟨Z1084,(R Z7106 u74 74),Z1084,Z1084⟩,Z2398,Z3647,(R Z5780 u120 120)⟩,⟨⟨(R u96 (R u90 Z1527 90) 96),(R (R Z7751 u98 98) u104 104),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,(R u113 Z2745 113),Z3878,(R Z6052 u70 70)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6632 u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1978,(R u127 Z3151 127),Z5043⟩,⟨⟨(R u79 Z743 79),(R (R Z6868 u68 68) u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u108 (R u106 Z2279 106) 108),Z3395,(R Z5404 u86 86)⟩,⟨⟨Z1235,(R (R Z7136 u74 74) u98 98),Z1235,Z1235⟩,(R u108 Z2492 108),Z3703,Z5813⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z2855 u120 120),(R Z4752 u86 86),(R Z6112 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R (R Z6715 u68 68) u70 70),(R (R (R Z483 u2 2) u26 26) u42 42),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,Z2033,(R u118 Z3217 118),(R (R Z5085 u86 86) u120 120)⟩,⟨⟨(R u79 Z785 79),(R Z6960 u70 70),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2343,Z3465,Z5594⟩,⟨⟨Z1366,Z7422,Z1366,Z1366⟩,(R u113 Z2621 113),Z3759,Z5859⟩,⟨Z1808,(R u113 Z2953 113),Z4860,(R Z6268 u104 104)⟩⟩,⟨⟨⟨(R Z588 u44 44),(R Z6768 u68 68),(R Z588 u44 44),(R Z588 u44 44)⟩,Z2050,(R u127 Z3250 127),Z5161⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z7002 u70 70) u104 104),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,Z2376,Z3578,Z5707⟩,⟨⟨(R u96 Z1439 96),(R (R Z7645 u98 98) u104 104),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u20 Z2667 20),Z3842,(R Z5968 u68 68)⟩,⟨Z1837,(R u63 Z3024 63),(R Z4898 u120 120),(R Z6496 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15101 ok15101)
