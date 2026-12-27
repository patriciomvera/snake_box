import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s36271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 1098983324385181746) (lf 57349)) (node (lf 270351) (lf 107214598996022) (lf 1044912086343974924) (lf 270351)) (node (lf 127008023109831) (lf 963869286505037848) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425608) (lf 138552156323904) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13745036271623) (lf 3195211) (lf 108858027245638) (lf 13745036271623)) (node (lf 15637880969) (lf 13087146048) (lf 9003074038853966594068) (lf 15637880969)) (node (lf 7449731143) (lf 112162266906652) (lf 7449731143) (lf 7449731143)) (node (lf 16846332147) (lf 9150548944137946316878) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973581) (lf 3342709) (lf 6567707497755597504520) (lf 1140973581)) (node (lf 1098981675319574676) (lf 702645106632753168) (lf 1062947375842820146) (lf 1098981675319574676)) (node (lf 2040023) (lf 981894675969933358) (lf 2040023) (lf 2040023)) (node (lf 13872528070710125199416) (lf 1044940126038065160) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31337759301653) (lf 878304192119652376) (lf 8560235080896750436360) (lf 31337759301653)) (node (lf 68723570860061) (lf 109955995140112) (lf 1044942872669552708) (lf 68723570860061)) (node (lf 1876163) (lf 7379535399074901999670) (lf 1876163) (lf 1876163)) (node (lf 2105595) (lf 945837291984273428) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335431) (lf 3309863) (lf 1062950674377728056) (lf 1335431)) (node (lf 1826971) (lf 12080513091) (lf 9002776801278559600660) (lf 1826971)) (node (lf 7047028805) (lf 837753101091291160) (lf 7047028805) (lf 7047028805)) (node (lf 16846250187) (lf 963882483865796680) (lf 16846250187) (lf 16846250187))) (node (node (lf 1006739467) (lf 3359063) (lf 122609103241290) (lf 1006739467)) (node (lf 15906349227) (lf 1117002671837872200) (lf 8560172046994641551398) (lf 15906349227)) (node (lf 6510206993) (lf 9150422815860589019164) (lf 6510206993) (lf 6510206993)) (node (lf 1675407238955417700) (lf 1117010363386036310) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10403094675) (lf 3359103) (lf 6936741458422261956616) (lf 10403094675)) (node (lf 135802102669491) (lf 98966515712016) (lf 8560172056890246201400) (lf 135802102669491)) (node (lf 51133398278219) (lf 1135030259721961518) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 860285394758287372) (lf 8389615675) (lf 8389615675))) (node (node (lf 6789122479188201341064) (lf 1135014318682636312) (lf 8559955859918876213260) (lf 6789122479188201341064)) (node (lf 1135011022429913244) (lf 113263388508176) (lf 9003074066341757288518) (lf 1135011022429913244)) (node (lf 860261) (lf 963882482657837110) (lf 860261) (lf 860261)) (node (lf 8658067577) (lf 1004400584578973734) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 172037) (lf 3359031) (lf 1044938474623066172) (lf 172037)) (node (lf 6510092321) (lf 1116992774085738550) (lf 7231970434992514236436) (lf 6510092321)) (node (lf 58829979639883) (lf 9298059816646293913624) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 9298122893429356281928) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3375457) (lf 1098993770618060882) (lf 13624500363)) (node (lf 1378133375436873746) (lf 113260637323342) (lf 7453331375972059414570) (lf 1378133375436873746)) (node (lf 102158438020456222074355730) (lf 1008918477186793500) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443547829) (lf 14966030399) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876947) (lf 10939121680) (lf 7453313342881852227592) (lf 10268876947)) (node (lf 101717107974297) (lf 117653515911184) (lf 1098979471933538360) (lf 101717107974297)) (node (lf 68725718605853) (lf 13691682880) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 76971988475916) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8043618171440365453450) (lf 963877533110681628) (lf 8707664920497642422284) (lf 8043618171440365453450)) (node (lf 614467) (lf 1117010363385823248) (lf 1099005860212703324) (lf 614467)) (node (lf 7986815079) (lf 112162668806202) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 1062972118746890278) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 1044942878508122180) (lf 4764852231)) (node (lf 56628003266567) (lf 1116994973108994106) (lf 8560181044298291658772) (lf 56628003266567)) (node (lf 8634004080183119200394) (lf 8265123213309972791320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 70926084186217) (lf 981902380201885782) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13758472325) (lf 3309929) (lf 1099005865245966440) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 119859854573658) (lf 7231952437086679138354) (lf 8929043885775664726162)) (node (lf 16443285653) (lf 9298167905236374257692) (lf 16443285653) (lf 16443285653)) (node (lf 16577880247) (lf 860290892048072712) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 119857706909712) (lf 882780299929878536) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 138550545711120) (lf 9002956967253887303740) (lf 94905178124558541550665754)) (node (lf 8657838173) (lf 123158993993824) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719037) (lf 1004400583371014164) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127537679366701088780) (lf 109964249595950) (lf 7305793435686459179020) (lf 85837127537679366701088780)) (node (lf 13758931077) (lf 918820096091324440) (lf 13758931077) (lf 13758931077)) (node (lf 1908841) (lf 9298167921729048674362) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 1062954526829281322) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3408159) (lf 1004410481391730744) (lf 90119)) (node (lf 221199) (lf 12080930880) (lf 9003056020057410568204) (lf 221199)) (node (lf 8486466157489772093634) (lf 1116991673835913240) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 1117005965339246656) (lf 7315742795) (lf 7315742795))) (node (node (lf 9739988966106397196292) (lf 3342667) (lf 1044957722384859206) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 138551552344128) (lf 9002812839971183280166) (lf 58827831894059)) (node (lf 113813078204559) (lf 98966516400156) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 9150566958536455831630) (lf 16577880243) (lf 16577880243))) (node (node (lf 2214731789) (lf 3449251) (lf 7305577260705321746440) (lf 2214731789)) (node (lf 31339772796951) (lf 837753097467133968) (lf 7231970454783723536440) (lf 31339772796951)) (node (lf 16711868617) (lf 117661435084846) (lf 16711868617) (lf 16711868617)) (node (lf 141303956283625) (lf 1062924286098661384) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84626873552489231146975240) (lf 112161126023192) (lf 1062924286098636808) (lf 84626873552489231146975240)) (node (lf 1423205656064114716) (lf 123151745286160) (lf 9003056050843736145988) (lf 1423205656064114716)) (node (lf 1892547) (lf 900819985864589366) (lf 1892547) (lf 1892547)) (node (lf 2105535) (lf 122605479362580) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3309867) (lf 1099000916973879352) (lf 1597579)) (node (lf 1564815) (lf 837769597188259894) (lf 8560090972305744085012) (lf 1564815)) (node (lf 13490512069) (lf 927825091357048856) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 1117004871196672072) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3539287) (lf 1062960575552520266) (lf 2885804043)) (node (lf 1941645) (lf 117661435977814) (lf 945847187387596838) (lf 1941645)) (node (lf 7583899665) (lf 85769423683612) (lf 7583899665) (lf 7583899665)) (node (lf 136905641320629) (lf 1117012562409291866) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 3473791) (lf 8560054936911655288840) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 112160655245328) (lf 8560181064089500958776) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 100067638247478) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599027) (lf 846753702135431180) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 107214464581660) (lf 8707610877302113878028) (lf 3959644179)) (node (lf 516151) (lf 13691125776) (lf 1044946171204436042) (lf 516151)) (node (lf 7852564549) (lf 1117004869988712502) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 1004406082137194534) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000343173) (lf 3211577) (lf 891820491177246788) (lf 10000343173)) (node (lf 123156108116120) (lf 102265520652346) (lf 846758099980615700) (lf 123156108116120)) (node (lf 12175328519691862294538) (lf 1008918476918358040) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 9298140907827865796680) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559941) (lf 3514795) (lf 127550328922204) (lf 15944059559941)) (node (lf 102816619602099) (lf 981902379597906006) (lf 8560172049193664806954) (lf 102816619602099)) (node (lf 14698569875) (lf 7896134290838605381660) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 1004379691844468744) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339658901) (lf 100066497314832) (lf 8707691939896383438856) (lf 99516339658901)) (node (lf 12416622745) (lf 138546786975760) (lf 7305793462074738245692) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 136351522422848) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492573) (lf 1044940126306500620) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129237069845) (lf 1008913529384468508) (lf 7305739392490930634764) (lf 51129237069845)) (node (lf 1663171) (lf 1135026961187029008) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 918844287629197370) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 860288695306485802) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79187223900077411688054791) (lf 3195205) (lf 1062957277017636932) (lf 79187223900077411688054791)) (node (lf 12282290311) (lf 109955995164736) (lf 909808494763917332) (lf 12282290311)) (node (lf 112713566560397) (lf 1008889886931681304) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323242088) (lf 1008926176989413466) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 3244397) (lf 1099008059235991647) (lf 1140973579)) (node (lf 101716973740181) (lf 1135026965952036954) (lf 8707709977384637136946) (lf 101716973740181)) (node (lf 47834326425623) (lf 100067638165550) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 882780300131205128) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 10939662352) (lf 7453376393276635529224) (lf 5838921751)) (node (lf 138001394393259) (lf 927841584031383568) (lf 8707908141265799938108) (lf 138001394393259)) (node (lf 843877) (lf 113261778174030) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 846758098034458644) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914386186381) (lf 117658683621422) (lf 8560172032700990390284) (lf 103914386186381)) (node (lf 47834058006599) (lf 8264843990133075312664) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 927851479636181056) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326221) (lf 1004403883919212594) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178789) (lf 1004413779926663224) (lf 9518817189505810874372)) (node (lf 1319067) (lf 13691682979) (lf 8707610881700160389140) (lf 1319067)) (node (lf 8486466157489704943750) (lf 7600878297068635340824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 119854284357696) (lf 8255266891) (lf 8255266891))) (node (node (lf 9740205143287027277828) (lf 3260753) (lf 1098987173548294214) (lf 9740205143287027277828)) (node (lf 12550758539) (lf 927851487487967304) (lf 7231970444888118886438) (lf 12550758539)) (node (lf 999912930287337614) (lf 7379517370382741323804) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 1117005965339525198) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1812111379) (lf 3187075) (lf 8559955857719852957704) (lf 1812111379)) (node (lf 65424767508503) (lf 927825091356721168) (lf 846777891189915704) (lf 65424767508503)) (node (lf 2040009) (lf 1008919572671741998) (lf 2040009) (lf 2040009)) (node (lf 16712114361) (lf 1099000913752653832) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893333) (lf 963877532842246168) (lf 9003074032256896827400) (lf 10268893333)) (node (lf 139100906021045) (lf 112163608395792) (lf 945864779573641286) (lf 139100906021045)) (node (lf 1925283) (lf 100063074844726) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 1062954525352886292) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3457327) (lf 891816086688284732) (lf 1089541)) (node (lf 2214830097) (lf 900827140072210486) (lf 7231952420594004721684) (lf 2214830097)) (node (lf 13490512009) (lf 1134990677303099416) (lf 13490512009) (lf 13490512009)) (node (lf 1639371844329750628) (lf 8265069196502723313736) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033517067) (lf 3490139) (lf 115455097012306) (lf 5033517067)) (node (lf 61026049810471) (lf 123158994116704) (lf 6936777505910978658346) (lf 61026049810471)) (node (lf 1513271053890732048) (lf 8043681221830785957916) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 139104933028069) (lf 1135030259722092640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182728842672787832836) (lf 89620667195420) (lf 7231925392399170682888) (lf 10182728842672787832836)) (node (lf 1515577) (lf 1008892084880637968) (lf 909828285973217336) (lf 1515577)) (node (lf 138003407855819) (lf 1135007173736103990) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 891817738975625228) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 878304192388087836) (lf 7231889365801174908940) (lf 10537361547)) (node (lf 70922862567481) (lf 981897974504865808) (lf 9003074068540780544074) (lf 70922862567481)) (node (lf 16443580645) (lf 9150512902146787754038) (lf 16443580645) (lf 16443580645)) (node (lf 8657969217) (lf 1004413778718703654) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221666949) (lf 3473723) (lf 909834883244310596) (lf 13221666949)) (node (lf 2392068) (lf 112162669617210) (lf 7305793440084505690132) (lf 2392068)) (node (lf 113813212455051) (lf 7896134288639582126104) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449927727) (lf 1117002666804641864) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206980094371930122) (lf 3228003) (lf 129749620613212) (lf 1206980094371930122)) (node (lf 133603213615283) (lf 117660831318102) (lf 8560235099588448108586) (lf 133603213615283)) (node (lf 2007251) (lf 8043744272225569259548) (lf 2007251) (lf 2007251)) (node (lf 7986896951) (lf 1004384089891045384) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147957909) (lf 10939269136) (lf 7453331357280361742344) (lf 12147957909)) (node (lf 1531963) (lf 109963242962960) (lf 8707746011679214305340) (lf 1531963)) (node (lf 778331) (lf 963880283500363848) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 1062926485121916940) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129505521685) (lf 1134996726765027356) (lf 8707691942095406694412) (lf 51129505521685)) (node (lf 1459205866317692932) (lf 136347495825424) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257863) (lf 9150485882748046737466) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 891817740988891178) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 1098986069003329604) (lf 13355786375)) (node (lf 1515687) (lf 113262784528448) (lf 8560235087493820203028) (lf 1515687)) (node (lf 112713499443340) (lf 1134990677303492632) (lf 112713499443340) (lf 112713499443340)) (node (lf 7852679251) (lf 123158993436768) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 3285391) (lf 6936606350433440595976) (lf 5301723147)) (node (lf 134702322573461) (lf 1117015865977405536) (lf 8560172053591711318066) (lf 134702322573461)) (node (lf 12618104422856248573974) (lf 112162668757038) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440295481) (lf 1004411577682149384) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159251) (lf 138549404860432) (lf 8707754990291166740488) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 1135007169977434128) (lf 891820484533469252) (lf 7010609527555859234970)) (node (lf 942183) (lf 119858847940698) (lf 942183) (lf 942183)) (node (lf 1153060609204256956) (lf 882786897200971796) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 6936696433977169445004) (lf 123158389325870) (lf 9002902897670079692812) (lf 6936696433977169445004)) (node (lf 56630687883271) (lf 900803493190025240) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196222757368004680) (lf 1117002666804314176) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227925) (lf 1004411580500721714) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 122607895281720) (lf 1335429)) (node (lf 1826977) (lf 119859855130714) (lf 7231889370199221420052) (lf 1826977)) (node (lf 40136939708425) (lf 9297978751853001097240) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 136347495825472) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490004101) (lf 3227987) (lf 945866985240674378) (lf 13490004101)) (node (lf 1548459) (lf 1008916280780783688) (lf 8707709970787567370278) (lf 1548459)) (node (lf 6510207049) (lf 7379535384781250838556) (lf 6510207049) (lf 6510207049)) (node (lf 13724936103172250681444) (lf 9150566962934502342742) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422773267) (lf 3416479) (lf 6936723444023752441864) (lf 3422773267)) (node (lf 65424633159703) (lf 83570400100368) (lf 7305793459875714990136) (lf 65424633159703)) (node (lf 15101141145) (lf 1008926169741606958) (lf 15101141145) (lf 15101141145)) (node (lf 2056315) (lf 860278797688422412) (lf 2056315) (lf 2056315))) (node (node (lf 10268876937) (lf 1008913529116033048) (lf 7231790286609372577804) (lf 10268876937)) (node (lf 12685058205) (lf 1008916274136809488) (lf 1062958370959097926) (lf 12685058205)) (node (lf 1876069) (lf 900819988549009462) (lf 1876069) (lf 1876069)) (node (lf 1958111) (lf 1098959680724262932) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 105015977672764) (lf 4630585349)) (node (lf 4362346521) (lf 981891933365026870) (lf 828743701471100948) (lf 4362346521)) (node (lf 128106595131529) (lf 8043681219631762702360) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 8043744296414825070664) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 3277149) (lf 1044957723190165586) (lf 11476787339)) (node (lf 1466419) (lf 138552156905596) (lf 7231952432688632627242) (lf 1466419)) (node (lf 12470512453668972421186) (lf 9298059818845317169180) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114357) (lf 122607895044152) (lf 16712114357) (lf 16712114357))) (node (node (lf 1243008891726479364) (lf 10939662403) (lf 9002812823478508863496) (lf 1243008891726479364)) (node (lf 66524816023577) (lf 12079972368) (lf 8707809059874974351416) (lf 66524816023577)) (node (lf 1126021967331803290) (lf 1008908583192756282) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846119099) (lf 909804096918732812) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 900827138327379996) (lf 8707628891700623392780) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 1135020364117164048) (lf 8707908153360427843666) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 9150593966940080570422) (lf 16443547845) (lf 16443547845)) (node (lf 17249018081) (lf 122606687322150) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1004418178778546244) (lf 1543577607)) (node (lf 19596607492) (lf 981886984287633466) (lf 9002893894868871446548) (lf 19596607492)) (node (lf 129207314800843) (lf 9298086838244058185752) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407344877774) (lf 981897982155374670) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 112710479093899) (lf 3178857) (lf 134155384815708) (lf 112710479093899)) (node (lf 133602945163411) (lf 1135024766928781398) (lf 8707908131370195288106) (lf 133602945163411)) (node (lf 16443400341) (lf 981870488190664732) (lf 16443400341) (lf 16443400341)) (node (lf 16712130803) (lf 1004400582565707784) (lf 16712130803) (lf 16712130803))) (node (node (lf 6641530511650192507012) (lf 13691543568) (lf 8707709954294892953608) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 119858847760400) (lf 909830484996472892) (lf 32439015923739)) (node (lf 1827035) (lf 1117002670831239240) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 860278798225293332) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 100066497314862) (lf 7748479264659274694668) (lf 51129237020685)) (node (lf 13758963909) (lf 6715317487938654404632) (lf 13758963909) (lf 13758963909)) (node (lf 16577781959) (lf 1135019268766662714) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 122606955757610) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 945864786217418822) (lf 13355901063)) (node (lf 15637733513) (lf 119859854393408) (lf 1062930883168403476) (lf 15637733513)) (node (lf 129756131000460) (lf 1116978477548290076) (lf 129756131000460) (lf 129756131000460)) (node (lf 8255332435) (lf 138552156323952) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 3178869) (lf 8559919828922833928200) (lf 13892706443)) (node (lf 134702859460757) (lf 136352529055856) (lf 9002902918560800620594) (lf 134702859460757)) (node (lf 135804116066455) (lf 138546787123246) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 74772965220360) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 107214464548888) (lf 8560199052099731406856) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 927843783054671888) (lf 8560199085085080240196) (lf 9224227823600260169882)) (node (lf 13060808272824844976194) (lf 1135030263480287328) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 974959) (lf 909832138022010900) (lf 974959) (lf 974959))) (node (node (lf 846763051944411276) (lf 136352529055790) (lf 945832893736435724) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 98966247571480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 119860458373184) (lf 15638257865) (lf 15638257865)) (node (lf 3375385) (lf 122607492628530) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 1099000916571226162) (lf 90117)) (node (lf 516129) (lf 102266662314042) (lf 1062926485121892364) (lf 516129)) (node (lf 118211393151111) (lf 981883685014552600) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 963883575726948416) (lf 1925227) (lf 1925227))) (node (node (lf 40133852209159) (lf 3244363) (lf 122608834805830) (lf 40133852209159)) (node (lf 127555698213000) (lf 136350381572160) (lf 6936741474914936373286) (lf 127555698213000)) (node (lf 61028197556295) (lf 963869286773473308) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 9298122896727891165262) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973577) (lf 3252619) (lf 6789068426640514777096) (lf 1140973577)) (node (lf 1098981675520925844) (lf 83565970915344) (lf 1098976173398655026) (lf 1098981675520925844)) (node (lf 1761433) (lf 1008916274136809518) (lf 1761433) (lf 1761433)) (node (lf 136905775554793) (lf 1044909887320743944) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18143619751945) (lf 89620398735384) (lf 8707809033486695284744) (lf 18143619751945)) (node (lf 68723839311901) (lf 13690732560) (lf 1062957271447470148) (lf 68723839311901)) (node (lf 1876131) (lf 918836590779252790) (lf 1876131) (lf 1876131)) (node (lf 2105591) (lf 1004418175557320724) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597575) (lf 3326247) (lf 1062972119954849848) (lf 1597575)) (node (lf 1237135) (lf 13087703152) (lf 6789203541226405904404) (lf 1237135)) (node (lf 4899512329) (lf 9297996766251510611992) (lf 4899512329) (lf 4899512329)) (node (lf 16846250155) (lf 981896882375311432) (lf 16846250155) (lf 16846250155))) (node (node (lf 1812045835) (lf 3408215) (lf 1044946177043005514) (lf 1812045835)) (node (lf 15906201741) (lf 1135017068199903304) (lf 8707745999584586399782) (lf 15906201741)) (node (lf 7583948817) (lf 900805692213428252) (lf 7583948817) (lf 7583948817)) (node (lf 1675407239156768868) (lf 1008926170815397978) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 12013707411) (lf 3383707) (lf 7231889363602151653384) (lf 12013707411)) (node (lf 100617327796375) (lf 837755296490422288) (lf 8707746009480191049784) (lf 100617327796375)) (node (lf 67626206978131) (lf 136347495825454) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332411) (lf 1004400582834143244) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 89620667023388) (lf 8707529812508821061644) (lf 1269787)) (node (lf 1564735) (lf 117661435084816) (lf 945866978596896842) (lf 1564735)) (node (lf 7852630117) (lf 981896881167351862) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 1004403883113906214) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 1044957721713770556) (lf 4630683653)) (node (lf 10805813401) (lf 1116999922186387510) (lf 7305757411287486660628) (lf 10805813401)) (node (lf 12175328519692063694914) (lf 927853683625541656) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15906676941) (lf 8265123239698251857992) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 3408225) (lf 1098993765584724050) (lf 7453250302387237781643)) (node (lf 1378164162030911539) (lf 113262784806990) (lf 846770194608521258) (lf 1378164162030911539)) (node (lf 14698602707) (lf 112160655933468) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040563618513076) (lf 127558314950719) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 12080930832) (lf 7748461248061741924360) (lf 10537312403)) (node (lf 136901614297269) (lf 123151745138704) (lf 8707908139066776682552) (lf 136901614297269)) (node (lf 68725987057693) (lf 113261777895488) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558125) (lf 105012756447244) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 981874339434151964) (lf 9002812825677532119052) (lf 1286173)) (node (lf 680003) (lf 1135024762163740688) (lf 1099008059235991644) (lf 680003)) (node (lf 7047274567) (lf 1008908577555349562) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 1098983323579875366) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 1044942872669577284) (lf 2617434119)) (node (lf 56628540137479) (lf 1135009371618508858) (lf 8707754996888236507156) (lf 56628540137479)) (node (lf 8634058123378647646346) (lf 981868289167409176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584194665) (lf 1008923977966157910) (lf 7584194665) (lf 7584194665))) (node (node (lf 13758603405) (lf 3342697) (lf 1099005860212703327) (lf 13758603405)) (node (lf 8929061900174174208146) (lf 1117012565295038554) (lf 9002839868166017318962) (lf 8929061900174174208146)) (node (lf 134154513055892) (lf 1116978477548830748) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577781975) (lf 846751503112175624) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 119859854393360) (lf 8560172030501967134728) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 100059853537296) (lf 1044938474623041596) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 13691682928) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653501) (lf 828743699524943892) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280084) (lf 13691543598) (lf 7453367388276404027404) (lf 85837127663781805736280084)) (node (lf 15369543813) (lf 7600761203478323494936) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642343) (lf 1135009369001164858) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 1062942977796333610) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 891817741928415288) (lf 155655)) (node (lf 778267) (lf 12080144448) (lf 9003074034455920082956) (lf 778267)) (node (lf 7896134315035445444742) (lf 1135006072345427992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 981902372551442496) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205138888510980100) (lf 3178833) (lf 1062958376529264710) (lf 9740205138888510980100)) (node (lf 1342104577880973322) (lf 112163608395843) (lf 6936804525309719674918) (lf 1342104577880973322)) (node (lf 131405532717199) (lf 1135006072613863452) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 1008919573745631310) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 3473785) (lf 7453151213295266594824) (lf 10035172900632860393480)) (node (lf 65424767508531) (lf 83567178874896) (lf 7305757431078695960632) (lf 65424767508531)) (node (lf 1843401) (lf 123158993305646) (lf 1843401) (lf 1843401)) (node (lf 17249018101) (lf 1098953083654234120) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598996) (lf 112163273506840) (lf 1098953083654471688) (lf 10330428900450345598996)) (node (lf 1423205656265465884) (lf 7516717072) (lf 9003074065242245660740) (lf 1423205656265465884)) (node (lf 1892515) (lf 112162400370742) (lf 1892515) (lf 1892515)) (node (lf 2056439) (lf 1044940126843371540) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3326251) (lf 882810542942093372) (lf 1335443)) (node (lf 8191210140627507527822) (lf 100066497396790) (lf 8707664924895688933396) (lf 8191210140627507527822)) (node (lf 128106595147973) (lf 981868287690801176) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930661) (lf 1135019269706186824) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033287691) (lf 3359067) (lf 1062960569982378058) (lf 5033287691)) (node (lf 15906349197) (lf 119860458971226) (lf 8707809049979369701414) (lf 15906349197)) (node (lf 7584096273) (lf 1116978477548437532) (lf 7584096273) (lf 7584096273)) (node (lf 16980549875) (lf 1135026961187209306) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 8707628889501600137224) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 927827290380009488) (lf 8707755016679445807160) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 900819993112412214) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599019) (lf 882810539720867852) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644171) (lf 819744752848519196) (lf 9002758782482003574796) (lf 3959644171)) (node (lf 516143) (lf 136353133035536) (lf 1062960569982353482) (lf 516143)) (node (lf 958565) (lf 1135019268498227254) (lf 958565) (lf 958565)) (node (lf 8658034785) (lf 882810541465698342) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 891820484734795844) (lf 13221568645)) (node (lf 1368227) (lf 107214866481210) (lf 8560136008302017871892) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 112160387498008) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 1008916275210747976) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887580933094851559428) (lf 3539297) (lf 127558314950748) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 1008923975214694486) (lf 8707746001783609655338) (lf 100617462112403)) (node (lf 16309182611) (lf 8043708243428550230044) (lf 16309182611) (lf 16309182611)) (node (lf 8121147479) (lf 666607515869544456) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537345173) (lf 107214597963792) (lf 9002839845076273135624) (lf 10537345173)) (node (lf 16711622837) (lf 100067638165520) (lf 7748515319844572790844) (lf 16711622837)) (node (lf 1567320846489067548) (lf 138550545711168) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329366109) (lf 1044912086343999500) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 89620667564060) (lf 7748461250260765179916) (lf 51129237069837)) (node (lf 1728707) (lf 123152819290128) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8043681238323460374586) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 882810541734133802) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 1062957271447494724) (lf 9597689991)) (node (lf 15503646887) (lf 109964249595968) (lf 8560199058696801173524) (lf 15503646887)) (node (lf 130305886871693) (lf 9150593950447406153752) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 119860458553434) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 3260781) (lf 1099008066416705644) (lf 3154255887)) (node (lf 134702591025331) (lf 123156241973344) (lf 9002857882564526833714) (lf 134702591025331)) (node (lf 65426781003799) (lf 102266661453870) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 1004410478170505224) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 13087146000) (lf 7748524298456525225992) (lf 10268893331)) (node (lf 102816351084699) (lf 1008906378532012048) (lf 9003056046445689634876) (lf 102816351084699)) (node (lf 876645) (lf 1008923976355545174) (lf 876645) (lf 876645)) (node (lf 1153060609606975676) (lf 1004406080929234964) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88521223348365) (lf 119857706909742) (lf 8707745985290935238668) (lf 88521223348365)) (node (lf 56630687899719) (lf 702645112269930520) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205487820872) (lf 981894675969933376) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490065) (lf 846774592856358962) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 945860937456959544) (lf 1106053)) (node (lf 1319063) (lf 117659825102934) (lf 9002758786880050085908) (lf 1319063)) (node (lf 1646665) (lf 8043600154838469885976) (lf 1646665) (lf 1646665)) (node (lf 8255266859) (lf 123152819290176) (lf 8255266859) (lf 8255266859))) (node (node (lf 10268778631) (lf 3293521) (lf 1098987168514957382) (lf 10268778631)) (node (lf 15772115115) (lf 963880284506996808) (lf 7305757421183091310630) (lf 15772115115)) (node (lf 1071978770998050958) (lf 918834390011133980) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 1135020364117442638) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 3219847) (lf 8707529810309797806088) (lf 3422724115)) (node (lf 30239992635415) (lf 963853888912556048) (lf 8560136028093227171896) (lf 30239992635415)) (node (lf 1646745) (lf 113257214492718) (lf 1646745) (lf 1646745)) (node (lf 17249018089) (lf 860268902083624972) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268893321) (lf 981874339165716504) (lf 6567707499954620760076) (lf 10268893321)) (node (lf 12685107357) (lf 927851479636181008) (lf 8560235114981610897478) (lf 12685107357)) (node (lf 1990851) (lf 1135007169977516086) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 1062930883168428052) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3506479) (lf 945859282216828988) (lf 872488965)) (node (lf 4362346525) (lf 112162401181750) (lf 7305739396888977145876) (lf 4362346525)) (node (lf 128106595147913) (lf 918844285347495960) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639378441600868458) (lf 927851481917931592) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9597722763) (lf 3539291) (lf 122609640112210) (lf 9597722763)) (node (lf 61026049810447) (lf 13691543664) (lf 8707664936990316838954) (lf 61026049810447)) (node (lf 1513271053890682896) (lf 8265042150715703230492) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16980582645) (lf 9298276029010826690656) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182728842672787832836) (lf 10939293742) (lf 7453286321284087955464) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 85769423388688) (lf 9002920936257845018680) (lf 35737953558553)) (node (lf 1126021967331868874) (lf 102266661503034) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315707) (lf 891789698409218060) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 89620667170844) (lf 7748398199865981878284) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 1008919572671741968) (lf 1044950569250947154) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 8043744286519220420662) (lf 15638241477) (lf 15638241477)) (node (lf 8657838145) (lf 945860936248999974) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 882786900221427845) (lf 3506491) (lf 1004413780731969604) (lf 882786900221427845)) (node (lf 2392164) (lf 927843788759089210) (lf 882786896999645204) (lf 2392164)) (node (lf 129207314784459) (lf 8265069170114444247064) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 1135017065582559304) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094170578948) (lf 3260771) (lf 129757338239068) (lf 1206980094170578948)) (node (lf 133602810945683) (lf 1117010366271782998) (lf 9002956957358282653738) (lf 133602810945683)) (node (lf 1728661) (lf 8265105201110486532124) (lf 1728661) (lf 1728661)) (node (lf 7986798679) (lf 1004393985495842824) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312389) (lf 13086752784) (lf 7748479262460251439112) (lf 10537312389)) (node (lf 33539064487979) (lf 13691682832) (lf 9002893916859104002108) (lf 33539064487979)) (node (lf 778327) (lf 981894682009878600) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 1098983321835044876) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537319477261) (lf 1135014318951071772) (lf 9002839847275296391180) (lf 33537319477261)) (node (lf 11953940559313576148996) (lf 138546787516432) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 9298059835337991585850) (lf 15638257831) (lf 15638257831)) (node (lf 3408135) (lf 1004411579963850794) (lf 3408135) (lf 3408135)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 1099000917779185732) (lf 11208351879)) (node (lf 1368201) (lf 117658683621440) (lf 8707809040083765051412) (lf 1368201)) (node (lf 1062962225558880396) (lf 9298275989428408090648) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679219) (lf 1117015866581385312) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 3457393) (lf 7231754255613330292744) (lf 3154239495)) (node (lf 103916265447573) (lf 1135030262339436640) (lf 8707746006181656166450) (lf 103916265447573)) (node (lf 14430134471) (lf 109955995140142) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 909832137216704520) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642899) (lf 138551552344080) (lf 9002902895471056437256) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 102258876825616) (lf 8560181070686570725444) (lf 9224227824150620029098)) (node (lf 942187) (lf 1135026964945403994) (lf 942187) (lf 942187)) (node (lf 1056887) (lf 1004410478975811604) (lf 1056887) (lf 1056887))) (node (node (lf 720662262378037388) (lf 10939662382) (lf 7748542315054057996300) (lf 720662262378037388)) (node (lf 98531217821735768226848834) (lf 1008889885857529880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860044872) (lf 1135017065582231616) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277077) (lf 909832140035276850) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1044940129259290680) (lf 1597573)) (node (lf 1269911) (lf 123157383241824) (lf 765693306687799316) (lf 1269911)) (node (lf 7047028807) (lf 837753097870065688) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 138546787516480) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490135177) (lf 3277139) (lf 945866978798223434) (lf 13490135177)) (node (lf 1400973) (lf 109962102440008) (lf 7305793449980110340134) (lf 1400973)) (node (lf 7583948873) (lf 918836589034422300) (lf 7583948873) (lf 7583948873)) (node (lf 13724936103172250681444) (lf 9298140915524447191126) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570256915) (lf 3441021) (lf 7231871349203642138632) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 1116976278524854288) (lf 7453367412465659838520) (lf 93696104730989123407855638)) (node (lf 16711950489) (lf 119854284357678) (lf 16711950489) (lf 16711950489)) (node (lf 8389615731) (lf 1004393985764278284) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416393365) (lf 89620399128600) (lf 7453151215494289850380) (lf 12416393365)) (node (lf 16980091061) (lf 109958679560208) (lf 1098987168514932806) (lf 16980091061)) (node (lf 7315726437) (lf 9150485880549023481910) (lf 7315726437) (lf 7315726437)) (node (lf 1958079) (lf 1099000914557960212) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 103360469106748) (lf 1409392645)) (node (lf 6509830169) (lf 1008906383028650038) (lf 8560117993903508357140) (lf 6509830169)) (node (lf 15638012041) (lf 8265042148516679974936) (lf 15638012041) (lf 15638012041)) (node (lf 16980484331) (lf 8265105225299742343240) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 3293533) (lf 1062964973599031378) (lf 13624270987)) (node (lf 32439284424723) (lf 963883583041880142) (lf 828755796099006506) (lf 32439284424723)) (node (lf 12470404365078690807826) (lf 927853683893977116) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549861) (lf 122608700391487) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243008891927830532) (lf 89620398407696) (lf 6936804508817045258248) (lf 1243008891927830532)) (node (lf 1405189058732695606) (lf 4295344144) (lf 9002956965054864048184) (lf 1405189058732695606)) (node (lf 9224371956382669815962) (lf 102266661896250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 945860934504169484) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 112161126055964) (lf 9002776796880513089548) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 981902372551442448) (lf 9003056058540317540434) (lf 11806492703664705568800)) (node (lf 1099008067021611204) (lf 1116992771199991862) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304157634784) (lf 1044957720237375526) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 107764958068804) (lf 2617319431)) (node (lf 1368103) (lf 981891933633462330) (lf 7453376399873705295892) (lf 1368103)) (node (lf 120410416439435) (lf 8043744270026546003992) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129856946281) (lf 1008919579919646798) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758472331) (lf 3211625) (lf 1062977068226936936) (lf 13758472331)) (node (lf 133603213598867) (lf 1008926174237950042) (lf 9003056036550084984874) (lf 133603213598867)) (node (lf 2007237) (lf 9150566931048665137180) (lf 2007237) (lf 2007237)) (node (lf 16712130791) (lf 828737102455177224) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 113260637044752) (lf 9002857859474782650376) (lf 1237015)) (node (lf 67623924949035) (lf 123157382692880) (lf 8560199080687033729084) (lf 67623924949035)) (node (lf 1827031) (lf 1135017069340753992) (lf 1827031) (lf 1827031)) (node (lf 139105067245757) (lf 1004393986301149204) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569877) (lf 102265520603182) (lf 846753701934104588) (lf 51131384569877)) (node (lf 15369576645) (lf 6862891440528599253016) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 8265069188806141919290) (lf 16577781927) (lf 16577781927)) (node (lf 3227913) (lf 1044940128319766570) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 945864779774967878) (lf 13356032135)) (node (lf 1515657) (lf 123156241842240) (lf 1098959680724238356) (lf 1515657)) (node (lf 1695823) (lf 837768497206870044) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 8043744299713359953998) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 3195253) (lf 8707493781512778776584) (lf 13892706439)) (node (lf 846777897163571348) (lf 138549404860528) (lf 9002920932959310135346) (lf 846777897163571348)) (node (lf 9076798001593970114710) (lf 112163608395822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 105012488011784) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7896026202252887867526) (lf 819744752580083736) (lf 8707773004689676255240) (lf 7896026202252887867526)) (node (lf 1548349) (lf 963872580610506768) (lf 8707773037675025088580) (lf 1548349)) (node (lf 1892581) (lf 136351522422896) (lf 1892581) (lf 1892581)) (node (lf 974943) (lf 909808494965243924) (lf 974943) (lf 974943))) (node (node (lf 846764701413179532) (lf 138549404860462) (lf 8560235083095773691916) (lf 846764701413179532)) (node (lf 118211393167559) (lf 900818891721736216) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016101) (lf 123158993305664) (lf 16712016101) (lf 16712016101)) (node (lf 3424537) (lf 1044940128856637490) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 846777891391242296) (lf 155653)) (node (lf 778273) (lf 102266661527610) (lf 1098955282677727244) (lf 778273)) (node (lf 127007486173319) (lf 1008905282778824728) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449976939) (lf 1008919572671742016) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745036271621) (lf 3260747) (lf 1044943978019749958) (lf 13745036271621)) (node (lf 1400875) (lf 136352529055808) (lf 8560054953404329705510) (lf 1400875)) (node (lf 43435743043599) (lf 981883685282988060) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 8265123242996786741326) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143082815497) (lf 3375481) (lf 6936642379230459625480) (lf 18143082815497)) (node (lf 1499191) (lf 98966247243792) (lf 9003056040948131495986) (lf 1499191)) (node (lf 15101255881) (lf 1117002666804314158) (lf 15101255881) (lf 15101255881)) (node (lf 16712130805) (lf 1044957718224109576) (lf 16712130805) (lf 16712130805))) (node (node (lf 31338296188949) (lf 107212584779800) (lf 9002956938666584981512) (lf 31338296188949)) (node (lf 1423172670715281436) (lf 113254932676624) (lf 1098986069003305028) (lf 1423172670715281436)) (node (lf 1925351) (lf 9150422830154240180278) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 105013293318164) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3162411) (lf 1098983324787834936) (lf 1204363)) (node (lf 1564823) (lf 138550546030716) (lf 7231925398996240449556) (lf 1564823)) (node (lf 57729259970569) (lf 900803493190172696) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 1008918480139583560) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3424599) (lf 1044946171204460618) (lf 2885787659)) (node (lf 1548429) (lf 1135017070347386952) (lf 9002893904764476096550) (lf 1548429)) (node (lf 7584096329) (lf 112160655540252) (lf 7584096329) (lf 7584096329)) (node (lf 139104933028083) (lf 9150593986731289870426) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 3408255) (lf 7453250292487068925960) (lf 12013723795)) (node (lf 135801968418983) (lf 85766202163216) (lf 9002893914660080746552) (lf 135801968418983)) (node (lf 51133398278171) (lf 138546787516462) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255266875) (lf 860288693293219852) (lf 8255266875) (lf 8255266875))) (node (node (lf 3959660571) (lf 107212853067804) (lf 9002677717688710758412) (lf 3959660571)) (node (lf 532543) (lf 119860458373136) (lf 8560235117180634153034) (lf 532543)) (node (lf 7315693637) (lf 1008918478931623990) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 860290894061338662) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 565253) (lf 3473719) (lf 1098981670956818492) (lf 565253)) (node (lf 15100813469) (lf 1135007172595253302) (lf 7453331363877431509012) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 963882480644571160) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484301) (lf 981894677446475848) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 3440993) (lf 1099000918718709842) (lf 1155085)) (node (lf 1378164161762451474) (lf 1135020366734786638) (lf 8560136020396645777450) (lf 1378164161762451474)) (node (lf 14430134419) (lf 1117004868243882012) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 860264503768612872) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 12080144400) (lf 828737104401334280) (lf 12147925139)) (node (lf 12416639129) (lf 7516569616) (lf 9003056044246666379320) (lf 12416639129)) (node (lf 1567320846489067610) (lf 123157382692928) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889558109) (lf 76972190040076) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 15944730714125) (lf 981891931620196380) (lf 6936804511016068513804) (lf 15944730714125)) (node (lf 1614019) (lf 1008926169741606928) (lf 9003074085033454960744) (lf 1614019)) (node (lf 7047274535) (lf 102262098100282) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 1098969576328912934) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 1044957722250641476) (lf 4764917767)) (node (lf 1324114368627269638) (lf 1135014320964337722) (lf 9002902902068126203924) (lf 1324114368627269638)) (node (lf 8634058124478159274122) (lf 9150566928849641881624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8657969261) (lf 117661435297878) (lf 8657969261) (lf 8657969261))) (node (node (lf 918820095354028164) (lf 3178861) (lf 1099005867393450088) (lf 918820095354028164)) (node (lf 8929061901273685835922) (lf 1117012567442522202) (lf 7305757427780161077298) (lf 8929061901273685835922)) (node (lf 1761367) (lf 1134992876326748188) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 882780298319224840) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691175943) (lf 123156241842192) (lf 8707745983091911983112) (lf 3691175943)) (node (lf 103916399648939) (lf 900819985864507408) (lf 1062952873400959036) (lf 103916399648939)) (node (lf 17248821409) (lf 138552156782716) (lf 17248821409) (lf 17248821409)) (node (lf 139104664527037) (lf 860288693830090772) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663781805736280076) (lf 113260637044782) (lf 7748515293456293724172) (lf 85837127663781805736280076)) (node (lf 8412634141899923931268) (lf 7895909108658213191704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 9298276008120105762874) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260685) (lf 1062972119015325738) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 1004411580903374904) (lf 155659)) (node (lf 778263) (lf 13087703104) (lf 6789149498030877360148) (lf 778263)) (node (lf 8486430125394151096454) (lf 7379517368183718068248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 1008923970718318656) (lf 7449960523) (lf 7449960523))) (node (node (lf 9740205143286557491204) (lf 3211601) (lf 1062958370959122502) (lf 9740205143286557491204)) (node (lf 1342130966160039946) (lf 112163609403464) (lf 7231952430489609371686) (lf 1342130966160039946)) (node (lf 131405532684431) (lf 6863008536317934354460) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 9150593980134220103758) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 3506553) (lf 7748299118475156291592) (lf 1204243)) (node (lf 31339772698647) (lf 900803493189845008) (lf 7453331383668640809016) (lf 31339772698647)) (node (lf 2040033) (lf 13691125806) (lf 2040033) (lf 2040033)) (node (lf 16712114409) (lf 1098983321566609416) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428900450345598984) (lf 927848735823216664) (lf 8707908112678497615880) (lf 10330428900450345598984)) (node (lf 12685107381) (lf 136347495432208) (lf 7748542346939895201862) (lf 12685107381)) (node (lf 1990891) (lf 927841584031465526) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 1044916484390510612) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3359023) (lf 882808887433527356) (lf 1597587)) (node (lf 1318945) (lf 107214598045750) (lf 9002812830075578630164) (lf 1318945)) (node (lf 110514274869385) (lf 1008889885857677336) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 7896134315027861192776) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885902347) (lf 3391835) (lf 1098989367538212938) (lf 2885902347)) (node (lf 129754989936780) (lf 119860459233370) (lf 1062940778773053478) (lf 129754989936780)) (node (lf 1513271053890732104) (lf 918844285615931420) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 139104664576181) (lf 9298276025712291807322) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 3539327) (lf 9002776794681489833992) (lf 1220629)) (node (lf 9076653869361651826838) (lf 963856087935844368) (lf 9002902921859335503928) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 100067638640694) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 882782499154460684) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 878301993364799516) (lf 6789167508031340363788) (lf 6107389979)) (node (lf 1564859) (lf 138552156323856) (lf 1098989367538188362) (lf 1564859)) (node (lf 827461) (lf 8265069186607118663734) (lf 827461) (lf 827461)) (node (lf 8658034753) (lf 1004410480183771174) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 1004411581708681284) (lf 10000375941)) (node (lf 1400995) (lf 900822190994817082) (lf 8707709960891962720276) (lf 1400995)) (node (lf 120410416455883) (lf 1117004867975446552) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 9150593976835685220424) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 129749620588607) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 1008923977362178134) (lf 9002893906963499352106) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 8265069172313467502620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 860268901815189512) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 102265520603152) (lf 7231970428395444469768) (lf 99516071190661)) (node (lf 16711622809) (lf 102266661453840) (lf 882808887232200764) (lf 16711622809)) (node (lf 1826911) (lf 112163609280584) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 1044957718492545036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143888187405) (lf 107212853608476) (lf 828739303424589836) (lf 18143888187405)) (node (lf 1613893) (lf 1117015860944044048) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8265042167208377647162) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 882798991828877354) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 1062972120760156228) (lf 10134560903)) (node (lf 15503515783) (lf 13691543616) (lf 9002920916466635718676) (lf 15503515783)) (node (lf 130305886822541) (lf 9298167903037351002136) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 1117012568046501978) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301739535) (lf 3309933) (lf 5460866824533992112136) (lf 5301739535)) (node (lf 103915996995733) (lf 123158389456992) (lf 7748515314347014651954) (lf 103915996995733)) (node (lf 12618104422856248672326) (lf 109963242962990) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393833) (lf 891817738707189768) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893319) (lf 136350381572112) (lf 891787499184635912) (lf 10268893319)) (node (lf 138001260109995) (lf 100063074762768) (lf 9003074060844199149628) (lf 138001260109995)) (node (lf 942181) (lf 117659824685142) (lf 942181) (lf 942181)) (node (lf 1153060609606910140) (lf 882786895388991508) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103914654638221) (lf 123156241842222) (lf 9002893890470824935436) (lf 103914654638221)) (node (lf 56630687948871) (lf 9150287705672744402968) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044900) (lf 1008916274136809536) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178773) (lf 882810542271004722) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 945857083193573432) (lf 1138821)) (node (lf 1319055) (lf 117660831875158) (lf 6789167512429386874900) (lf 1319055)) (node (lf 4899528773) (lf 8264961083723387158552) (lf 4899528773) (lf 4899528773)) (node (lf 7181262891) (lf 1117015860944044096) (lf 7181262891) (lf 7181262891))) (node (node (lf 13490004103) (lf 3342673) (lf 1099000917913403462) (lf 13490004103)) (node (lf 15771984011) (lf 981894683016511560) (lf 7453331373773036159014) (lf 15771984011)) (node (lf 1071978770998018190) (lf 8264961085922410414108) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867123) (lf 8265123247394833252438) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570207763) (lf 3375485) (lf 9002677715489687502856) (lf 5570207763)) (node (lf 65424633258023) (lf 981868287690473488) (lf 8707709980683172020280) (lf 65424633258023)) (node (lf 2039961) (lf 1008923970718318638) (lf 2039961) (lf 2039961)) (node (lf 17249018041) (lf 666609717040283660) (lf 17249018041) (lf 17249018041))) (node (node (lf 88520954912905) (lf 981891931351760920) (lf 6789068428839538032652) (lf 88520954912905)) (node (lf 16980091067) (lf 963880277192015888) (lf 8707809067571555745862) (lf 16980091067)) (node (lf 1990819) (lf 918844287360761910) (lf 1990819) (lf 1990819)) (node (lf 2023647) (lf 1062972117538930708) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 1004418178241675324) (lf 1409359877)) (node (lf 6509830173) (lf 963870386754863158) (lf 7453313349478921994260) (lf 6509830173)) (node (lf 15638012101) (lf 7600959361861928157208) (lf 15638012101) (lf 15638012101)) (node (lf 1639378441399517284) (lf 9150512912042392404040) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403029131) (lf 3178845) (lf 1044950575089516626) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 136353133650040) (lf 9002812842170206535722) (lf 11142328850567594852366)) (node (lf 1728595) (lf 900805694897848348) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 122605479125012) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1243008891927830546) (lf 13691543619) (lf 8560090965708674318344) (lf 1243008891927830546)) (node (lf 66524816023607) (lf 1116978477548142608) (lf 945857082992246840) (lf 66524816023607)) (node (lf 999919527894007962) (lf 900822192135667770) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250203) (lf 1004411577950584844) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 107212853215260) (lf 765688908641288204) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 113257214492688) (lf 1062964968028864594) (lf 11806492703664705601592)) (node (lf 16443613413) (lf 963870383332311094) (lf 16443613413) (lf 16443613413)) (node (lf 17249050873) (lf 1004418176765280294) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1105927) (lf 3522875) (lf 945863686705791044) (lf 1105927)) (node (lf 19596607492) (lf 963872585778118714) (lf 8560172037099036901396) (lf 19596607492)) (node (lf 120410282221707) (lf 927825093638864920) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943823) (lf 9298276015816687157320) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206980094371930116) (lf 3309923) (lf 134153237332060) (lf 1206980094371930116)) (node (lf 102816619585683) (lf 1117010368419266646) (lf 1044928579018391594) (lf 102816619585683)) (node (lf 16443400389) (lf 963856089681149980) (lf 16443400389) (lf 16443400389)) (node (lf 7986798647) (lf 860280996443275272) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147990677) (lf 109962102112272) (lf 846751502910849032) (lf 12147990677)) (node (lf 67624059232307) (lf 113261777895440) (lf 8560181066288524214332) (lf 67624059232307)) (node (lf 778319) (lf 1008916279774150728) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 1098955282677751820) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129505521677) (lf 12080930862) (lf 7231970430594467725324) (lf 51129505521677)) (node (lf 11953940559313576148996) (lf 1135043453861691408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 112162669199418) (lf 16040911047) (lf 16040911047)) (node (lf 3457287) (lf 909832139498405930) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 909835989198389318) (lf 13355835527)) (node (lf 1908903) (lf 117660831105088) (lf 9002956945263654748180) (lf 1908903)) (node (lf 129756131049612) (lf 900805692213280796) (lf 129756131049612) (lf 129756131049612)) (node (lf 7986896979) (lf 1135030265090900064) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 3482023) (lf 7748263089678137262088) (lf 5301723143)) (node (lf 134702859493557) (lf 1135030264486920288) (lf 9002893911361545863218) (lf 134702859493557)) (node (lf 16577650887) (lf 123151745286190) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 945860934235734024) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 878287699444989976) (lf 7748542312855034740744) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 900822184887795728) (lf 8707755023276515573828) (lf 9224227824150620029082)) (node (lf 876611) (lf 123157382824032) (lf 876611) (lf 876611)) (node (lf 1056863) (lf 891817739512496148) (lf 1056863) (lf 1056863))) (node (node (lf 846764701413228692) (lf 13087146030) (lf 909804096717406220) (lf 846764701413228692)) (node (lf 98530627489893313900199942) (lf 83570400280600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860028488) (lf 113263388508224) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293461) (lf 945860937054306354) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1044957721445335096) (lf 1138823)) (node (lf 1269903) (lf 123158390014048) (lf 8560054943508725055508) (lf 1269903)) (node (lf 4899528713) (lf 7379535382582227583000) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 1135043453861691456) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803497552822404) (lf 3293523) (lf 111063492952138) (lf 900803497552822404)) (node (lf 1941675) (lf 109958679560259) (lf 7453367402570055188518) (lf 1941675)) (node (lf 5302198289) (lf 8264979100320919928860) (lf 5302198289) (lf 5302198289)) (node (lf 1675407239156768882) (lf 1008923971792142422) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5570453523) (lf 3506557) (lf 9002758780282980319240) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1134990677302771728) (lf 7748515317645549535288) (lf 93696104730989123407757334)) (node (lf 1117015867253129368) (lf 123152819290158) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615723) (lf 860280996711710732) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805780617) (lf 107212585173016) (lf 7748299120674179547148) (lf 10805780617)) (node (lf 139100905971869) (lf 1117002666804314128) (lf 8707908146763358076998) (lf 139100905971869)) (node (lf 7852597349) (lf 9298059833138968330294) (lf 7852597349) (lf 7852597349)) (node (lf 9445859000902036996286) (lf 1004396186532397094) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 106501) (lf 3277107) (lf 122608163717180) (lf 106501)) (node (lf 4362346513) (lf 1008913531129298998) (lf 8707691946493453205524) (lf 4362346513)) (node (lf 1044945627757707400) (lf 900803495874592792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726093) (lf 963880278936961096) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476885643) (lf 3342685) (lf 1062964968028889170) (lf 11476885643)) (node (lf 63225878470707) (lf 1008919577168183374) (lf 9002839863767970807850) (lf 63225878470707)) (node (lf 12470512451469747699730) (lf 963882480913006620) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664461493) (lf 107764958093380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321931657363) (lf 89620666875920) (lf 7231952413996934955016) (lf 86321931657363)) (node (lf 1405189058732695576) (lf 109955994992656) (lf 1044936275599786040) (lf 1405189058732695576)) (node (lf 68725987057755) (lf 1135009372759359546) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 945832893937762316) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 927831143905607708) (lf 6936777489418304241676) (lf 14698111115)) (node (lf 565315) (lf 1008923970718318608) (lf 9003074072938827055186) (lf 565315)) (node (lf 1892455) (lf 9298276005921082507318) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 1062954526560845862) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 107758515617860) (lf 4764803079)) (node (lf 30239724199943) (lf 1008908582051905594) (lf 7748524305053594992660) (lf 30239724199943)) (node (lf 8634058124478226456770) (lf 8265105198911463276568) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211053) (lf 113263388786766) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537246853) (lf 3228009) (lf 1062977062656868447) (lf 10537246853)) (node (lf 6863008549520194945170) (lf 1008926176385433690) (lf 9003074050948594499626) (lf 6863008549520194945170)) (node (lf 1613973) (lf 1008892085954936860) (lf 1613973) (lf 1613973)) (node (lf 16712130743) (lf 860288693024784392) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 117658683621392) (lf 7305793433487435923464) (lf 3691192343)) (node (lf 67623924883483) (lf 12080513040) (lf 945859282015502396) (lf 67623924883483)) (node (lf 1827023) (lf 117661435854934) (lf 1827023) (lf 1827023)) (node (lf 139105067180221) (lf 860280997248581652) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569869) (lf 10939269166) (lf 8560136003903971360780) (lf 51131384569869)) (node (lf 13490495621) (lf 702645109048705048) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 927843785336537146) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 1044928579018416170) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 1004418178912763974) (lf 7305658333200028598407)) (node (lf 1908921) (lf 123158389325888) (lf 8707908119275567382548) (lf 1908921)) (node (lf 5302214727) (lf 98966516006940) (lf 5302214727) (lf 5302214727)) (node (lf 7718199347) (lf 8265105228598277226574) (lf 7718199347) (lf 7718199347))) (node (node (lf 113259295359110) (lf 3277173) (lf 9002641686692668473352) (lf 113259295359110)) (node (lf 1098981675520925874) (lf 138551552344176) (lf 9002956961756329164850) (lf 1098981675520925874)) (node (lf 1843415) (lf 927851479636181038) (lf 1843415) (lf 1843415)) (node (lf 13872496543863466164280) (lf 74773166784520) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1253401) (lf 878301993096364056) (lf 9002920909869565952008) (lf 1253401)) (node (lf 35738222026781) (lf 102262098051088) (lf 8560235113882099269700) (lf 35738222026781)) (node (lf 1925349) (lf 138550545711216) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 1004413777510744084) (lf 909407) (lf 909407))) (node (node (lf 270363) (lf 100067639058486) (lf 8707809035685718540300) (lf 270363)) (node (lf 127007486189767) (lf 112162266873880) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241481) (lf 13691125824) (lf 15638241481) (lf 15638241481)) (node (lf 3490073) (lf 1044957721042681906) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 882810542673657912) (lf 548869)) (node (lf 221207) (lf 107214867431482) (lf 8707908114877520871436) (lf 221207)) (node (lf 127008023044231) (lf 98966247964696) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255283307) (lf 113257214492736) (lf 8255283307) (lf 8255283307))) (node (node (lf 40133852274697) (lf 3293515) (lf 1044943972181205062) (lf 40133852274697)) (node (lf 32438747488267) (lf 138549404860480) (lf 6936777503711955402790) (lf 32438747488267)) (node (lf 131405532717255) (lf 1008905283047260188) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 981897975981359182) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957193) (lf 3424633) (lf 7231790284410349322248) (lf 1140957193)) (node (lf 31339772796967) (lf 819738698689216528) (lf 9003074055346641010738) (lf 31339772796967)) (node (lf 15101255833) (lf 1135017065582231598) (lf 15101255833) (lf 15101255833)) (node (lf 16712130793) (lf 1062954524547579912) (lf 16712130793) (lf 16712130793))) (node (node (lf 31337759285257) (lf 900827138058944536) (lf 1044909887320719368) (lf 31337759285257)) (node (lf 1423205656265465914) (lf 117653516058640) (lf 8707908145663846449220) (lf 1423205656265465914)) (node (lf 1990887) (lf 9297996782744185028662) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 81370236551188) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3244331) (lf 1098979471933562936) (lf 1335435)) (node (lf 1826967) (lf 138551552802940) (lf 801722103706828820) (lf 1826967)) (node (lf 7047028745) (lf 112160387104792) (lf 7047028745) (lf 7047028745)) (node (lf 9224444023324234301610) (lf 112163608723528) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 3490135) (lf 1044957722653294666) (lf 5033271307)) (node (lf 1941693) (lf 113263389466702) (lf 8707755006783841157158) (lf 1941693)) (node (lf 6510157841) (lf 1008892084880932892) (lf 6510157841) (lf 6510157841)) (node (lf 16712114419) (lf 9298167939321234718810) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013756563) (lf 3441023) (lf 765686709618032648) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 900805692213133328) (lf 891813887463702584) (lf 7010591510958326464662)) (node (lf 67626206978123) (lf 837769598329110582) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 1004403881369075724) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 98966986522652) (lf 6936723446222775697420) (lf 6107144219)) (node (lf 516155) (lf 123158993305616) (lf 9002956974950468698186) (lf 516155)) (node (lf 893029) (lf 112162400763958) (lf 893029) (lf 893029)) (node (lf 8658067521) (lf 846767995786592294) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 1099000917242314812) (lf 9463472261)) (node (lf 15100813465) (lf 1135014320695902262) (lf 7748479269057321205780) (lf 15100813465)) (node (lf 12175328513094792527882) (lf 981896879154085912) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135037413930598604) (lf 9150566955237920948296) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 15944059559947) (lf 3490145) (lf 127556167467100) (lf 15944059559947)) (node (lf 1378164162030886930) (lf 1135020368882270286) (lf 882798991627550762) (lf 1378164162030886930)) (node (lf 16309248211) (lf 1135019266753396764) (lf 16309248211) (lf 16309248211)) (node (lf 8121147507) (lf 630578720997998600) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321931657349) (lf 13087703056) (lf 8560117987306438590472) (lf 86321931657349)) (node (lf 16711622839) (lf 136347495284752) (lf 9003074058645175894072) (lf 16711622839)) (node (lf 1567305453124927516) (lf 12080513088) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558077) (lf 122604942491660) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537051025429) (lf 1008895937198424092) (lf 7231952416195958210572) (lf 33537051025429)) (node (lf 1630403) (lf 119854284357648) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1116994970222854202) (lf 7449927751) (lf 7449927751)) (node (lf 3260675) (lf 1099000915765919782) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 1062957271447273535) (lf 4765048839)) (node (lf 1324114369164140550) (lf 109962102112320) (lf 7748542319452104507412) (lf 1324114369164140550)) (node (lf 130305886871749) (lf 9298140881439586730008) (lf 130305886871749) (lf 130305886871749)) (node (lf 8657969257) (lf 1117010369023246422) (lf 8657969257) (lf 8657969257))) (node (node (lf 1171471) (lf 3195245) (lf 1099008064269221996) (lf 1171471)) (node (lf 103916265447603) (lf 1135026963804553306) (lf 8560136024794692288562) (lf 103916265447603)) (node (lf 65426781003847) (lf 9298275991627431346204) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 882810539452432392) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659591) (lf 123158389325840) (lf 9002893888271801679880) (lf 5838659591)) (node (lf 103916399648923) (lf 112162400288784) (lf 1098981670956793916) (lf 103916399648923)) (node (lf 140752589668512) (lf 1008919578309034062) (lf 140752589668512) (lf 140752589668512)) (node (lf 1153060609606975724) (lf 1004403881905946644) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86322065875085) (lf 113262784528430) (lf 882782498953134092) (lf 86322065875085)) (node (lf 1630279) (lf 8043483061248158040088) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 112163608395840) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293453) (lf 1098983323848310826) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548883) (lf 3522847) (lf 909832140437930040) (lf 548883)) (node (lf 86441664369572614215221262) (lf 109964250480712) (lf 6936723450620822208532) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 918834389742698520) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960491) (lf 1008926169741606976) (lf 7449960491) (lf 7449960491))) (node (node (lf 9740205143287027277830) (lf 3244369) (lf 1062972120894373958) (lf 9740205143287027277830)) (node (lf 1342130966965346314) (lf 927851485340483656) (lf 9002839861568947552294) (lf 1342130966965346314)) (node (lf 1071978770998051014) (lf 819740898383806492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 9298167932724164952142) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 3539321) (lf 666607517815701512) (lf 1543675923)) (node (lf 65424767508519) (lf 112160386777104) (lf 7748479288848530505784) (lf 65424767508519)) (node (lf 1843353) (lf 136353133035566) (lf 1843353) (lf 1843353)) (node (lf 136905641238713) (lf 1098953083654496264) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 84122774184073) (lf 963859940656201752) (lf 9003056017858387312648) (lf 84122774184073)) (node (lf 103916399665309) (lf 138546787123216) (lf 8560199086184591867974) (lf 103916399665309)) (node (lf 1925315) (lf 1008906378532094006) (lf 1925315) (lf 1925315)) (node (lf 2056415) (lf 1044957719029415956) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 1004410481660166204) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 900819991971561526) (lf 6936804515414115024916) (lf 2214830105)) (node (lf 15638012103) (lf 83570400428056) (lf 15638012103) (lf 15638012103)) (node (lf 13429788193594314408036) (lf 8043708267617806041160) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033385995) (lf 3440987) (lf 115461539463250) (lf 5033385995)) (node (lf 25841409253391) (lf 123158993854560) (lf 9003074048749571244070) (lf 25841409253391)) (node (lf 1513262256589701136) (lf 7600959364060951412764) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 16443662517) (lf 1117015860944175200) (lf 16443662517) (lf 16443662517))) (node (node (lf 15944596496389) (lf 10939293712) (lf 6936777487219280986120) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 981870486713761808) (lf 7748542339243313807416) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 1116992775226589238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 1004410478438940684) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 837759151358033948) (lf 6936741460621285212172) (lf 10537361555)) (node (lf 1564855) (lf 963883575726948368) (lf 9003056054142271029322) (lf 1564855)) (node (lf 15906709733) (lf 927841586313281590) (lf 15906709733) (lf 15906709733)) (node (lf 8657969249) (lf 1004411579695415334) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 909834889686761540) (lf 13221601413)) (node (lf 1466531) (lf 900827140340645946) (lf 9002857866071852417044) (lf 1466531)) (node (lf 129206509478091) (lf 1135019266484961304) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960527) (lf 9298167929425630068808) (lf 7449960527) (lf 7449960527))) (node (node (lf 1206973497100812292) (lf 3195235) (lf 129755190755420) (lf 1206973497100812292)) (node (lf 102816485367955) (lf 117658683834454) (lf 945849386410852394) (lf 102816485367955)) (node (lf 1728709) (lf 927827292662120476) (lf 1728709) (lf 1728709)) (node (lf 7986896983) (lf 666607518017028104) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268876933) (lf 107214866432016) (lf 7305757404690416893960) (lf 10268876933)) (node (lf 1116994424628740248) (lf 12080119824) (lf 8560172059089269456956) (lf 1116994424628740248)) (node (lf 794719) (lf 927851486481334344) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 1062954524816015372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537319477269) (lf 1116999920441557020) (lf 8560117989505461846028) (lf 33537319477269)) (node (lf 1459221259681833026) (lf 1135030259721961488) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16577798375) (lf 900822187572265018) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 1004410480452206634) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 1098986074036666436) (lf 11208302727)) (node (lf 1035927981061849222) (lf 13691805760) (lf 945837291782946836) (lf 1035927981061849222)) (node (lf 129756131049668) (lf 1116976278525575192) (lf 129756131049668) (lf 129756131049668)) (node (lf 8255348851) (lf 1135026966556016730) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154239499) (lf 3342701) (lf 6789032397843495747592) (lf 3154239499)) (node (lf 134702859460787) (lf 1117015863829921888) (lf 882803389674061874) (lf 134702859460787)) (node (lf 12618104422856248672278) (lf 12080513070) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393785) (lf 891787499385962504) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282175639) (lf 136352529055760) (lf 8560181037701221892104) (lf 12282175639)) (node (lf 138001260109979) (lf 1116992771199516688) (lf 7453376426261984362564) (lf 138001260109979)) (node (lf 876647) (lf 1008926175378800730) (lf 876647) (lf 876647)) (node (lf 1139548161054703804) (lf 882810540257738772) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103914386137229) (lf 123151745310766) (lf 891789698207891468) (lf 103914386137229)) (node (lf 47834057990151) (lf 9297861658262689251352) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040712) (lf 109958679560256) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195157) (lf 1004410480989077554) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 105015709237304) (lf 1204357)) (node (lf 1564833) (lf 119858848358490) (lf 6936741465019331723284) (lf 1564833)) (node (lf 57729259987013) (lf 819738702581776408) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 1135030259721961536) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 3162451) (lf 945866977925742655) (lf 10268778629)) (node (lf 1053944578863022218) (lf 1008916278633300040) (lf 846767995585265702) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 9150404801462079504412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 981902374027870294) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422740499) (lf 3391869) (lf 6789149491433807593480) (lf 3422740499)) (node (lf 65424633258007) (lf 1008889885857349648) (lf 9002857885863061717048) (lf 65424633258007)) (node (lf 16711950537) (lf 117655261069358) (lf 16711950537) (lf 16711950537)) (node (lf 9445854497302812360888) (lf 1004384090159480844) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805780629) (lf 1008895936929988632) (lf 6936642381429482881036) (lf 10805780629)) (node (lf 139100906021021) (lf 981894675969933328) (lf 1044943972181180486) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 8265042165009354391606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023615) (lf 1098983322371915796) (lf 2023615) (lf 2023615)))) (node (node (node (lf 73733) (lf 3162419) (lf 103360267542588) (lf 73733)) (node (lf 2214797329) (lf 981884785264377910) (lf 7748461254658811691028) (lf 2214797329)) (node (lf 13490495625) (lf 7896107267041817853976) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441600868452) (lf 9298086864632337252424) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624254603) (lf 3244381) (lf 1044950569250971730) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 138552156643452) (lf 6936804527508742930474) (lf 11142328850567594819598)) (node (lf 63228026216531) (lf 9150485866255372320796) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205941) (lf 122606687084582) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1243006692703223812) (lf 123156241842243) (lf 8707664918298619166728) (lf 1243006692703223812)) (node (lf 66524279136281) (lf 1134992876326060048) (lf 8560235107285029503032) (lf 66524279136281)) (node (lf 1126021967331868826) (lf 112162669756474) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250171) (lf 909832137485139980) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 900809546141335580) (lf 8560054939110678544396) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 1117005965339246608) (lf 1098993765584699474) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 1008906379606097974) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 105014501277734) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3277117) (lf 945863680263340100) (lf 1006706695)) (node (lf 19596607492) (lf 963877535123947578) (lf 8707745989688981749780) (lf 19596607492)) (node (lf 129206375243915) (lf 9150512885654113337368) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040911055) (lf 963883583645859918) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 3342691) (lf 134148203995228) (lf 10537246859)) (node (lf 133603213631667) (lf 1135024764781297750) (lf 1062942977796309034) (lf 133603213631667)) (node (lf 14161584277) (lf 9298122869240100470812) (lf 14161584277) (lf 14161584277)) (node (lf 7986667575) (lf 860285394489851912) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925125) (lf 109964249595920) (lf 8560136001704948105224) (lf 12147925125)) (node (lf 33539064422427) (lf 117659824472080) (lf 9002902924058358759484) (lf 33539064422427)) (node (lf 1843423) (lf 109963243290696) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672121417788) (lf 1099000914021089292) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 13087703086) (lf 7453331359479384997900) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 810733705034432536) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 1117004870257147962) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 105014769713194) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 1004413780866187334) (lf 11208417415)) (node (lf 12416508041) (lf 119857706909760) (lf 1044916484390486036) (lf 12416508041)) (node (lf 1062962225558880396) (lf 1008892084880785436) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896947) (lf 136353133035632) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 3539313) (lf 630578720796672008) (lf 5301985295)) (node (lf 134702591025301) (lf 136350381572208) (lf 8707755013380910923826) (lf 134702591025301)) (node (lf 14430036119) (lf 7516717102) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515496) (lf 945830694914506760) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642887) (lf 89620398587928) (lf 909801897694150664) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 112162668757008) (lf 9002902928456405270596) (lf 9224227824150619963546)) (node (lf 942147) (lf 1117015864970772576) (lf 942147) (lf 942147)) (node (lf 1007727) (lf 1004411578487455764) (lf 1007727) (lf 1007727))) (node (node (lf 846764701413228684) (lf 136350381572142) (lf 9002920912068589207564) (lf 846764701413228684)) (node (lf 98531217785703672605851654) (lf 819754098428919832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016103) (lf 117661435084864) (lf 16712016103) (lf 16712016103)) (node (lf 3326229) (lf 1004418177570586674) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1062954527768805432) (lf 1204359)) (node (lf 1564827) (lf 12080930928) (lf 8707628896098669903892) (lf 1564827)) (node (lf 57729259986953) (lf 918836588765986840) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 927853686846767176) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3342675) (lf 111057050501194) (lf 1138699)) (node (lf 12684976269) (lf 109964249923656) (lf 882796792604295206) (lf 12684976269)) (node (lf 7584096335) (lf 837755300114546716) (lf 7584096335) (lf 7584096335)) (node (lf 1675405039932162148) (lf 9150593984532266614870) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10134659219) (lf 3539325) (lf 6789167505832317108232) (lf 10134659219)) (node (lf 101717107957927) (lf 85764994203664) (lf 882806688208945208) (lf 101717107957927)) (node (lf 1794139) (lf 1117015860944044078) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 765688908842614796) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393353) (lf 1116999920173121560) (lf 666609716838957068) (lf 12416393353)) (node (lf 16980091037) (lf 1135017065582231568) (lf 9003056051943247773766) (lf 16980091037)) (node (lf 7047258181) (lf 927853685638807606) (lf 7047258181) (lf 7047258181)) (node (lf 2105473) (lf 860285396503117862) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 1044940129527726140) (lf 4630618117)) (node (lf 6509830161) (lf 100066497790006) (lf 9002839851673342902292) (lf 6509830161)) (node (lf 1663051) (lf 9150485864056349065240) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 9150548940839411433544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624369291) (lf 3318163) (lf 1062972121699680338) (lf 13624369291)) (node (lf 63225878437907) (lf 1008919579315667022) (lf 7231970447087142141994) (lf 63225878437907)) (node (lf 12470512453668770955282) (lf 981896879422521372) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549813) (lf 122608834625599) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 107212852920336) (lf 7305739390291907379208) (lf 99516071190675)) (node (lf 12416639157) (lf 13690585104) (lf 1062950674377703480) (lf 12416639157)) (node (lf 53332555816989) (lf 109963242963008) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 1004418175020449804) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 927848736091652124) (lf 801717705660317708) (lf 14698373275)) (node (lf 581699) (lf 117655261069328) (lf 1062977062656868444) (lf 581699)) (node (lf 7449944167) (lf 900822184887844922) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 1062940778773078054) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 122608700588100) (lf 2617368583)) (node (lf 56628540203047) (lf 102265521045562) (lf 891794096254402580) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 9298122867041077215256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211049) (lf 1117005970976735310) (lf 7584211049) (lf 7584211049))) (node (node (lf 112710479093893) (lf 3260777) (lf 1062977070374420584) (lf 112710479093893)) (node (lf 8929061901273753084066) (lf 119857707090010) (lf 6936804531906789441586) (lf 8929061901273753084066)) (node (lf 2007189) (lf 9150593952646429409308) (lf 2007189) (lf 2007189)) (node (lf 16577880279) (lf 1004403881100640264) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 117660831105040) (lf 7453367386077380771848) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 136351522422800) (lf 8707809062073997606972) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 119860459110490) (lf 1843297) (lf 1843297)) (node (lf 141304224719085) (lf 1004396185324437524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85835946946058649289785356) (lf 13086752814) (lf 9002857861673805905932) (lf 85835946946058649289785356)) (node (lf 15369609413) (lf 7379400274593406222360) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266164902) (lf 8043744288718243676218) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 1044957720505810986) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3162443) (lf 108864469696582) (lf 1122313)) (node (lf 1908873) (lf 10939662400) (lf 9003056024455457079316) (lf 1908873)) (node (lf 7449731147) (lf 900818891990171676) (lf 7449731147) (lf 7449731147)) (node (lf 16577896691) (lf 963883577471844430) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 3309941) (lf 6272559592575707807752) (lf 9346855575561)) (node (lf 1098979476296319124) (lf 1135043458626453624) (lf 1044932977064902706) (lf 1098979476296319124)) (node (lf 1761481) (lf 963880277192015918) (lf 1761481) (lf 1761481)) (node (lf 13872528070710259417144) (lf 122604674056200) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13745439023113) (lf 837759151089598488) (lf 945830694713180168) (lf 13745439023113)) (node (lf 68723839311931) (lf 1135009369000722448) (lf 8707809066472044118084) (lf 68723839311931)) (node (lf 1990885) (lf 837769590544482358) (lf 1990885) (lf 1990885)) (node (lf 115457138689183988937637950) (lf 945860935041040404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 100067638272054) (lf 9002956940865608237068) (lf 270359)) (node (lf 113812943986823) (lf 927840489486008344) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712016073) (lf 136353133035584) (lf 16712016073) (lf 16712016073)) (node (lf 3522841) (lf 1062972119552196658) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p36271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53962d1825886c30e9c1b04363874e0d8a296c5510a5913b62a984ec89df154c27744f18aa613c2222c3c1088911261e0844888870f0422144bf878612fa2b1c54f0ac553462ac94d0a99b0904a6654c7875a531a9f4c55927d152e612694b8a8b71ecca2d54a18c2a5282a39c3c928e551d61e49474a8f71a3ca3d54638792518aa0dc3bd2835538e2d39432a833093ca0c5459874e5162a33c3c928cd51461df9450a8af0f14a2b5409878a5022a30c55928c1125e2ae849687cb0f141f245338ab214ca232c3c908c9117e1e4845e88bb0f2422e53df849e4f7a248c55d0921123e2ae848e892b157424a4329875e0ca2196c3af06590cbe1d7832e86f30eb41bc4373875a0dca1b8c3ad06e109be125826e85bb093c16e42e1849e0b82266c3cb0999103e1e3840e89f7156c27d4327875e0c9a195c3af06550b9612782e485bf093c16f42e3849e0b8a14bc24d052d10361e3840c88130f1c204440b878e102a230c3c908c1118e1e484628a77156429d45378ab214da29ac5590a6914e62ac8538a7af0f249eb45678aae159a208c3c7082107ee12781faa8470ebca1154e18b621b0aa6fc8c50ff724243fd48099012083aa6ec04307a9536ea4b83d4a9b3211c453c8c9114d210e4848842a9af1a7c1ea886f11fd535608994bea9a71fd447f45db8bb6174c38b54d1837a4fa2208c07b0bba1042a67c24f0e5e1ca417243d5877a0f52a66c54f0f66158aa65c23306fa53260d281e2900b219440254bb848252eaa63c72f06e553161d7816f064d241e4848906a987530ca6281db03ba43b2a62d10f03ae43daa61d10521e207648aa54c18f061e2c3b354bf877a010c09b949707a952f60d880d703e152ee2a787b30ac651741dc54b9879218942cb4375875a0dd2a5bc21104360682a5ac60b014a15e414688d71057216441554b38432089c0d054b1a95e090c10d81f48baf176c2eb879ca95f090c0d04dd79bfe33141be8dd68fbb22fc3ee54ad81d60adaa55c5c90cee0c542bc82670fa2235a1bbc3ad06ed52a61d6872f06ed35260d981f69a5f167c2f84c09814a0a3a5fcc4250b3e0f525fbcbf717f234a419c8d2e97f30ccc19b8d4897ef30245fb833517f1529e3d18754a7c70f0430a93e32941529601f83d6a9470eb4340868506e55286058828e87af16941eb486f917e21baa4fc11500825054a4ed40d026d1fd645f87f49137226c4788257902e095aa4dc5b50eca1b0aa4cc3bd03b2506ca2a949790e21fde42c87f6a92b0914a49c78f0f02159aa48c5850b0e1ceaa47c64d075603ac15a548d8f4e0edaa45c107174d52262d19487806e0962a42c0a5287d50ee2d1943aa907169c30580a528660a344128810a9030f1c2ae855b082120de4888836a8ff16ac2d3938aa8fb165c3528646a8f704a4266431b87520c6aa3cc7d910d1516e1d2945a87a700e41e95477805e05b416c832aa8eb02dc22f5473836a06c422f54718956127c5d0546f90b620b6491882ca8db230c400c919100151ae39587290b2d51a630e8658a8cf02dc23054658e5a1db2a31c0b708c5518639884c70a6d517e1cf876ea8bb2184463c8c9118d516e12083baa8b31c9c0d68360a8af01441f241fb8d1e04a417041f983f208440fd54378af250dc31a5455822604e2a29c5a104ad51462e5806707f1513e12a944d8116512e40987d992261f62a24c04701c9511e2b78630a88b0954319944391d22052a20c8a112461fe2a1fc033287b041c06743cf877a0f3aa1dc74d0c6950e62bc943791ca244446654358e961a82a19c03d04b150c63048630a85f0ef41eb542d8c1618c2a15c3d30c6a50a643588e9920623a2a13c74d0d411f3643787cd284b206412a47c98f9223f435054238dce05e4195487f90fe2444433542183b2034aa0fc87f12222042a0ec195031e08aaa0dc5a900860f5aa0cc68d0e720b8aa0bc115027150562d58258a82708d41078563100e248c4605411878619c408a84bea81f04e4a06c8170fe723c43f9540b90fe24443f047038e061c243ce5409809e0f92a03c1d901a950160af86cb28070634a00c6ff27ff1ff4464890ca7fb0ea40ae86cd063a1bfc420892312094fa639685368e0f1c1c389879c8c6f0f249f446338c6e15ac31953fb8c1218d29f4c625018211823e1c59d0fb21f743e187cd11f6238434f85710be11dc62b785ee823f048408f822a8edf1dbc3c08770a7bb093c17893dc800f001c00193e8904705bc1a081a08927157424947d18fa2208a410c82110f722fc43d4873922221fa3dfc7bf10e54fe6439891111b120964888824a7ef1d2c31a53f58ea218d29f9c87511014f9630593e4a7e31f2444d53ef800e00049f6c5c307ed4fae2f888db8f86236a41ec7c9107921d63e18874a7d3182422353e79106240c44c53e591ca18d29f1c447107620a2443c87f1222239240fc913103d20ee3e68886903b244440e48279076240c41353e18b8a17c20b9c17302ee00ba0b6c17502e200ba0b5c16d02d600ba48ac84d124624521dcc3a507714f7e174812305c14f76091868505c14f6e109821b03ed4f660d982d706e14f5e0d881b508c54f562ce86f50d314f4e10a821d03ed4f463c4878103660dd29e7d3130cc64c529e6ce2509562e429e5c07300ee08aa1e8c3bd07a14f2601b8041007a43b29e3c241076d) (ReplayFast.packedGroup 6 0x962a6cd4d909e157ce1d3872111a1563e10a821d2b1d57c669f837f1a6957be420885aabdb218c49055ebabd657b471884a3173157b6255849f172557ae5cd8e330942392aaf4c0452bcf1f341e755e5abca129c24c8baeabcb2ef424e8e7c8d131a3434455e38e421d5aaf0c2d302561a0c17f55df80820942aeec08d2bb7512c12c55d98d96057c3d5823b03161fe43fe88a1121a13c437f83e70bc210f2aebc1bf0e7214daa3ec7a528f957561239564aba706943908360aba31b9419755cf87b2138aae6c15f0d9613baae5c81b1019572615c86930601571e3a59362ab8b05b401782cb0655570e26884faab83129424c8cceab7f127c65a55bd9c921294755546d846a069c29f946d0ac556ee19b815d0d9a0c72adcd3632b6f47740ec924aab6b05e427d55b38a7a2fbaad8c23b031956be36586faab5b0eb40d9822a9d2306cc1bb4bb7976e3a4472884a31c693a4624e84a91d212ede5e88bb709362e72aabc0872aad56ae639853d18c956a6ad48eaf17a2128474855a9ab5212ac2518e8cab532f3424f8bb6a9f303e4a7c40d981b2114423855a789563932ad2c3632aaa0ee2ad1c3632aab213c42e4397872e5552a77c24129dd558eaad95a101c6558aad0d5a31755558eaad95a12ac6568e73984ab1ced56865d59563873e558aacfc23d291e1ec4416959d90b60eeaa8ac3d90e5a11346ac94ed0a6611bc10e84c70c725454248414f82d21b5c1078847063505060a0814f005d566e9f884beab3316d4361559780b6099aacac0870319564e38f8756aaf355e40f15591809202726a4c0e307263522ac7c0e303e1563609182dcab1723f4417547d8ac651f43aa558989861e2c29b558787960f2429a5585836607d2ac1c01f02b15606226957caaff05a436b9434aafb1e043c285392af708742494805900a0792abcc80310a555de427882eaaeb1fec3ea5573874e21343e9836102b60ae41955571843a14e2ab7c0cf2adb1fa4438556b91b621a2ab4c0e31a91549ea9383baaa070124a2a802e9af71fec42f83ba9aef17642074d598e5a540a5afcb5f1af655a46ac8d76aad312ac6bd5567836a07daab2c7b70acd558e32281f90ede138423c556187720794aafc80310c15576a9683d4aab71edca87553b834a54eaaacc1af036200baa9dc3812a75555e0ae818caaab06cca545553835e050c0fa55518f061e2c3b6554f8fd223baaa6c29705591a26344879caa97194c15a55498be2551e46d8812aa8b20ec405554380e20272311c623052d55064088258aa230e0ca88553f8e5e1edc3b6553d834a54ee3908362aa731e9ca9bc3b90eae051e47e885c827b051c09e802eaa6b234c45284f0aa67037c0a981f29ab312a46ac553191b6239aa97c72d2a1554b640d8870aa57088c0d05529876e549ea73818caa4b05b419655239022094aa90c7390a75547e0b7832aaa3b01340724d598a163562a8dc7fb03152016402891eaa330f64239551782de0cb2a8ac3fd0b2d53c6a7883b8aa27057c0c655118f4e0ee2a87c2450acd54362e8848eaa17130c29955098bba103aa83c1a70a82541638f852eaa07113429c55018b4e53fea7194fda88618d2a7dc243029607caa7cc451018553de11994f58f620ee2a79c3d908f153c63f58860a9df1ecc1dc54ed8c7e1aec3b3546da8da0792a75c2a729d30a9423c48f790c623daa73c7fd10c152b627e840ea9334fc4436548d82720034069547d91fa230aa3bc8fd0ead5156035806d045550d610788d4a8571e94a09c5430ac5501e0af93c6a7fb04a434782e2a7db1d542d18756a7c70ebca3b53d98b6a51f29e3c54f28252fe61de942a925b00dca27492b8076501a494c33727f9249e2d19434924b16aca1349238b464fda48cc03917f1245e05893e292270eaca564911874a52321ebc3bd07ad0f4e1de83d29213010ca4c4903877e4fb247ac04128292326021945487770e941dd42b587560ad2225c3c1089522fe1d793d887e70efc1f943f9877e0fe218ec3a906390ade1d582b6888f0f04223435f874e0d7a458c3a5278d0ede1d283b6876b0e941da43b3874a0eca432c04307a112f61e184bc87eb0efc1fa43f7877e0fda25cc3c3097113061e184c089770f0c25d452f8aa214ba403c865100d218e432886290ab219442a483590ca20d23ffc8650ffd083e464820e900723244014859919222c23f5c8c90fd51ff646487fc80232164008481b90b2206a3f4c8590fd11f7e42c87de8f9722fc3e548bb917e22ea449c8bf11251f9e45f87e6913b22fc44e47cf91ea1f3a479c8f511e520c647a8830914b242445248fd9232245a456c9191159213e48c884e91a3248c46847d392461f4a455c9231155228649188a0909b248c426484192462102478c8f111f922e647888b890af23c442b484b91e2212a45bc903116d223e481888e9107240c44147e392061f8a446c913111921264898848901f244440747bd92221ef244bc911112d1dfe494877e924324b43bf48d7924a1dfa46ac92b0efd234e493877e91a324843bf457991a615e2467c8d10af123364678578901f23342bc480d91ae15e2405c8d50af1083e406820e900f203c10747d59016083a3e9c807041d01a63e980688f9f1f5403440118f9e00423e5c7cb00211f1e3e380108f8b1f1400847c18f8200423dec7bd0021)) (q (ReplayFast.packedGroup 6 0x23a422480d30c6a150486356a1ad420f52b58c5a7290d3b5e6ff8f490b4e3c0401b8ed71fb6095405288192d5f1f9ca1f53f38c1618247ed8ed721454fbe1a98826800f11f400393f327dd5ab62e185eeaa63166c2e1841b0cc617bca988630ad5721cc22356a99d8a107c79856a788fa240ab52cec500ba3cc2b51d3f3088d5a866ff8f192cb2109420c9084ad3f512caef569d808200dc766569b8e963d625fcc74b17f15a663a88f58ad2f0d4c7e549299e3209d449456959b120cdc6f856938b1a0a5ab48c70d0c01430608a83ad075e5914172868521815a3e28e86710dd61a7ab46c0a5014e3f2c76b904ead1700e41ea9479011521ee43d880a9feb1f2443c492992523fd4b44c5a10b5a4182b43c8430fa95a162c28646ad0710946975681860659ec17e567f91b617b27facf1912523fd2b3ec47d07ed59ee1d683af2cf3048c1725677a7fe062ab3ac113026d59ce02e808cace31bd45af56698082579ab32c041030e5772b29c6eb17ee0d3c80356238b1a1b0aacec17d2c455366a6c8460aa4701740c3808ca0170eb41d7906f2c5e3fb27fdc417084a402a7facff520c209cc7809659210a10640228ffb04a9536623d83f6a01f02940674ff59fea403c848c2731dcd41fe1398f06a0f3236c2f7500f808a59641398eed082e579a805c2731dd93fd6b2c8ff520921094af44ffb903221bc1e94ff58b86107c02e80371fc30954408881910261efc3ee88db1faf240c04584a30bdd1f3601b87cc9fab00dc40894529daf0eb46cfc62501820a5a494cf192cb2367c2cc85b30b7216dc1d7857b04de01bc1d6857d003a0a5c2bf801f05ca3b5c02a89291faa4244845965d006e41fc231874b1eb241d2494d0e11ff6133c26e90b512523e2a7eac3ad052e3fd47f38fe1006e3f547eb94532c02249a7fac41f0b860efc01b8ff52002439c267860b2182095433e95ca9feb170c1df8fd528a620443df880f12061854305847b08c242a27eac6730ce2133c7fa4ed79e1a3c1c7768f011daa3b5c30583bf0b8619cc40795229e43551c2f74ef58c16203a6ffc2751e31367e78c83af1b3e174c21a826f1b43004c1f24d9f9b4237fc2898da11bfe368478c9659086e3bb4114879b092a5974288850b2ca6367c7794dffa8ae50241f280310096133c7808ecd1d8a3bd477d9453022a0764a074df58c2a111a626cc4d1b4737fc6d44da19e3259643cd8229092a3684b2e96529b433c846d084351e3259641d784cf09ba144cb2e85110a1637d46cf907f20f214846238e6d1b46057cadd86cb29b13dd623e8e589b3f3c64b2c82290f36125423e8d9e9beb3de4851900f2131367e1d78df51cb6367c72f8c4304761eac19a95bb10825672790cda100fe3c64b2c83ad0f3608a41d18217043e0ebca2b940907ca004c00a80170062133cb2e826f03e616142c385d3052e118c1728f21092e3f547ba900b1bce372467d8d951c4632b470f8169035a08cc32980f72cd620cc15b4f75842e087c0f9907f20f23dd480dc521197d402e1f4841f1cb242d429090c69b433c64b2c8217043e3684289945728125974281850f03e639847108e6304ea32f47ba853f2cc937fe19983371bfd368678c9659044a0ebc3cb84cf09ba136c27d8df71b423114199827504e2402a7bacf312cd23dd2805d01b20263d948059025083e170c08a805d0ce20fe425e966fa7e221e2aa4c5a12a92514ab36c03728a559ae2aa80f7041d2c1e5838335161558960899624acd3076483f566783b23beab32c41f218d598e2d590e09fe7227440c4fd59ef241d47ea8ef31fe60efc052805d0226597caef4f219e923c4c7988f211e6e3b1478e83bf022601740589661a8a6597e3e58818acbb1e4410f965b899e14da807c11504e259548075659875e595e2ee807b04dd595602081872c49594e1d7845d08be161400e826eaca3186ca3156078e7a1a827acc5a704b2510c9fd4f199e323d64b0c9606ac9f0274b26c01d01c9592e2d69614ac93204440c881510e61f9c4748447019e128c318555faabe078ab08c0a71f8720647dec7e701a53ede2e183f29f6713cc7d5c071081d3e7e058861508913c667db8fab1f8623d47d58fc31f3e3ecc0208819102e1fd44788f189f57010426d8fab0b5a50942d680412c213c664938fbd1e3204e2b23c8172c7323c434d4fa58fe6205caef4f1983b2076c7d282ab1e313e7e33996391f3d3ece08a81131f6659147cf49298ce6010412c8811106e044c162881711e2527c350869f0f4224a2b22c3ad075e590e094868f05c9590630d8646ac7f012c1f2563d854a0c0ab1dc5b3086a5022b1cc3ad075e19ac33882e502523ecab1bc8e90c5d58d61289629ac52033ab19c46d07c9209e0018005051e209c1634e198e7a191a6c8ce19066e3642b18c13729a61a7ab17c68505bd34f61be8d3cac5b0294069562b8c163022b14c7e3102931ee63e8c7b06fe322ab13c1d90271589609b940d28a5588e375834eac43107c2e1805d07f1587e02095feac3b1e243cb84db0e2d586e20b85c31a5d58662d69617808a585612c961390325846437942eac1f01141e8560d8ba2103ab05cc05180614f460556099a562fec1998d3eac0f13747d5560591e21a7ab01c69f2c0323c440b55ff826e57f63f98256abf719cc34f55f98d3e57de48095f59036) (q (ReplayFast.packedGroup 6 0xf0c44b84bf097a1394207816707d61ef41f891692e0e45b21f5c0a722664544892916906ca0fac6e441678aa221cc1d394590e4e06b4429885902ce1ef4053852f03b2503a0b3c16707e245a4a0796e7039a03d410740698062168ca1386030ce20f0c1308069101d098640888f480d302944128c09051a0f0c44b87bd097e12f40b380f304c20fc4a2c884f00d1046e88082b90062014402586250c36180c33883c30b561f3c12c81150236204440b8ecf1d96444c87f8825101e23c4492948318121a8434f86510e421e8436488d7109e0d82880c04b00a21f3c08e811522011f3e2d580130062012c1ee86710c36189412c881711e21a7c35087a1102a23a430183c31022203c44b8585097e12f42a884e50e3e103c88e8923224e1b4c05294830f7a0eac328816701e609841f887cf0efd44768959171014a0fc43de4f0b809600c40289115022a3c2c8c89717281d3c2e025971522fa014488a81151e163c3c1f083e30062006400a83c50786186c231851f2e32209444b84bf097615cc2b6866b2dfa165c8ad82a1225a0294604828d0f7a03cc88e8167231e514c40c87f5027207340e2820f10a65c3ab8cc04b00a2445408a80310fda04e4b8bc1d923155c560258051222a00c48c59713814e04540ec852102721fb4439889708925c462b984beae1f19e433e8360ae1b169c12a511d8ba6174488e806722e550963f39424ac93029c3049648ae17174420657098fe61f92a07d40f29c55c1e338811503b21484a0b84bf112e1fb2b82c0cd088a12842a35703924623ac4788671124d22762079108907f5b0444e883ea87350e4b76570183ae505ab7fc72d0a655bf60eb96fba81e0962230c61b08c15be63128462adef166c798954704a95bd608380d4ade7029c06756f18786046c05187bcaddf1824b76c6630c615bae3a58544adcf029cb7356e98b86107c02e83f6adcf18242234dff8b86107c6ff5427a84e075c47f87f5282d59be25f966f12055b962e29596adc7170c20f85f0adc3109c33185eeadbf1fdc09b56dda93a538ab6dc0bf01820ddab6cc6e72b695b5e01e803721e55b4614881bb06e15b1e08e82c72d8e0962413c8270ada094c41ec811104a20dcb6848278586209c41e96d5902e0942b69c81f10255b4616182c10ae6003414756cf8b5a5b360228258acfb5864b3e56cb876e5af437d567dace659f41528f2aacfb3dbcaef902b1fda3dbc08980412cf95b262d5867304b20b14b63c83710215b16a8887d310b55b0e218809caac308ccab056c1823a19f425f566bacd62352b5fc00d058d5af6431890ead771eb437d890f10c60eeab5cc7ad07755ade054805f0021361e1d683af1afe361c1c18c8c9b07324c6c5837d1b055ad629084bead67061c21294beace70ae4b3985ad0b56402c83782ef05e240ac7b780412182577cb3ec8190fea59f409c5673ac2e59cab58c81b11e95aa61cc8302ad4b161c2bf8600ac9f011cb2750c1821a4302b50c5af0c0159ceb398f2b2d423dbab51c05b030e0222b50d6a1054a40aab50c0412c8a415412c88190fea505cb3ec1db20b5509e3389426ace70eb41d793dd2cf6563433582ed2c2e3cac129881711e240ac83782a9124a41a2b2cc37f0d35594621283d2aa5b1bd434f544f802e007c04e50a388d65942848c8712117206ca294fd191d23f42842c60b124541fe0538521089141d60ec962c9faf109c2e1805d1fad3f5633185a11e33094c770d4430c613b5e40d82529bff0174b3e4929883e59ca3e6c7cd0b4237fc83a82551026236c7988ed712523b84234846d1e323f5483f50759dae24a4770846908da37fc3e685a11e32596484590751ff7198c3048f378c623bb6afa88ee9dc33b846ff87cd0b42095440988db1dda3cc62e186631e6d3bb66ff87cd0b423c64139825510321f9c3ee96591dda3cc42138fe1a87e041c004808a9fa31124069854127f53b867708dff0f9a168478c96591e9e422c1398fe11e0d3cde20d85ee9dc33b5c4948f1904e60a747e884671bfe1f342d09659054e095440888190f7e1f9c7708f312d525a94b538f369dc3403cb1681071df607747704fd19bfe1f342d08f192cb23c747e88ed51fc3107c02e8107289d3f563e68f192cb2422c7ea90a90b86107c02e847d0f7e0fda76bcdff1e323b5c84887cd1e32596482485c30b42107c02e8fe09daf37fc3e685a104aa1f342d08f192cb220644378ffb07a937fe78c8045007a00dc76b8dff21213b5e78c82731d8937fe4948f1908da09cc01b803d008a1f344948f192cb23b9c7628eed1e0e106c23480071de51f3678c82731bfe24a478080371dae5a8c3e690db08da54b23e6cdff1e023b5cb51908520c21f34b5050859bfe4fcc76b96a31e3259648428f01006e24a423490a308fa5acc7ed80b12d62111ab59c29b1dad5ac6afa8888ad4737fc49496890b4e11b486d4ed79bfe3c047a48ed721b65ac42b596a2ad6337fc76b90db1e0200dc49496b1053a3f6c30a90a308ce54b683082592a5a5a82b51cdff1e325964842805d125215a4b4484672146107423e80a72d460fdab58cdff1dae436c7a48f01006e09546ff8f192cb242144948811103221cc43796a120c2119c851847d014e111ab50c0372d413b5e6ff8f491e0200dc2d393f31dae428c05396b11022206440a88730fce) (ReplayFast.packedGroup 6 0x121485385211326031411094fb20ca00fc05383c117ca156c2ac855d1f1e076408a8513199604cc65887ed07d21ef48448055081544ce038842d08152ec6083847d17611f963f290ca98bf045409b47e5a1ca121485380a70fca317c7c781d901a61f9c40c88f498bf1f9487284dd20ca313e2d496148fcb00ec01f8c5f1f1d121624290b90fca134c7c747e5989e3d3401d86251fbe02942ad85590792121485c947b1ffa044c86581d901a61f943f98132989f156c2ac83c9090a42e4a3d8ffd02261574851947521be11a483285a5226512162ac855d090a3d34851947521be11a483285a5189e3e3c08a9133808650bc88ed6df10e1313e2ae8559090a3d34a3a846920ca264c0cc8f050846155c2ae911c8c4b15642ae854b818218942324485890a3e3c2a590df189e317e26e9064989f0f0ca52887117c7206ca7147f18d0a0b8a2a5c5590aba3b3c30d846708ca4194865809f007e152c1e888710fd2034c0ee82a72085152e767846709d313a48324485822a00ec24290df1d9e119c83290cb03b204cc3f9886d07a213a6209841518564222242c03b022a04b425a8483090a419426d81330fe222dc8728629018a1e3c3c382190442157486581f30ece1d2c2a58cc72b9e14ba242c03b022a0f0c89994a48907076486540f589d2139c2428483286903c607880f50f79264e4c984df29a5264e5f189930aae432c2ac8c4f07d6086411080e303e5264e8658be32a96264ca6982f518bd552e86585570ab22f8c1f582190442410c0fb87512a6f0aa486f54d3a1962f8c62f94d31f1e432c2ab855917c605541f554d3a1ca432c2ab855917c60fac0e189930432088409681f529a60b9c7fe8113008216aca76d5fd0261534e8658be318bf155c2ac960a97c72f8c62f4c598ab6156479a4c2b8ab615642ae84090816161400e84649807169cb0b4be393261e3c3c38be31806304e35f876a98071cf4173876505e63ff48728f8f022619cc2d58041026e534c3504be38f1e1e1c3b682f50ecd264e865878f0f0e1e542ac901d18061c5c62c87670ed6317c1ce95371326319429f8bec9327432c80e87870f2a300c38b8c590f1e1d9c62f876b073a54dc113855917c626544c98c2b066a311ca768c1297c7157429f8be3093e2faaa9bc78f044e1e1c2ab87951332265c6358c2d066a312460a94eda9da18e4636c32b065a0b34633c26b0b2d317e2ab8c050aba2ffc24f8c0698b3432c2ab85592c16432c2ab855907d61e1c3ca8c030e2e4074113855b18be31644cc8c6b1892055428e95cf185a51ec19a832b182931662ae853d18b2128458e4c5fa196155c2ac83eb0f0e1e546018717203a089c2ad899518ca311c0aa851d2b9e30aca3d83350656304a601d0cb0aae15646018c5f0d7e0fae1f58c6d18c2150c6334c6d8a7e15046364c5f9806407486582190442317c895c15503e9317e11387950ab20e74177832b18be304c61583350d72319262fc5570ab2317c6168c15066a1ae46354c5f8a7a30c460c83350d7256aa601d0cb0aae156c10c82210ab23014601853d0a7e302c5eb86b309be136c268851d1f1e07d483290b908261d9408a94bf0b4e437a600c4df1f1d2f962ab855b0ab244ac62d8c5d219614fc29e8be518be54dc35f8c00aa6f1e3c3c3855b0ed60e74600550981ee552a895c5132255509e79a84e2a80b10c45f3517b8ab6156429e854319a144cea4b8132a257155c2ae855b2bca2e5471d84a11c59449606787e30f89447628995eaa203155c2ad85590aba3a5474b849f1cf50ed63d883b4828f051c3aa4f238ab61564086811502263cfc791868f09993b267648f4c9e6b0f2ca3d4ec9808a3b24785c59f2bcd3be679a84111e353b3e2ac855d1d97186c22e4ec98ab615742098425082e3b2479a8be780e2102a48ec6cb02be1eb419c83bb10be1fec4528907031a246e278841f0dfd227639c81bf06ed20361c1838118351f3e3d3871f2a6d1b2633d8721058d194603d95088a5f5704adf8cae87d72f9cad98be887c70d141964167aad617ba08dc2e305ca0cb41a083430a3901a60348f0b0236059c1f185ab0ce20f840258031002a538ca07881103b2225c25f851f08c659248bb43e38062046c78585ab02ce5bf4338804b078623d4a4f88111032205c44b87f511e212fc25e94170d421a7c2a8815f039a07140ec87a10e3e1b2c3ab891b123a229442c84f10a5e029c3e580611df2083a130c06704c9059e00a8051009601a408d8f0b0b5619c41f0803104aa204444b84bf0a3e118c8858521221d046e0348f0b022a012c02886710b5600c412c881711e21a8439e83e107c6046c323911282371d2c88740699e16012c02880310c06046c034811522165054408887320fe443a034cf0b023619c41ee804b00a200c40098069221616ac05395410b0a180c1e18897101e1ef425e84e507e22272034cf0b0b5601a4301867100620f0c47a949f1022206440b8837112e203c3fa88f1058a12f4a0b86a10d3e0cdc0b381cd0f42170ca024069ad6216ac02580690236180c33883dd00620f0c44f8901101a12f434f86eb02ce170c1f888f50b0a20443de80a722f65a848bc416787ba004c2c284e5081e046c025803122d25c4c8b640698b46180c33883c304c2203c03480310b46509c08d85850ce20f841ee804b0026)))) (q (q (ReplayFast.packedGroup 6 0x522a415c01120be1b4c2e3859d0be11b4e2ab855b0826109428e81991dfd19d601f84dd20bd171e2ad855d0b8a170c273cfb90822420a1fcc0c50022086411084df1f123df40f980a707f23e5427384d51ee6167c01f942f10e21fa406981dd0ac30a9c7b544e79f12031410c822103e6139c2ac8f830a420a9c7b581dd190913a640d848289cf029c24288970b4200f424188190fce21bc069942f03ba3dcc7b584d505de3e0c23f8f60890b2044241c5a1286511fe29096c087f3029c008859b0c120fe47c184d51ee600fca17886710e221ac43987e91fa10fe630480110a4241fc444888510e620ac9f888e52d823d841fc8f5f0b364fec3a882991ed50fe6008859b2c564fec1a8873d0ea23dac17783a087e31a1409182f105c504ce0ee80d28023121460083f1208641942d680111e9a00fca17801107f2432c7c7904320ca3d3401f88710fd204cc0698fdf014e3a9a1fcc4df09090fc600884831e9904ce0088f4d2086419401f90748023410c8328485026605f42ab855b09be3e3c00884130a3a1c4480e81871e0a0fc4038841521110fc624284df1f1e04cc2ab855b02fa0044209851d0e2240740c38f0507db011c04e4011a086419424284df1f1e010c86583d110ce225c43984d12172045423f8011214e02a6290847d097e15cc2214011a086419424284df1f1e010c86583d108fe21a44468867112e21c409983f902be134485c8115077a3b0c2a686251fbe171c273857107e20fb425f80110a4a02a4403823b046e12ba273c5c7208641942ac90a321be16943128fdf0c16121426890b907f2137c7c7804321960f4423f84e710da22e4433813302be04541de86931d86155c2a6855d09d2203c33c86750ac2151c742822f039203c440345618a9a15642ae856111a2241437b86d3093e38bc2888e888da73aa42888e448ceb15642ae84810da5171e82190650ab2428c86f85a50c4a3f7c305848509a242e41fc84df1f1e010c86583d108fe139c434888d10da22e44338897022a0ef4761854d0aba171c274880f0cf219d42b08c4f12421b4e32e8e868ceb155c2a685590a8a3a8c3a4865d1241171e27385710b8e0fb425f85231242158433284ac88ff21c4433813307f2057c24290cb09a242e4844847f0a4213a485386d31cf622a4278447fa11221b445c8867112e21cc438813307f2057c8219065090a137c7c780432196134485c8115077a3b0c2a684bf0ae619e433a84f11152229c73d90a708861124078847f015e23544038561045e151a73dc55d0ab610447dd813307f2057c8219065090a137c7c7804309a242e408a83bd1d8615343128c2b1fbe10c4b5b8f050306016c40380ad002113a61fc84852196134485c904320ca0ef42ac8521096e429c31290a31fbe437c30585a5101d0fe68219065090a137c7c780432196134485c8115077a1a4c0998ec30ab615342ac855d1cf6429c31290a3016e3f7c86f846507ae1614880886710e2149429187bf112e12f42b886750cfa3ff427483f921121044a408c2b1f7601c428896b71e0a061c0c1817f203a201c175890f0dfa2d7a1fcc5570ab615341fc83f300ca018424090e50a224fd474f8e9d0cca552e37b953d920e234a9fac23b100e313a872c5570ab638ec24f8e3c89d3410c2744e7ba086419424284df1f1e010c86584d1217204542ab855b0ab2157429084bb1d2a39ec9f8886d09320f42821c4db09093a9e31290a6989f12042b089209327019c2e583f6890b43943c787870aae156424290651326432c26790b9189e11a423683d9214e437c3b385210e96332eade8ea6989f15642ae9475214e14842ac855d1cb2155c734847d093242242148e229327121483290e5132644cc8448f4d0ab6086411085590aba10dc26784dd219642e47c781f303b2313c8538521199633441f48cb0989f10dc26790b9219615642ae8c4f08ba15f4b1f4c4f8c4a119c7ef90df0c165c0a4c9c48520ca3c148658f4d0aae0864110855d09ba3e3c0f981d9020e2cac5988b2909320f6459347c7a7e21f1a242c045090922ce09684e2915f10f428e47e58ce61fdc2d483bd1192044c350869f045e069c36482c7058a1504296838102ba22bc459884310aa201cadd96b72a7905a62ab855b0a9a15642ae8e951d0a05a4ae680f1114a1f52242cc4f21c90a7e375851c8267121485387e50c12264c83290cb2a9642e429090430266439433884bf001a0014224887f07ad04ceaa590b9219612148538521132641943f290432d823ff40998f8f05e20a7a821c60911324fc4441886d0892000c1eb429f82663e3c4c990652196552c85c8485214e14843f285a50c1201141eb886710d621cc44b88e908925b040588ffd1fbe1a1409182e306ca4fd4821413393264194865954b2172121485385210fca1824021811507ae219c43888730fee41fc22481331e9a02c40ed8fdf053e410aaa5c7e5132641942ad8559079651ec7fe84d31f1e010c089911d07ad264e26d90e5099e42e43388485214e13744c990cb1f1e221429081152b35264e26790b909b6439424290a70fca18a44c9878f0f0e155c2ac851321961d9c290874b2a6e392424c8ea6aa6f18242908442a267156c2ae91328fcb1f94a9b8f4ca9a71f244364be59ac2320429f8d5e8fcb1f945f284d121712f9626d84df2196) (ReplayFast.packedGroup 6 0x171c38b86f516be1f0c0ea81511d551f0e2e285c31d52171c37a87870f2a178438b87c71d6a155c2ad812d006a061ca59851d1da6104c00587c301191f1e2e285c31d5215a42b887870aae156c3ca85e11d861f1c0208ef11dea171c38b86f50a3a104c21b94d70da53bd676187c7008215a426d86d32c2601042b482589de33aec62c85c3033641f476187c7008204542e28ea90ad205f409b87f30fea21b447f8ef10b8e136ca1786d29de315a42b8952c9d8706647554ebb9d861f1c0208eba9da7061c2e185c50ad215c4b5981370da61fd426d88ff2a5a171a75dcec30f8e17142e18ea90ad216f42ad855d04b220643ee8ef10822066c76981871d753bc62e285c31d523b0c3e38ff102263bc4b2a8eb49de317142e18ec984e63eba761c2270f2a0cac2e285c30ad216f4755817d03323ad401b825910321f7475d8faf084e023402a826e9d77156c2ae84092902104c02a808c9d6b156c2ae8ef108223b4a755c4df0bc217142e18ea90ad215c43c385570ab61e542e387170dea147426e84130da60114a6b4ea98ab6157480684111f453a9e2ad855d1df1332601b8cc89d130aa40ea811b1d9213747974e578ab615745f34d2f89be0752664c05b2bb90c7e18f82de97f316dc027963283ab046c78b81d505523e520eac0110b42046c78b8e5703aa3e6c6648f7d1c663dcc7c48421008a2fe2664c1d50022168472b87c71f3633241e088cf11d2198c316874b1f11075600881d51a5d39ee2ac855d016e119272bc6090c163df43128f5e83ab075472b4d2f802234bc72bc4db1ee538ce2ac855d08d251d2697c0451e1533262ad85590ce219cc7c18f351ec1313e304880e9857166c77a483ba1d643643a89046905720ac67247ff96622cac24f8b328a57182ca9844ed8ce254b2242c6710d3d046e08d80110b4200f427687ff10763e54615852b090a42fc26b906d18870f5427488708a57156c2ae85c50b8614aa242c5590aba16842428c430c061174615803d0aae095440c886f07aa41b41ec95ea98870f0c412880f181219f433883511ffe0fc48754c2b882630ac847841709ba41b2600c05b125907560ea84171eed2ec6ae59452972f1684241881511d25bb241dc83b0ffd23ee01e85a11dd920ee305803d0022168477696ec90573aac29f8eb08fff046c2768625007a3f940088fd90ffe168433194450aae15642a085431d451ffe01e85a10ab215742418819102a1f9c47480d3013e119430196ec89db00f400885a1105621c427687fe905700f484580108fff156408d855d0c36119404f8ecf08ce00f400885a120be509401e80d303ba0a9c81746ed9e42095233ac12302b1184623e89928c1b171402d82648a57423c2088fc0800f106c00345278ae21a7a276c42107a9110612087b307765174a6643f987b238ca0eac55b0aba104c212840b00e23b4208dc0c50022156c10c82210a9a15741fc811b1f123df475a81f31f360f04053859d0cea3dcc01f942f10ce21c4434881d10e61f7c3f488db0f8e1104224860d0c2213b47bb841103363d6c768805b084a07543de8d2f011a099c0b086ed0dea1bcc295818a89db3e6c7c48f730b3a00fca17886710e6029c0628219044207cc220847d088911063e3859d007e50bc43688f110ce1efc1e08eb50ab615342ac85210a4e3e0c1e5947b1ec219ccafd86ed0de6203c306844111aa229c3ff84ed09de105c03283f68fff155c2ad855d1cfa14fc66447c78ab615742e285c31eb610447bb46758cea00423a0ccc50a7e39ca33ac4cf1f0614842ac87410e8a3ddc8998ed1084e19d23a2c5590aba106c23e8e2e8e8315642ae8429086e3ddc5d88ed08237137408d4675820e2e5a0eac03f03aa0414066452b8ffe24820cdc55b0aba501208dc3f90a56046c01f80110b3e058e848942e8237134c06280110aae156c829907320b21674338852102361bac37a90090336147433a86d302c60f04aa2907e8da7156c2ae85c50b861a667d68411209919d682985590aba10c482684711ee9058e75d80110dda1bcc01e867102c611fe845889e82c718342a6861111aa229c29084b9097e058c27883e70879046e83984d320b219c4008859d1d76153408d847f0ade182430a906d1f9e19d49f588fa8ceb1a643a782a1205d11fe29086710b3a0f0483f8885107623c49f8880b0d3212e425f85bf0b82170c3a0874502c654d208dc4d320b2004405387870f2a104c33a87170236413420f8eeb04ee3eb403386d31fde00f423f46d38092066c06282190442048c174815903ee0e4c1a382dc8237066c2699059014e031411385570ab6086411087950aba1044204840b0b0e004c02a801f00e23bac019847f1fde0ba408d8159072607da23fc3c108fe04743e346758826155c2ad851d02a22d7a294c5290a4e50d22e3c55b0aba3f1c20890948a5714ac26990b28a570fe400890d90cea137482f859d285e21a446d852b0dd6144482f80c508e2171c2ab855d084217ac70f849f1c4914ae1fc90a10022436433a84dd20be1674a17886911b6219c3df85c71d8203142ab855b0a9a15642ae86d310561bd480c819b0a3a30042188471210611f46218e571cb2396c1fb815f0476062c29580612ae930062ab83f90022436433a84dd018a417c2ce942f10d2236c36985c70aba3bfc2f7847128e2)) (q (ReplayFast.packedGroup 6 0xedaa1cc7850f261adc2fd8716a843048c170540f823e0562458c41f084a4dd206ad4cd28ba22c2068c1510605000e06a800301a110ce21980712e155016a9e86fea7eb007404e53eb80e210329f1c67302260b1a8b7c16707a9440634a880ea1d7044c71750e5920a1bea7afc0371ebd3c662d38f18a1bf19f4b6350cb807a503a85fc03d2db9053e2a9814ea173164c9f150a78b3a54b284ac03d2ded423e0528132a113166cb70507f80665bd283ec59b2dd941de0209624a0eb08dcaab4fa18b9a3e827bac4a71ee9264611a89909d6f14fc75b4bb18b3e2ec2832c03b2e01411e01f942e9e63166c79850438b365bba7bec1751ef93c6e3738f1a87c705bc1f1501d808a5b5a80cc3812ba53ffe11995109f770914ab343bd877a5292458c7b3116102a60548fba9ffb167cb284ff7814a3fc6305828c9fcb114407c84909fbf17342e7879c9fa716cca044fd18d9a0c6a7e0c4c31f613ed65da95ea9f6306d429b4faf8b1216043004fa99f52109c20d916a9f534e4c20e91809797086c10981f2976b2ed45e5849d09523a2a5e5cbb51766126c5e54fa38c3a11927d0c6170b5e165a5dac4a7094a12645da4f9d80ea08aa7c7cf8f174e127472d4f8f894e12645d04f839f06129c2528ba89f072e9c2548e709efb09a41964f758956389a7b5cf751efa3dac20d91629efb3df47bac4231ee93df67b5915c9eef17141324f75884e10749b94f6b884210548b74f5fabb602227a6c68905c53c8611c818a9e371344ada49918a7e158a4c7c98f1322165a78bc233047a08e45804f0b916e2262782c37d190d3be632a85969deb1134ac08ecf8ace084410a85390f1a124a764c7850f1a1d9a75bc1a71d553ad611a81e29d5708d40f240f181da03c43f080ce9d530cd41998c6a9d4f1eacad74e7b9196218ca2d4e5988fa3972717c6730589311e2ab85591c8632c42a18e489763105ca6e4919822a5ad23f4c89709791f1e08a81131fed1a662ad85590d0613322e3c1152c3d14be2f08d2f09b614bc2d084d120b2045434c8f2f0b8e1d123e1c6850d851d1602096fa8d3314bc26d869920da02a413b85592146414c3a282731dd51d16268905907ce178403f843d0e8a148482f46998bc234bc2d082771e62238c2f5c81b0bc9171e0ec905e8a5f011413b84171e15117ead7816991422412057c7ab28d902a62f080a903aa046c78d84d31f6a168413b83bf02c602bc7e3867109ba3eb420b804507aa219c40787c31d123f02057c5e11a5e02a67dc82770a5e3eb420b80450b3e0f5443887e910ce225c43981691f6a171c0968eb70ab2157427180a9015e3ec422f9475013e508478d40af8aae15342ac855d0a4212ec73484bf1cb2388c2b986790a2614442248c471cda02bc11d87ab01e902a613b852f1f5a105c022859f07aa219c44b887302d23ed42e385eb01523ec22f5c1691f6a14bc7d6804504ee105c2cf83d510ce21cc44b88710fd21a6443588e910d2236c1df81630c4a11ac73d8f9d1f82180c2be858d1856198c316867d0bd61cf43a88fa10dd63ea417786c28d33171c78d81d90da61a647d846d38a425c4483f46998c4a58b47ce452f82d23ed426d8fc70ce216747dc812d04ee0efc0b18219044215642ae841b0d323ec47198f1b03e60764297845d1d9e180ca1c8fc08a5f155c2ae83d90a5e32ca34cc5590aba11f42908e2f2b9e39620b4c169099e3eb20b4c699082609dc1df859f008a0f5443688f110e21fdc43388370ab615641e5947b1f4212d42e38eb70a9a13447dc8fc70ce605a234cc277099e3eb42cf8045082e133c7d6855b0ab20f2ca3d8fa10b8e155c2688fc70ce652fca6b817d053d171e2ad8559022a044c7da8f351f41074601a95228393041c06641699192535ca5f86a1058a07240e887e50a8605a213bc5e104ee07542e384d31d55171e2f0827702363a9c7648eb5006e16840b183c30d32171c33887c71762180c73d86d320ed1f1e13b85e102363a9c2ad855d08220aa434c85c70ce20f0c2f0827702363a9c7648eb5006e16840b18fc117621f0e30186091cf63ec234cc3c304ee17840ea87c309c21a623e1cec91d6a00dc84889188d33156c2ae869884ef09dc7648eb52caa1f0c1388ea884ef045408987c71d561a3c13b47c39f5e0f1c7648eb5006e168412c881311b6205c478881910de155c2ad96552bfe3aa40be8ef50826147437587110b8e1f0c34f4ef582c6155c2ad83d50be23eb437584290a393bc62d0965500165992764c19b1d913b4e02096fc8f8f156c2ac810d022a133475547c38ab6156433886731d5651ec13b46d38c2a18247e982a3211d1796020825884ef156c2ae87c682c7170c2e285bd0bc21f0c0b186d31da63ebc13b8eb50bca3afe26e81d48bcb170c2e285e50b8e058c3698ebf0b8216fc2b485710a9a00d412c88111032205c44b87f511e23bc42678eaa9de3045425e8137097e1a7c350815f0de61c7ca9a4ed38ab6157421484088bcb058c26d86d282c71794021856902c53afe2ad855d1d7e104475b45e58b8617142b485e103aa137c02285c72bce15a42b885e52bf13b0e3ec87ee9d77010409b47c79fe210447d047c38b8a170c7548ebb18b21f1c75a87c3006a3aac08a8ed29d57156c2ae8fb5082241f23e1c7c30bc234ba3e1c5c50b863aa43c387950bc2) (q (ReplayFast.packedGroup 6 0x155407a40f1814203c2a6ec07129b95e7e35f8302af3b13ec28e579b8baa165a736c7ab0ac51d063a08e6c9bab37f46ea837d19855e6635f8300af2f02f41b5812703815e5620a842126a95e4e12996010d4532ee65d8cacaf2306ecba6578f83b204e400680ccaf135e24bb3578d8d7e5e2e1cd80d0af1323dc3345787884a10649cf491d84722472a68c501081137d60588df488c35344230544ba8960942bc2c5a127895e0e2d085a70b5a4e1abc0c5c52a915dfe33986a0aefb19c4350577b80b63d7abadc37d2eb55de655784a515655d8e92a8423222144a6bb19123084244a2bb1c4272ec55ddebbb915708424532bbbc42708464d3a608c33518215dd602d85a7125951a62439468a8f30f4c01c9478ac6b0294b1a57738082441abb8d37513264a8abb7c0411eb15db62d2947ea12345649b493511d5300e48488ffc97d32fa4754576b8672312265dccc3093632ea6ccce51066a3662badc1a52ac1363619b8d8c87230e441bb4dcb834e06946e54c978842106c98c4bd997b2325ab90c23906725d9a754d72f2e4136e63d6975b07752f6619c8bd8932f090411c8996982b3aa46dc83391829290e11c823317bd25f64be8a42aed3069c29f8eb4aecf1ec41dd56fd8b5a57a2607c3350672303a4bec97d06725bf2bb2cdb7066631a2bb1c42325915d8695f842322415d7e0aa83028cd31ec43344c6d8d6a1c5a633c44d09211dce19f96e118d905e619f96e102f256cc3b98c669bc317a43344be9ae5e08e41198be8993b37841bf8383193937866f0837d19c13796262851c992f325c1998bec9b7b0b941804db99d5236e2521ca43133d32866de837f070632826decce706fa37925b7cb6f060531ce63983331b792e3e2da87c28f332c8c5c7461f8f361e6430f82972e7602e4115575d840e0d82badd6bd0df95d660338266aeaf05540fc54138f42504a5b9c5530d9650d2591cb23164a0e045b94915922a54eabaac6ad06012c8e1bf838316455d4eb5e95aeaea308e41178b24ae9f185c323574d871a0ddaba5c6410b2d313e6278810ae932d7c5a783391609584e7c78b90971b0524a574b6f871a584a5b1c4ab1bf92c1e5b78b0706720cdc5b14b6f971a2c6c1998b6eae8f2d841c18b20ae8b08442b357438f5a1ea45c55741880601f2b8cc3ff00f95936009964cab8312ac5cf4aa795625c645534bd997ba0cd45ec497dadfa0cd44be4a43950a0ccc52143678f361e643c9832f045657041b3573f871a0b24b68573d8d5a0b3417e55c18f361e6409295c0ae7702f4b9357398f5a0edab9bcca71b860e0470b4df98a7e37e2b9ad735198e326e1bf8c9aae6b03541be8dd8ae670dfc64c54a58f561eb470954418f5a529260bcc17066a30ba6c8d4411b2152ce3d694b2a89b00dca268250ae6337bc7288339187936d636586cd1b695cbe120823504762f72b96cf7d2b895cae6ad8d550a7a354ab77c5532ddd5ca66a383831af95c9e30f8296ae4b16ccb6f572380420074009826902da01f26e2ce1b19520e046e250b99efa42e2506ca0d16be0ce44bc5721985a08bc653571f86722fea0acc15909c55c763d687b11ca15c6e6be838319115c6624c8a8cae1f1e6c3c687990f0a5c3ab8bc5e9230e5c569cb841927015c4e05a80b304555c4625a84eeae1f175c137552382d6548c017570b848605241a494b103ea025c04981af036200bc12782faa9af09341278a7729ae2922b83d6e11455244619c8910922b2454af1570382b60cba6afc53d1abd4f1e29f81a7278d5c061e595d715d1229e4538860acef59dc37f56fd930a0cdc51656fb80421032a91c13f03411c061a087009237161c2c686589223057c36582390f5a0e0c488952310be2294483891aaa8b12d445295cc8fab55143ea56f590a60d82b77c6cb2be5131e263844d0a655bb60d9838f05920dd2b70c24b049e0ca2abcd01907020694abc56df8b9a1802b6ec037289a59b277cc6571df15b5e1688374ad8f1a4cad756c18f0a1e4c1a586a90e2d4e3e36486a0a6df015c0454773859a0caa380c2cd2a3d1bf638087730df945a68b4938f084a4dbab5bc0fd04555ad60af952286bf1c841af56b3822a1d12a1cc34b28715956b3b86faaca3009400f80fcac670b24a11562582f20cbab09c2e505fd582e0388490a8830ce41998dba831b51040c640d58a860e0c06a55ff84360cbaafec15d1fa11f063ec87c0abf70fa4af7c6cb09e157ae208843cabcf170caa455e5808a50baaedc6cd066e1bfaabad5750315574e1ef85baab83049c11555bf8ea21d349a055bd89861472adac0372cda107c02e944ca7ff06349ff86faab6705e419655ab96ba566e24e8d68ab2746349c38419273955aeb1b881484c3172c13055678466555e1c18910915b22b442e5425807a50948074003807a50940014805834e2014ac952a7a5461064953541fa83e1122aa2c8431fa154f66b48b5d094235d2a9acc331bce0ce471455318f5a548aa96c0870bdd54a69a19149084a4c8aa91c2392a515446025809ca9bb01b427d54d7837e0de2a3cd47901215006366940120e951163d68239288952fe70384a11c2552ce11c94a5876e522eb5e86fea903057c0ae8db4a8f745cc8c7841722cd51b603c84f7081d0d9e1b382e28faf1f5c045545d8d9a0574a1a53f5802a4fd2a22d5bb2bde) (ReplayFast.packedGroup 6 0x539c1e741218b3215ec2a885530826048423f842308421054781908700e23eac27990b70ce212e49f8886d1e1e154c33885510972227c3fb817d03323e340218c5e9e1f0274018942e88ff0484209857b0aa2154c831841b084e412c77480711f5613cc82b86710a060274018847f09713c2e33885510aa612e2090d6190242412c20e88b584fe3ba225dc5510aa619c41f98f0b09710fce2a8854f2dd50486b0c83f320ae04847b884bb11375ac444f4121ac320fcc82b84130b32048477480370bd75504260c6710aa2154c45a41218ce216bc8358ebd0b0616042a8854d0aa610cc03880491e1e3cb444d802f021a048426088991106110c82884890bd5226e03884331d7a153407c889a9eab02dc0174f0f8ce215442a994e3102222d644b84b887e716bcb0c83f320d5226e05a85eba83a0fb21f9c5990aa2153c2698f710082096482e88190e9622ec2a242ab808e140c04e428183320272047c1072fa1022e045808f21c5022e04597e0811f022c78782ab20e210dc155907101163c3c025889b2fb63e642aa854f116a43a4331859b095a17ac44a408b8116409c44d97db1f32023c871969f030e00d4046805b04ea3f12047c08b204e5f6c7cc8187055641c444d83f3111622543df87df1036023c0838f55212643a42cd85e48117022c14044438aaa15443048442a12758845fc428184fa438c1408f0f07e7226c2aa854f095a12bc33197e48117022c1388fc48117226c13e90e311161efc7db90931126238444a87df2fb63e641408f0f006a0aac838805b0b8a022c844810721d23d542148bf885030a0444d83f311161efc44988e1111a239c155907100965f6c7cc8fb7212610b445a90e90cc6166c2f7804b085a22d4874859b288d3ede2aa85531f6d0fce1f982818502438a1f9c89b0a9e155425682ab20e2012cbed8f990aa6198c87488b5085a424c2e183f310fa430e40d90458b421792155c89b2c1e0aac44d85550aa6219c43887bf10364114871842f08765f72822c5550aa659b478784312fc50aae44d82ab07eb1664af442abafb63e6444d97eb2186010c2aa85510a9e435c1e8886710da21a43df88b9111a151c25681d903b63d5482283f521c6198c15590e887eb154c2a783f52126174427986010a1a38ea1fac5550aa60fd4a28805d1f8a09e478757ed814e1112bf5c04307a2526425d489bafb63e64209889b20e2010c2118421082a3c3c87190930ba23eac27990c309764fc443690ad8b5a50ba44dc4132fb63e6444d8f0f084e107487190930b6617448568013081e16cc9f3c5010c0142b62a8854f215a133cbf58f549137104cbed8f9900965fb47aa90ad0af616642d990e3083601048498fab09e6430c44d84baa15b22d487485550aa20f9423484cf215a430c304844327ce12eabf6d7db1f3215442a784cf2fd7435c86181d909765fa67858546afcf07642a344bb8aa2154c08a84ba916b15542a8854f0b6e2fe41f28f5508ce435c85681d9014e151c222887311695f96874810705523d52bf1cfb7212558862a9843708523c3cb109092afc309fc78757dd9e1e424c02e83f4afb75f74bed57df8aa2153c44c88b71c321512beed7df2fba3c3abefd7df084209fc87157df8092583c43387bf03325f7c2a9809d04e63f14a28843121255f7e2aa855300aa01c41fa9092afbb5bf421197db89ba41c2becc03704aa20643ee805b011a12a47af57d7904a02b414781a90f790226bdd83b904720222beac67d05895f4e3048448afa300cc04557cf8e9a168c317483d860e20f412857cd8956128c6b347d58222043c08987d4ac27584c71284a11c3d5f2e6cf8492af931a943588ef8aed30ebc36e879cadf30304b7c566f80f659baba9c39d0edd4f2e9e5826eacdf177420655f98d120b7a345c5ab2bf11a1e34586870f3912ce25994e7911e21aa33fc6810cfe1e725bdc23d0f5a5d4c1dd44c78e62131a37fcbc306fe2dea33cc3832ed1148e3d982410776217c48386cb0dfe057ca7385e906721b2c3d982410a9e0e9424f865f08820eec42f885b0ff622944688f212bde573433c8523022a0174b3754e78672539a9fcc85f114a57bc25096ad27f2240a36cc6db0db2165aacac7fb2b2941d611e83331af641d2ba5c63b2e955f1e36586fea8175bcca0596e6a9cf56c4a73945aabdf057caf75595846e5652be2d4e72ecd5f0e3da8766aedb0ce4a2d4091aeda18ba047c0910002023abe0c61b08c95efe2ec879c9fbf3f7c30055abab565ef45a8849b16a95ef625484a31a9d56aead58d56af7708f41dc57b9a75e4f0429093baaf6f05bc0d054ed808253b2bdac23d1b715ece13f827d034153c611e94f102155ec62e88600af5f17a437f56fb8b165beabd6c68505c901d620780750925522ea4583baaebb19143b7431b90be216c421884d2eba0c6abd5c6b30e2d5ea635f876eaf4f0e6c3b755a58f621934bd382b504020824ad257a7905e20b4427885b06c607f4a7a452f8a5e004209dc5ad0b8d04d609d800502695e6e02d965facbe0942b9bc3c72f3533961bf8ce4993b3274b9b57a59d463ac42a08cdcaf47393c6f6838319655e8664b9321082a4ca2b51c0352d455e461489790aedb18a4bb643918e5e0e42ba8c2372ea152963d494a4abfb0cdcafe47018dc21c02ad9c6e72b6514a62a8852881eb))))) (q (q (q (ReplayFast.packedGroup 6 0x10a40258071013a133c0cf90148557110c045828107ea198c2ce855320ba12ec3a59057055613cc828847f084e3ba42258e6488ff022ca2382808887022c14083f50cc615542a7847f0886412c7db888f0959110e23f82810cc6022c2aa854f099e110c45a447f81160a041fa841b2096420425d8be287eb1674210847e8503022c1fa82810b3a41ac210909285030aa414083f508e20a04045859d0aa2153c2748421079e219c43687bf11723edc2a290811e66151c0ee90308a8b022c210859d079e219c44b8f0b10d222342a28899089642c22a2c4210a9e022c2ce83cf10da22e42a885450e9e15241538f288a9310842ce83cf10ce225c7858c5f020e1524153844b206515261538ee289d3022c14083f50aa2153c796905d10f2412c2a48ee909d2222c448889711723c2c2a3954120ad21e620d8fb710f222e443f45498896415c785889f10361522225c071086215442a9854f09e6112c5f38587089a3a54266850f002e027243fcf8d03ba40b21fac28110fe11b423383f491333d142748efc87eb0fd404544e98aaa153c27443f58aa2153c26e84cf07ea22647858f3d2162426c7c08fc503b2221445c854687eb15442a78883116e23b47a28f391e2a151c1fa81db1e3e0a8479448ed916e220c2a8854f1f8a427cbf38f7a90ff022c2a8854f10fe3d4486884dd099e3e4c85e81d92fd23c2a274c42709d121fe045887f110a4fc4476487f850211a485583f51f31110e3df88971f6e3c2c83d4281888621fc1404e198c36165a447c88f10ed21fe09085530a9e21fc1f2850b09fe398a43fc54f1fc60f7427e8e2489d3041c257428188860a04274808b0b3a424a274c0450116167443f84e90c36048478783d510ce21c43df881b1f6e191c15482a709063cf479984f30aa2154c2a78e611cc6310e39687b70ed521fe154859d10fe0f3c433887307ea0a7478f487f807e3f1443f83d489d30aa479c859d1885112e2188fb28503110c835828105523cb422584e8917b00f4a0a444b855210c47968ee90066041c14e96351f990fd62aa855101621854225428188860a04774966d0116154c40887bf1f6e412c1fa905709e63882140d06b0886022c140905709a63dc447a88110f7e3edc8258fb3117a4172140c08b1c323dc4140904b1f6e21e49f88f0a9c33167402085ea850301240388280888704842098421084e095c835842108360484209842704ae412c774808b0886415c2698fb320ba3dc445ec1210aa2153c0209453103622f42a285851c31110e2218f0b113e206c0388413208a0a047b845498b3a50ca221cf0b113e206c02490451ee1095e1f294092c7e3b1c0348eee8243022c2bd81210b6616dc2a4841304ae437420d8427211a3c247d990bd09ba3c2c7c990c3113d095e12b85b3099e42dc25d90c88557182422188870c59095e213841b082616642bd82ab112a3bbc12b8be3899e41ea12bcfab099e3cf401e825721c62f8a777c4cf1ded2f8e27990b08557109c20d8413112a133c2bd8ef720f601c41558faa912b3c2c44f881b0976411426e8f868a9304842cc808b0a9222545f18fbf1ddd3f7602780e49f7f198ca23966d102a204c47488db0bde15bc15297cf20753bbe090808b0a922f8c3318eef1f6e1efc46c8f309ddf154c2a78fdd1dde10a47df4fdd8aa6153c21b8fbf9c7a13f47254be38b6e166426e8f9317c617927c6c5510a9e151a5f1c811112e23b678584cf2179225644a85b71ea215442a983db07be23b444b8f0b1e7a38842618e2291db198c2aa854f116b222c25648958b6e166444a85550a9e22d440c88131126236c25781071e1209ec13990211f7e1bd49f048b58b3250ca44ac5550a9e198c2568be31129152609085b70b66022c86e88b51e960f7c2a490c9097642dc26b83db1f1a07646564549a1ba43240e1803d0aa2153c3a58549117a206ca7248b5824216cc2db90dd0b32022c45a8469219242943a5844310e623949fd48b5824216cc2db90dd0b32022c45a81c3219215442a7874b0a9222e4475829b0c6a182c7ee48b58242013c2d985b721ba022c2aa855101ca027c05b90a50c12112c43988e528760a9482044c1886212e6024828087eb1304408412187ea022c82e84b920c623b479685af20d604842aa854f116a43a425748b5820e22d2476c3f50116417425c90630b5e41ac3a5859905363f34305863511da22ec1f950d78c1653f225cc3f50116048482e944720d615442a9854f21ae415c33884b9113222dc2a2874f2059435e090905d288e41aca2894991e5a539c09096211f6e412c27990d720e15886090944720d6526479685510a9e21e445c85472a8307642698f70a9cf3f8c27984e9a0963edc274887ca05b0a9c816549988d6428c2618fe2a8a3048482894511e5a11c47e28fe3110213cc43a8fb720955146090905d288e0aa483554478aaa153c331941d895a43a644890e391720fca1fac3f50115424e1e788670982438a23fc47f2125438e43388690f7e22347db9093217a423427990711fc611bc86bc44d204d424e2aa854f0cc612b21fac12107e941c62a885530a9e41c2818c2a72061310e01f8c42a0e338e42858e94a04f15542a9854f1c5a142c73e4fe38aa6153c710850b1cc53f162aa85512fd93e6614d8fe29e1f0f54a4c8f0a98bf15542a784af08ff) (ReplayFast.packedGroup 6 0x14ee261853b121623cc298877d0aa21dd42a78de11d4514ee04586930ef61dd437d453189861df42a882050aa613f47058e9709d2142c71c85e92f1113a604586930ef608143ba86630a91130e14084c30aa2154c2a78e950f723a62261c4fd0502022c2a8854f0e163a92245c28101161a4c342848b09861ee43db84fd0f061dec2a882050eea154c74d8e0b1d3213a4b6585530aa2382c19888b7066a547c6d944e98aa2154c1bd838306fe33449e88dde8987122c2a8854f0986022a245c08b0d060a043c2878108fe113404586af091613f445a448b81161abc2a78d6088ff123c29d849287e711fc24a4281811617ac245840107e61bfc2a7855105022b6c2618add1cd2113c2cb86c11add122e2a8854f0dfe0a04045848b09871abc6b7448b8dfe17ac14085510a9e122c1f98adb15ba022c77c8495044639a422785970dc6570a245c08b0aa2153c2dc85b110f2112e27f8e4287e71bfc2a7855105022b6c56e85eb0116112c1f984ad091e1a0c77c444b811615442a785b90b6a11bc73443f38a9e0a0437f85510bd60fec27442818bd60fcc261828087e717ac37f844d07e6087424595890a610fce22684590bd61bfc045854f10fe112c3c68681092a0fec1f983c90116153c2cb86c11ac1112e2f5854d098614dc10d821f08961e7427a84948bd71bfc2f548ed8b6a191a2f5c5510a9e154c74a85eb0aa2153c2a98e950116134414048b9873207d2445d5df0082044ca4e46ff89fa159c123808b0d261dec2a88205041a1dd42a986ff1776382c62d90710a1a021c4458e988dff159c123821101161a4c3bd8205041a1dd42a98ef50dfe3f8c6fb8c45010e1434733888b86724ffa37fc08b0d261dec102820d0eea154c5c38b130a1614342688b9517824fa4aeb83390dfe222a45bc5510aa6382c19c8c5a916b154c6ae489f889a11ba448c91f10c60ee237cc423083a412a1fac89107ea418a2a4c3bb2d7a1be2298c229044615343ce853107f61522298c4fb0a62123a44ad7651c25224621084271dd1223619b93fe91174ffc21394b290ff195c200849490f321fc210841b20951cc61e485b51c311a5e0dc802e8bd7113473145498a9e3e0c712453b843a122429d45478f26125225dc337280112b624784910f2611fe11184fa88b7087429d4407891e12443c69570850314cc29a878d2af5095eb2494e2824306fca90408b88b6095c2aa85530a9e022c09082811cfa54bc747428188b60a042a9854f080e222c23f44078a06140412b845b09fe0484ade84070926087429a44078242116cade82570f1a14ca090c45b0a91022e22d85510a9e12ec27f808b1c86153c2a884ac8117048412b845b09760a0404585550a9e151c55e8abf0a02130c74686970a6a14cc10d81bd03721e2c22184fb080e174401790b7006217aa2a3c2570976151c249848f043a13cc29a454784ae12ec3c6950a8977154c2a7845b112a11fe2a9854f08b638ec5de84a91d39116e286850b09fa151c12b845b2afa3b3a22dc4fd050215542a98e2d1d02380c2878c51067211fc0438bae88871cc439a859684af224427e889110f20f2414081210aaa15442a782570976418c5578e691cb6116422d85030a0213fc26184e3189239cc71290b7025a110c446841502e60cdc8438da51ac213d43b944bb8502095c25d84cf216d12ee2aa854f10f20a0412b90c91cb6154473484590242022c25d90dd2fbe3c2a12bc89110f204842a7889f086a095c71285031892021c5d3489f82420f2444888790a9e2abc2aa8e5b0aa239a422c82ab0502227c281850109c63124739812d111a0cdc6d281791ac1227e2a788790aa239a42618890913316ac3a7977c9123153c2a9889110f2398a44ac2811117144c2888c5d1d3e154c2a78e0d0ef608143ba888a91230a0443c888f8ef608143ba85531bee14342878e671116311243cc5550aa6153c447844d112a39f443c850d1d0121e614088912192223c2268553112a15542a78e7d1c0621e4813850f216e3144267833920c6108c23f4891911e11342a988950aaa153c73e850b0aaa154c44a888f089a0a0444c889f1d02153c73e8e030242022c3bd854d040a22447168e830a1e314419c847f2882108c3a6905d08ce434244fc5530a9e155473e85171c5a2ebc2548e7e9133154c2a78555111e113444a8e7d05020484045850d0aa615542a78e7d1c061dec2a682051d02142c287889118a23a0c19c874f2881225627e8895111e11342aa854f0a023a3244ac88f050222548648281098621e485b489589fe048444784fd0502153c22685551c620f242298abd05561dd46b3850318a605e46d6833728022eca448d5650f6e1cb410b8fde911f151c27e8548911b1dec102820d0eea59da445c339291521fe843841520c521e6140808b09763c2c86e93f108ce11ac43690631e9616a482345498aa2153c2a384ff09d112b62568ea28a8f15442a98e970aa6154483884a917751516b6f86010ba21252274cea31c8612b62548bc488ff1dec102820d0eea500a225c793090e13ea221c08b0b520a0401880491e1e0fd62118f0287e75de454b42ab8b9e1b7c2cb428185560a0404583f3099e225485843f38502198c04585550a9e0fcc213941c87e7022c2ce82810cc61d2c25d844307e622e445d88eb11fe18b42b993d51dde)) (q (ReplayFast.packedGroup 6 0x33ac6938d33140a0c1c18a831304ba401c13e827b2d123b9c5a68d3b04a600dc11e80eb2ece1934acf87b11022218442d820f11a2184cbeb4089ac56209440894e2801f1be40448f2b007a003a044c29b054a1892007c6f9075a003c1a98fcb1b3e0a7414d904f20d23cac30485a729c65a34a7f881907023ef2007c00f075e0e8c3e68ebd0df20244803902b05320a941538fcb1e5641a41ad968d29c6520c408881905621f7408b831504ba1ef4505827d04f641847738a210cc257b40444117854a3cacb4687cd075e27fcbcd805f84f63b9a007c3af07461f3475e86f90122401c02f800f05760afc674811720560a6415282a71f963cac83482890b4e538c408880f0b8a09f483041178df2047482a83af057634a43c8878906f60d4c1bf8fcb1a620a7426c876881230c1c1288ce91a52204440e8837169634b411e80eb0c9a1ec404882c5001606a408b8267041e201c2e4886112420d54bdd409181d608f42b887230cee099c3bf88d11242018c1ab405f8df21f3475e83a3075e3dbcb3e81132d1a0244837869b200e0c1caef8ce91a5227fc40887bd106e018c02f8b4b1a5a0b1411e864d0f621c8c33b88d10efe24841abc85b1062201cbdd835705691a6e37c8f6f0dfe1a6c387907720c11a6e37c8f6f0226089410b83af069e5eccb44961e81231be47b781132cfa3af43e683ad07461a4c2d5867311ea204440c8817102a209441b87f511e223a41628307062a0c4c80386ff0262070c0eb81cd038a40ac14c82a707423f2c834873d06b6182c7fb80910d360ac415787a928691bfeb3e968d0df23dbc08987cd075e05f41a7827d04f61bac8308ee70b8a5e6caa4808712891be61d683af1fda402cb2196732b1a0b7c82a803d1ede19aca4f817d2ca61a2a34bd06f0e2e1bd46c24625ad2e40aa2f5c03b03ae034a2a4c5a71dc2538a273c3811b8113562e285ee887319cc8374433860e3fb21fcc239047a2c5a1f7c4a710be241c45287fb067212ac3d595ef02be5f1c75395b10b3a01749fc4365ae961da213bc60b0c69019605287bc80c35c2409b400780ca00441b2905f000e420c8998eff2cda205447482770b42018471990a10aae1574213904307de300486984ab094611b472d400780ca00442d08061000e104c1f786630552434a003c065002201841b2905f1c6642845fc90d3000e5bda032c36520be155c2ae83f92106019477f84391f690fe62ad855d085613a2032c06106ca417c71990a108fa10742ae806507f23962032c06106ca417c71990a108fa10742ab855d086601941ec8e3080cb107403284ab180209d47dc443386ca417c0308e33214211f42ab855d28e2396a032c36500ca417a1f7c06106ca417c71990a102c617bc46c88e30f7e206c12a966d00023bfc89996a721050d9621996fc80c33d1c273905f00c242841b290d329c6205447486251fb2182c2d384d51dfe18c4331827f00210d962ac855d0df10186273905f00c201962d584db21b101867a380a709aa3bfc273905f2266420c01e825500ca1a5c03090d880cb13747c440618bd600f412a881711e220643fa8811112e209405383bf1d82155c2a6855d0a921f2c769961f02721a84345806700ca018481e822f038a1f4c404820f1182213c42394132b765b247fc901918b252848598fd9097a0d941f78dda8d2f20648999083077e1a5c2a487cb00ce1bfc29744e79e8e00f4b2544d59e8e135486c85ab09ce42843128fd90eeb041ca1243d3aade0f4a273c4d521b216ac7a380a7007a095440c87e72879135627384d48df3119c76544e78ab6157402d805d09cd13567a3877b214218947ec80a50df2417c26a90b307861dd23bdcf470782029c37c905f0eeb1dd42a486968eeb00f43e287e328791be62d686f92bd11bfe13c8fb88df3104c2ad855d084a106400884e9210510ce2ae8421082a108c008908308663bfa34bc4e11f111a062d595f72ef9152608a81130a9117ae33986710a933fe462c90b28a7719c425f45318b6e590223fc4691fb90fd62d0966d2a8e5b8a140c543046a51f2106c1b5048a07d2102c4a9199d022e23f828101161a4c3bd8555040a08343ba855309fa142c28784db0a1a38b47408e0318a20ce49ff807f0df20fd4274c5d10811130e0de869688ff154c2a78555050239f427f847e8917011c7aa447f891611fc2a9854f0aaa0a0473e808b0d261dec102820d0eea38c4b3784c30a0614046298e8d2f620fd403f93ff06620cdcad98dac8987136c045448b8a9e0a042aa85531cfa140c2a782810aaa122c71885531cfa022c349877b040a08343ba8c5309863a3426d8f1b0df222346d644c38a9e0a042aa85530a0239f2245c54f050215542a984ff1cf911fe04585990b7216d423f8413091641acb07887110365b34835448b811616e423f84130b62166424586632bd2418a245c2810aaa153c745447f811616c42dc857b050215542a78e3110f24fac1fa444b99ba12a4598428188960a04ac0808b0502130c225848b0f0a1e043c185530a9e398c5578ab109a211fc1f98d6108b2100436085968987112c77a82810f72154c27e888f1fc6399c2f48e648897130c22584e909fa143c45b44e98a9e1544261844b0aa63a542818c610672383a225c5510aa6153c2988e95089614c426185510a9e14ec70784e91d45) (q (ReplayFast.packedGroup 6 0x22ae4a984ab150107fe0ff89b5078a0f2453784eb81c611c20ffc1ff0462254a0ffc9df075613ac5428c450f422f0453788ab19a229f4525892103fe06945164a4b8aa2155453c8ef514e107fe6688a7d19ca08bc4c281ff0a0e29d20ffcce503fe33a42758a850f4222ac4ef83ab178231141e583c91496048453c855111a622946688a7d2bf6142c5354ce597820f2c1e48a4b024229e40d384eb150a1e8462289df075622ac2a8892119a229f4516cce5100e28b453a815f0a1e2612516c3c707965b642838a2d02ba2612674c3cb0792292c0908a790a82069c5e084eb150a1e8462289df075622ac2a888d510b254143bf88311502254c48b948e97830f241e587211781334645584eb150a1e8462289df07560f241e5854f046a150c2b188c1118e2354af98bc0915733a44ef44eb99ca143453e87a50a86334453c871f034e140453a82350a9e277c1d58563278e2304455852d09d62344674c64d150133964ef80eb12a533462808a750a1a29f42a187a513be0eac1e383c90796048452585332b0e06943c6821d092e29c407b8515280e261262dc9c518b6274a64fc3c5079211dc5374981932a04844c04c8d878e0f2c0ae815f147a31beb6c8acc98c324fc5dd896298b7316c57a4c5f8f5256ba55fcc5f15da128c55f4c5f894212ac5614c5d935a5b644e04c5b8a7e2ba2628c3c907965bfa4e2c9c50a82150c56e49c5939214f44e24c45878e0f2c36686cb145a5b6453a4c1b82aa138a604c2c905f92ff61c095e297c714848c04bc194961c7c0908a78977b086c10981f4977706d4ac34bb3883e4dc25cac243029207d25c3d55528b12d3692292490a42491a3f8c7f127fa049c9f44adb870631ea558cd3d18f5288638587ba941717643738faa940b1ed4bd549ff817e119224cc4991ae9185e30b86190f39262eb8996b69313190c31e8596928b0e640fc490b8d6e16ea479cdc511c6327c1c18de291c70df467248b78afa588a358cd2d180e0ccc6a346a58d4a1ac42cb48b58f020dda447c03f07a9223633982c690ff00fc2cf85c522dd071e0e38111027121e61a996bf051d211e2508c54831b057c0c695ee907b536c09a48278dce58922eec5dd04e2508c13748098d965eba402c15d2d0e57f23bdc37d29ed1d1e0d2838103c91c3e2a088048dff1e443c4876a8df33b5c4804133814e04ca34dc5af0c8d1a5e86b82548cef20dc3398113101e1ef41318e2e8c5f0314312c62908e9183e34482e48b2315fc32344c98ce20454b1841b98372132429a456b9b2231ba1bac21b06e913663d381a70a82558221cc37d29ee0694ad144338e665b5a08cc5a702310ec65378a6d005d0e8e4c58989005d0d5e13995b286ab2d7c19c8bfc858b08e46bd42c3823a5f52160c5a104a50afe08e96c8851b186c231428ba69e106c9a442658bee17ec2cb42618f160dd2066c03f07aa55b406641d388e25f0423c41858b5a16849904119807a095a08bc5910b06191a065c57b081d02462c2857d0c01017e1658326801f017c8158299054a0a9c7e58f2b20d2538c40a88e9001e41bc842905a801f017c81582991f960a9c834860b054a3cacb46800f29c62044412828f102a23a440b884b106e1f34a4182af0562169c01e839b1d7a0e8c1d782ef05f20bd47f68f6f200e0d641ad8113060e0b142bb86770f7a018c04881cd030a53b2048c20f10c223540488d9329ea18ba048c7a70f420cea02fc00f0f9a0eb402f8fcb1b3e0a7414d904f20d23cac30485a729c65a3401e94ff10321cf43a687e720de17ac0698f6f03860e0417b82f11b0e10cc803405f8f9a0eb41d7805f06a63fb4b21967320aa5a3401e83c3012241bc1f886851ede0b940eb8115002e007c128979b1022206477387bd0fea019c098904902fa5b0a048c37b050a017c1a98fed2ce60314156803d075e0eb4b219055001e1f342d594150ce2204440c8817103a1fd4478884b20ca3dbc174967b200e161c04880cb0dd61bd483096a1087610bc77390490b96565a065d6590675024602f83531fda59cc1d783ad2c86415401e941510321fd48328f6f0f9a204440e88250ce216ac1e1968d0122203c12f828c81231f342b7828904ca098402a805b20921304773405f801e0eb41d7805f1fda590cb399055007a024417482511ede20643fa906481230ebc1d6805f1fda590c82a83c32ce600f4b4687cd1d7a0e8c80382511022206440b88250fce215c145828f05620abc2b7861301220974187830d0f965bc408682e50d0a41bc06581d3041e23541d88747070d032e1c480cb070a1d1c11e9434812359cc01e800f0f9a401c1288811103a0eb43c483af0f2e565c773827f20c202441788696812303141bd83ad042e087c1d78f6f03e2075c646405f8f9a024402f9007060e094c2b5882680bf0244128803700bd02463e68811106e045c0489006822f0c1c41e80050581024640881170ad6024208bc837104a003c604828f2cfa003417b8439058d02464088837104a003c3e6856f0ae6183c309860b058e0b0c00681610226046418a828b1ede0abc17b906f20d20aa4795881311b6205c42b800f1d7a1f341d683a304fa0d241a5827b20c23b9c08b8091070a0e1c6e38c1b03a61d1ca2e411796fa54b461040918f62235410782392fb1003e3e68ebd075a0e8c1d786f9001e) (ReplayFast.packedGroup 6 0x138c27f8add0d262b344b1871f0d96234c48383b70df50fa65768adb15ea2bc43d08bc1078a0f1c1e58a990bd22eec271851d15ba1a4cb6c85510e3e552c3668a3c8503142c2758023078a006c1e38faf013a0a047b589b88503008c00d809d09fa1c3c7d783e9078a0f2c0aa84e30502192411c81fe8c930f141e38f6b130d0fa63d187a115f10a065dd83e9078e0f2445c821d0502192424b8ac30c9a279a140cbbb050226344b18693115626744a2954b133e25ac2f48956933f03ac4fa85e913c126764b780eb13f122ae5dd8281131a258c4558945154225bc2548af8928b008c00d809d1f5e164c2c0858f0b120f24365898f12be2b445498981128922e612288b8871f0e3cac2498d874a07fa4b1c5530aa22b22140c7190e421c7c52d96ed05022a544b18ae115ca28e425dc5e9097522ae5dd83e9048a0f1c1e488d110b622ac0d1821d286a12444c6815f157522ae0fa81ff06f60ee21f4c023003602747d783e9153e128c4ab43e9878a0f1c1e588ab13020fa44d089a5133a021c4b589ad12dd26761e283c70796267c4ce89ad8bd25c5c2909392934b0f1c1e5916d0a4245aa4d0c96309522b824c0c5930b02163c1e28589078e0f2c4c78ad512be2b4456480870bd22f8cb8b48ab8b2616042c78589079222ac1f4898f15aa257c5688945810e17a48bc48ab878a0f1c1e491688e1f142c5528afd095225ca275c0f509d62bd44d0822f15fe268457e8973115607fc19c97670a16217caca8aa489d703d4275899915e2259c387894515b62bb24bec3392acd25163d0822f191a2f041e383c90796251456e95870a66068c10d878b0e3213ec5b98acc928b1e841178c8d17820f1c1e585510e3e069c107945d11aa28f43658c6e8e1f03ac4f844eb878a0f2428584fd09d611c401680230052006c55a83a3151a2aa448881fe89d7070c014801b01ca03142858faf0046006c04e81c3078a0f1c1e4846f1ed607fc3148a43153e255c3d383830e1e128c54a840715210a061e483cb130103d614084eb01e922861c094c889d7150c3d282350ac6232c4318c4481eb03d41e283cb09d6306c4ba44eb81ea0f141e584eb1836273a275c23b05021e9407a855f0a9e0f141e383c9079613ac3fc87fb114223142b184e302aa295c4e281212b0e14cc20389b104361e2c4df95f309f61204af789c089d703d41e283c7079613acb6c83b7183608ec1e283cb1382057c459818a89d725f411d83c50796138c0968155031605744d6428193422bfc07a83c50796138c096815513a60a04461880109d62512455c3c70796057c0ae88aa928b0f141e48471157113ae4e984eb0476157c1e383c9079603140f08c5b2b0e14cc4b9821d0f1a125c55f44eb8346069cac38ae885031eac1e383c913222ba42038ac7094225ca07ac3c5079203d414084eb15710ede19c81fe850303d457f89a10d26274c0ff87ab04760f1c1e5833905021bec75386cd11550a06486890f118e218c4c883b72e020df453240f581ea1e94349855f07920f2c140853318b607fcb9794cd118a230c465890711fa218c4a289cf15ca0e0c5424945928a25d452b83390df525161c19557150a0ce44ca42818d26157c38c89452b0e316c14089a5145a25d24d2c6930e320a043d2854f0476158c4608a2d0e32273c4d283ab14ae234432689cc94af0f1c1e586cb0d9a31724a2c78d0e321e2c3d2854f078e0f241e581a30436087427d8497128a150c4ba89cf134a27044df823b0756057c36586c8928b0f1c3c583cb043613ec38c8693050207fca668383118a25d44e789c1120e0ce475346c98ca659aa07ac0f50d2604b408e812d005a008c014801b073207e407183a3025a0e640fc80e30f4a157c1e383c90476158c46288cb120e218c364821d036612445538ab509fe07fc19c97392b5e295a364c39903f2038c2af83c7079207d410a81ff09222a9c27f8ab5067256bc63040f581ea0554364811d0732492208ecbbb023a20fe07189448d930dec0fc8bbb01c6334408ec53d155903d6349855f0796137c07a837b05de0bd456c8c5b24de489c08e82810e3e20fc3644281850251f411d897495b31e941e383c90796561c299821b0f161c6427d832b050227044d68975139e057c36583370476595207ac7a50abe0f1c1e483cb15b249149218f69248e49242a189c512ea561c299823b0346086c10e878b0e321e3427d8497138203d44df4ad995b2157c62d8cd1878a58649294ad987920f2c0908ad9145a26c264fd6fd263d13661c184d894af0dfc52b4c6192be128455d4a5b8e421c7c52d4c459ffe07fa5e0c3ab13e12b6e32689f095b30dfc0ff4ab1aabe5eea544c233034e078a542c71f0f4e1d52540c3ab13ad29f6aaa901894f308843ce4a0194025b6450a4a758dba0ca2538c81d130929be0d9837094d7169c30495cb04b1292e56d8ab0948f008c00d809c945b0e0c0ff49df806e26d62d38f3686eb0b2419483270f160dd24c2c5cb2eb1254e3c587689157291cb6c8ad88a53150c29e8c6083ff07fc4558a7d136a2a0401183c5078e143c286850b07da2a147d7971714d507fe0ff8a89115629f46288a79136a277c540864d12a603ac1d5802307921434285850f09fa2a147d78a6b130a0fb453a8c450f5217a4043823702be14a48bc49b5993e07fc544864514dd)))) (q (q (ReplayFast.packedGroup 6 0xd8a4b1c0372f35051e0a3895f0706269a4a7c34905f5252e127824b12c5251e4418df49283133c2994933932e29ec11d89828cfb19f49f790de923f093c125824d06e60dc43c595fe91ef0a24a5548a182b60c9a414c6c52be51d5e35f97528eab0d6c189831528691d4e362832e8aab15544b246798956128c55e4669938e0df452e464b92a225341be893c8aab127c4ad43b58cd223dc1da4263847a5d9a0c4c49d09522b020a3ca09144a0dfc501412f86fe5eea078c0f113aa0e6c07881470ede19144f140f193aa27ec4ee875313460e0c119814713e6093c450955710c2200c078830105fa04b44a389ed025e276c38e89eb0a822a22097c9dd299615042aa40f193f61d4c4d188a1028e27cc1c689db01e204bc1a48976825f04bc19f89d8825f2774119955710b62134a9d90190e42069442e88fd10c2200c42f884307061ec449982bb057a05740c4812f0c9607943ab93ed014a3fdca5a88290daa1f2c131831c8c97150c2a089ed0aab278c4f58ef513ca128c4a0418993ba08ccaab951b10bd03c64ee82332aae216c4269019034a2184401885f0ff6218c1c187b1074a24cc127824b05fe19e409689ed2996077c2a089e313d63bd43aa89e512ee155432595f30d8a0ca44ec82bb02ba0624107803701e122860a389dd049e092c19882ff02a225dc19c833312ce27da3a9c9d5028e093c1cc88a0828f27744a789fb028e0e0c1bf89a312be276a0a3c9f3129e27544fd869313ba1ec40a389a312be0e644ed894b0e421d4c48f8863076a093c198815505f5259e53a89d8828f253c4fd869313ba051c4f5896f12cd051e4ee89f3129e27544fd86930f621c744ed872112d6051a4b7c91f10c63ffa4b5c71d13b61c844ee82330f620e942a189ed13c63bd435c89e513ee1554325896b13b21b3419a88d110b6555a4b5c9dd074a093c125882713d21b2c468885b2ace25f419894c512ed259e2a08a8492c70d1c53a495f849e09341c98a6e92af169c13b494f8d7e27524a5c24d0c520ab407189e2914305541804755849e054417f46798a861e9448f824f07063ffc43088030cf204b417f8693150a1d544f5872113b61c760df871c8cf30e0c2a18235114219e475a89db13d6068c38e49478a8608d4096824d05e62774aab88611006228433c89db113a27aa4a2c24503e524fe11790190a86214c461c8c702b122e6366815d0ff6210c483818b2bfa1bec09695c8916739cc72f849f1ced22ae279865082d35f1c0b495ee9093393c65985411c85200650595168db71b6c2ef437985320de23fec3811a951f0611a823304622e2238ec24f049a1ce41bc470f846608c44a845938a861d5a2c7cf17076516262c4914d083e4d3a2c4c419082e455a140c2392f8a3c82016c5150139006e2c4802d0502006c28684a912cd00b601685898502006c2868511153212ac4ab4581883e4c621d1c27b1ed50a061d1896b0502129c57643a387462a7a294d13f082e451a1e5c419084a4ca21e4c7b518d90f1e4248812878b1e343b543a38a22006a140c50d003507fe1d281a72d89078636e832c82b31e942b141218e3a1c6c466411d8f161daa07ac7c1011902be3d484ba805308e4bb34023a2c245b420b91868037006c4b7802315e2142c57c84a91541008e00d896f09562be200dc3c70796006c01183c9005212b47da402989fe006e00d80f515520f141e4864508dd008e2c785890036143c2c0859309fa263c2858a9315a217a452380f50a1e142c27e8a931f5e31441e4895f1302021c8bc401b81ea006c287802300522872011c023005b129c252896a80530f141e586bf02a2138a011c0f518a20f141e48023152a2a343228477018a038c4dc80af06f61dbc35f8a0e8047144c00dc0f50a5204744bc81ff133231444ca89750242230c40082350a7e069c35f83c50796006c45981e0803700b40118029078a006c1e480c502b20e8a0ffc11d050104863d58990823b14a409087fb10be04740ff87ad06720eea090c0f50242057c0ff86bf078a0f2c19c88b31e411b0ea6f8e6c8c9316747fa89028243057c29486cb135208bc07a8649143a0484285869303fe28344a38a0f0f5a021c9ff452981ea14a4aad8a1d0c93251c2558a228a530f141e586bf183513ae15483b789be07e2140c50b130e008c1e2801b078e02747d78f6a82b3191423b4121805a0f1400d83cb2ab6056208ec22f046e24fa07ac11d01ea289a08ec5930b0203d43618b5f023a275c2818a150aa6143c50e812105021e8454084eb1352150c11a83b70ac513ae1e283cb0296138a1dbc8c111a21934511411d81ea25e408e81fe82430f241e587210e3e281c0908a1885030f1c1e586cb0d9a280208ec0f516be0ce408e8a1d1cf60a0208ec0f516be0ce43d085930b021b0c28584fd141e285408e87fd121a2024511411d878a0f2c27184fd025a047450a4281a99a14f406a8a19177626a208ec15f1e4103d607a850f0239051e0a38ffe823b03d414083b703fe0d24289815109d62a8408e844129760cd41bf8a3107d2293a08ec543023a26e2275c1510692129c294896f088252ec19a837f1296253c1f4c38d05920bea1dbc28101ea144c55284a712e50a0607a85131532259c2548aec81eb03d414084eb139205541f48aed15b62bd457887a1178226641e283cb1776) (q (ReplayFast.packedGroup 6 0xeac12782b1055e097c25d820b0f6653bc42d825d063a06941ae86451262234497486d10b4e50da12ed4ef10c2093c078825d069a153c0a383ab041e05740b0830d25be172432282a9237a09f413d803d25ce44bcb368811126a1ef22e4c24f25d2169c13d912f1ebe12ac4ef44bb81e20abc158854f07560d640b28754869b090411a89b282cb1ecc3d78a7e8217080451d81fd01e2093c1268147298e297414389c7069a069449b80f1075629ec4b287c115d61dec0758861011612a440187eb041e077c085815d02ca058401a80f4869b051c12680c5055a19145574201840229ec4e38aaf049e092c4138acb0aa608cc1268147298e29740d280f10c8a2594075820910c25eec1d987ad066229d45774209828e03c41d5824f0496083c0ad82088403093c1268147298e08040d1831d069a26bc49e81ad0942270c6ac89bc869b068c127824d028e531c0d281a7129a29642508d5914a50c76127824d028e531c52881a513750ad652481a51365080607882b501d6254407882b501d624f407881fd056a53bc4308803055e03bc07980eb04020c3c07880eb12b10c3e125824f250e051c39e824d0c8a0ab494c80c50c16169c0ef892f0c6a044c02088e90f890ad60a382b50c8a2acc2558958856b252c2a7824f0496209c0a380f1075655443b7832f06520f8c349815b066224cc3e9885b120a53bc5398ea715050826aa8832e83fb08240fe8a7b138e03c44b28aeb291e51bc3bd41fd841207f4105c951095629fa0fec1fd127a12ac4e541fd828e03c4127824b049a0df40d29283256253bc42d882d109a0d8c3bb87250e460ad407580f301de24bc0fe92b712b20c1c32289492aa20ca2104c24f049a051ca638a5d129a12ac52f42078d7e0bf20fec24d049e4ac4125928304fa09ec96291210b8a168401b880b119a1f2c40f82bb2b2d06a61ec889e828f093c12681fd0662051c5438afb12e21ec411e83bb011612a42558aa315e614140d48a6306e60dc448f8719034625dc52241a9828e07f457d8971150e03c432687b1047a128c56284ab15e612a4551850515ae2adc77a8ae7011603ac1d581ad0e4e55fc10583451489051e0fe830f028e08f411c893b0692250a0a3c24f049a051c38c871f0e420dcc52c8a5f129a128c2558a5114a63bd452e4147861e1e9c0fe8331077609f413d8147068a0d241a689fd040e06a44a1420781e2193450f41a9943e216c3d380f10756022c46889750d9a1b5c25d8ad2828f0c3c3d381fd06620eec42d80f1028e06a410382090c9a082e07880eb06620eec43083ab0416022c2548347041e25ec517815f0a1228d2104c209147d082e07880eb10b621841d5824f0496022c25484ab11a2083c362815b065e29045178a3b0d96141451a420781e2093c125896912921934413891f129625744a696ef12d906a618787a703fa0cc41dd814710be21840d482071276250c1a588b912d9081e1dd885b01e20eac045897511a106ae045820e835303c41d5877d0c9a25a44cd80eb02ba083a0a3c85f10860c3c0fe827b066203c4127824d040e068c1b881470ef2193452f893906fe06a40d58209147e0c7415889632241082619f8a1e828f093c12681a306e2082c104885b105a0c3c3d381fd04fa09ec07883ab056e0ad446885c9114220a436b86cb028e259c1ac912f2b2e5b4c4af49679452252c530414786fe051c19f8a2892bf00dc128482990b620b410480f1056a093c12681a306e2257452a8829159d228642d882d041203c415a80ad056e093c12681a306e22284497894d06fe06a41ac8963225d2286127824b104e216c416820901e20adc1d587a7041623442e4824d03460dc425d8a3f14be266c366831506fe44bc9738037010e552225dc85b105a082407882b5049e09340d183710952128c25584bb10521414526482986fe0d6489792e7020e198c8de82a925d112ee127824b104e09340d18371152e2af452e8a3b07f60dfc1ac86cd25ca44bc1fa92e6861f093c126895114fe0c3c0d18371149206940d689b314ee259c7dd84ab14f50c3e0fe882914fe1e8c078864d12a203ac18783ab049e092c25d8a2b104e252c1a28a731506260c2a986cb02be50d225dc1fd105229fc3d180f10c9a2544075830f075628241a4834b13062a0ca2e854f0aa629ec53985050976299a414c951046e260c1a48a0883fb25e40fe8a08861f1c6438f872129ad07f64af81fd12f203c4127824b049a1e9c0a389431426287c11e97bb0aa61934430885b105a22840d1830f06e20ca44148a02914303c44a180eb0756093c12589811142083a4afc979144907f64bc8a25049e25e4125882712fa261c4af81fd0f4e051c1dc885b061f20b4127824d03460dc407883ab128627f450f8a03291e1934390835911a2244c18792de930f093c1258a25028e3fac7d39005060e27f24afc979144a25f4127824b104e25e40a3895f04663ffc430885b105a260607883ab049e250c4fe8a1f01d6193410782b706260c3496f495f92f225f40a387a7049e092c41380f1128627f450f89a72f7619344af885b12ea57cc501497d941225e612782fd09be0bea4bbc85b01e20eac32687b111a225d436b895c92eb216c4168861075603ac11e891312e70c64107496f8f4e5eec7ff893c92d75864984496781c629b247bc36111ee) (ReplayFast.packedGroup 6 0x250a33cc5f12b3a02322aac6790aa91f9603c8f9c8f97428c23186210ed91f1612194b703e11f0607d802e8b2f56042cb47af87365ea2155c4670c3616dc2e8842b07ca004c00a840d081e118c24382ab08861e7430087b504bd1be62d586f9214d1dfe000800b026d1df643d83f68ef3045425f47778b16174c2e8807d005d056638f853d11a223040ac45f58f261e1438b45f3873e07e22b4c5f50ad217ca352c5d52f7d006e00d86a48ee7006c4c4472d80365d2a132c01b04c9122e00d848a86cb006c1b244438036110a155c01b0555130e00d84c28e4b006caac46d980361b62391c01b2a491c3e00d97c88df7006c3b94179803605e236ac01b2e451b4600d972c8cd3006ca91464b80365c2a31ac01b1df1177600d8fa08b93006cae2413d803604f20a0c01b0281165e00d95148b2b006ca81454f80364f62298c01b28d505b600d816c82d7006c0b54173803605ca017c01b005d12ee00d859688ff1d2c31943f98d4215cc49142bb85761ef21d9c2a701e50d0e127824b068629d21aec421111d0d364a08470863b087c53c412f8f4e04ba18bc07b0bb90c3e3d48808857b1cb43b342b59f1e584a0d1c59503450ace12083f882e302dc23f405f82e2017a12fc4670a6109762a887e484170ea4a2e420980765e3a103c03d2c69080619c94b283471b8485c4165867254c20a7c3a9029d051e07d971881ef0ccca2240f381e6051caad80f71436250c2558a1e81ef03cc0a380f714fe556c10040f781e6051c07b81a32ac503de3d6824f049603dc0b28207127608e419c976710be241c45c8949104e0cfc4ae96c705f9081e0b280f3049a051c10384ab155e038c32282ac840f03ccaad814682cb03cc0a3955b02c9080653d84ab12a1068e0a3824f0d6a0d2c17e416595d6051c127820701ee266c12087b30662516c42f834b067e2bdc45c8a3e81ef03cc1278149129d03ce07b893d01e6272c254850b136d03de07b8969049e09340a394c7129a069432589510e1e1dec430880302ca068c09681df018a0ab432289588347093cbcc814682cb03dc4a1410b848e159a07bc0f102ca042c11880eb028e03cc127824d298e0eac12580f7104e08040d18a5f159e06942a9820b0fa6216c104420b849e092c4138acf02be143c4cd41a3849e03c411880eb028e1edc12694c7075619343d894f510be216c0458907105a523c489820b0fa6068c0d28a590e5a4fa4268876a841703c4326824f0496209c182824d028e531c1d5815b064e0cbc19886c50dba234412e820b14c10976127835b04fa09ec973912f2dca5b4cb36420b849e09340a394c704150806127824b01ee209c0788165021608c4075814701e60934a6383ab0aa2069c100864d0f6253d442f886110b6241c107815b064e0cbc19886c50dba23443938a61041729540af880912fe1464526420181e203ac127824b04020826bdd83b30f5a0cc453a8af68403093c1258827159e154407883ab10c2083c0ad815f064e0d144cd40f781e20594085823101d603cc127824d028e531c1d5824b040208242a881a70416297c51f8af70e4e1eb419a86cd2f76218418d820f02ba0c4c07b420b834e1544078823101d6093c1268147298e0eaca7a8861041e082c514815d0a1e25fa105c0f10c9a53d442d882d1226523c42687b10aa203ac1d5872728b223443aa8a410d9612a451a8505145d08261008165021603cc104808b01e208c408594f510b61ec4326814701e61edc1d5820b15c628dc36688d10e321db43228aaa8417051c07987b70e5a1dac2b3821109a24fa2104c1470f6e28fc57b8adf0f5a0cd4366872d2f761dac42f8693120e1bea100c50d01e507f63db946482cb08c407880eb028e03cc3db824f049a531c15a8a7f02ca0aa43b7876d2aa21a4c38c872d14ee15440fe8a2b04021acc541420194ee1544078864d07561ea4a2e850f130507f6127824b104e08244a5832914e62434541833118bd05960a3824d04ba0ab2085c16506fa042a0b2c24f049a051ca63816503fa28a419f820683fb093c1268147298e292407981fd12fe05741998a5f01e208c4075824f049a051ca6383ab2ece216c04584a30fa6294452981a71dea29620fec50f01e50596501837d1411042e0a38a0904ba5ea2079c0f3021629ea079c10b14fe03cc127824d028e531c0b2410b81e6093c1268147298e19a408589cb02cb12ac325410b849e09340a394c701e60df4085864514a1042e127824d028e531c079837d2f52280a079c201021603cc51f84ab129103ce08580f3049e09340a394c714be093c1268147298e12ac4a640f382160d342a781fd01e20eac127824b04164a1c1ac80f30c9a0acc53f94ef10c2083c0ae830901ef4a2c50f8349133503ce127824b04164a1c0fe835b06b203c4144810b069a153c1d580f301ee0adc0b288331062083c18b877e81ef051c07b825d8c8a29b207bc24b01e207f407b81470e7a009c12682ad2532169c31a88e511de21cc40d8df52d9e4a5423f929081e7093c125820b250e0aec15e81fd06b60d6407882870512042c2a783ab0f6653bc12e886110b603ac079880311a21b5412f92990b4e042c1a681fd028e1cf4a1b8931061e24d212fc24b028e191415491a7007a24d4892425da9de51bc15b420b83fa03c4143828902160d342a781470e7a))) (q (ReplayFast.packedGroup 6 0x155c2ad88650a3a05f4450cfa51d752196209843b1dd6061c432489f9d7604343e382ef05c1221ebd9851c8cef3aec09a81150ced20a64149619209921e618382c290cb3aec76181d09087447443247f794e2219a33ec30713090de61bc83a08aab0d4c33e40a984e202a208dc3cf10da23c443887f70ce6232435081c30e7a210a054c0a904fa0042054c11b09b621e4b7e85570152156c08d87110a3a05f426885550b42171c82c48798aaa046c05485570ab61e542ae87110a3a05f40cf87e110f23bac1758685083e4134205801f07c60b822aac5e11a5e046a054c11b0e2202a4443811b05d609f417b81d50022134407883d90f8e1684b0b874503b640ba054c27d0152004407883d9082609ecb7e81631dd616842aa488784fa00440b180a901e20f64209811b044e1e5417a851304f60d3c197868529365e0cb7e8eeb0aab016c2aa4879a0ee3fba42ec0430272525c1e848438aae15644248c470a7e14f465c483b820e0f4a419c2a908e114eebe9800d0a7520a62ad855d085e13a2406c5ab2efd1d4e01b86808a9b104cb7e411b84fa00442d0854d025a010408d8753101703c41ec85570aba3ed23a9c4e318b2585c12c907320da3fbc40b874b0ce61f2208dc0a90552046a2a6c0110b4202a408d854d03aa0a94b0b84dd205d15360ea8e8906f61d4c26e854d0c5f585c839454dac2e41b4110c253102e205447888e904131a842b9943a823700442d0862f04123d5c08d81d9099e5acc86242098662082475f80f107b2010479182592c3e205c0be88f1099e155c2ad968f1e7d082600881630aae156c10c82210a9a046c0ec803d025a07cc3a282590016044c08888111032205c40e87f50fce23c47bb8267026a08241d580eb046e053c3ea8cd322f61a8a317c0110b421fac797811b03b204b4271874518b218ba3f5c0110fc31684b0b478f966e2cbc29e8b308993132465c47538e9e20ea3a3c59f008650ba38ed41b0086447207ac05901e919e6020954881e31d1c078878f0f0e1dac38e82190442137c0fa867881e31c7407847478e8e1c7433c47478e3a0e7c078471d8e8e0e6c1cc871c8e8f0864110874722561c723a3c78f0f0e304a393cdf919490d561aa8d408e3b155c2ac86b78d6e39d4734854119811ade35b8cc70a7a32fa35bc53f0a8639ba078c5570ab203c46b246798aae15645f2467783b640d2317c1131fdd18ae62c8fee8b27038c0fc44c9ae66328a21cc80d17b60dfc5ee43d78d6e1aa425d43b18ce6168c3a6860b0d4223e4412883710f10e4e0c384c883c716a43a594d307ad062617282e105de2272078cd5f1ac100ae64385411add009e079802700561fac4b8402b804e062407981e307320e341cd802b14c6274457d81a5047a03c407580f306f60eac127824b0c9a1ec4a7b886110b62adc416884d1226523c1c98ae70aa25164393820f0eaa23440ad875314890e4e77a84ab15e5078e01380f101d60624079837b144a0e7c1ca8a09134e280c11e8a1f0c9a1ec4a7b886110b6218c508882d0c8a244c15281e3142e113423a41e38e4e0ec2015c0f307362a1a013c0f306f603c41278027125e250c4b487a312a20e641c6893d12de2534119885f10c2216c42e8721034a210c401884d11fa10e41b0828705120e4c31589590056529cbad81e30d2604b401d82ff201e0d2c1a4833f0fc225b449d89490cee56ea015c1890a861504015896487271c840c480f306f6164c5fe89650a822564015cef512c1009e013818908f603cc1bd802b07320e341c98a7f1396297c11e87a707720694390886110ba200c47e867915be113477a8aeb0a863aac31785928cf31e9c1dc885d11fa218442c87210a821364a83953927da50c44438828872703cc0c4802700560e341cc847b06f603c41c989af149253dc255886110b6297442c882d1dea523c4058a5887271e8c078864d01e60624013802b073203ac23d837b0756093c125872107261c7411e94f510c2216c431882d12261d1c4e18551035a083c468867902b61b1419789aa8e8f03c432680f306f608f4a7a885b105a244c43188610e421e8c07581a50e8e022c07883ab049e092c10788d10cf2056c362832f146d1d1e0d280f306f653d442e88fd10b6213443088590e421e8c078864d075615442a081ff2a0e23449f68063078223da38ec7a301e60dec4d98a77046215442a0871d100621643a39507019220a4444881b04a120a66fa96e712291c7639087a301e219341d5883310a6235448990190d8a0c54515833f2e0d0e4e01380f30312113415382a508e900ae07880eb08f603cc1bd8a1f141219343d1823d29ea218442d886310b220b4a47891300560e4c50187210762285c77a84ab14350ec607883ab049e092c2a881ad11a2083c33c86c502b60cbc4fe402b8e7a03cc1d089a706a21c7448b9507142d009e07880eb01e60dec0158021004e00645088ab307320e3432687a313760ec4528823129ee0694430885b10c620b4489808b0e4203c41d5824f049657cc1078679105121ee127824b068a5312405c9172a0d19e64b989208aab59b401b88111032204c40e87dd11b65b9418286788313202c2aa8ac103122a6c250850b15d520a636297031465202e4b485558aaa202c4ad849b0a162552405c4a90946142c54748099f3e21cc9f247eb8736) (q (ReplayFast.packedGroup 6 0x1ba430b49518dba1c5a4a7cd93066e30c24a6c25b0f9a155c19286170975252e35a87b50ed125262808650928708744a0c21503e924f63c587810e2d24ee167802e927305ec1154937a6aa10948a741678b3e059c4474935894e3512499c193033a08aa498ccf317e20ce4682492f8e4a08aa48fc123005d245e035960a90530f6441449158b42169c90349098a621d9a482c3ad059e165401748ff96ca2e7419a8b8091fb076447bc8cf1031238605f822a91bf110c29948d583b61d4464548cf80761fd43f3948c8fdb0c144c247e98fd21fb2466c12502f523267e182508ad7364460b856a918338241998db083c3078419685cf0c01227e99a81d92395220e0ec85a700051f4626e84cf246d08663e8821918692196a71885da88611fa421c5a70b564a0241ec74b0d01180e2b98603097e147c232483babae367a41ccded066a365a414c50d1f69207e01e96f2901719c4b0147f78c12507a3e3cde9094637ba24cc7c70fee126c24c47f78f8e35a42528d668fd7188423245798ea218ca021c11503b200ec02187ed027114ee2d186090782148433888cf0af2220c9f8853a80c300ec03096f28fcb0f3c3b383ad07411f8622a85348f8f355c6a7849f1aa91e762a1853d19611c760dd81b7005d13e62b886950bd9079e27c8d76832b01340c781950b2a1c7407281e709dd1e5605f84628f0f0ccc19c8da88e6b0854a95445b820e456a22cc4590e6a116c24b434186822e3238ec0270b2a013409e80e48e0f16b4af2470380ee01cc11546d3843a51cc9eb865509291b4624f8b168d9f00e441d469f80ba107c34f46a580760764a0b469f830e00d40464699817a08aa344c33f0da1001e00387e48d0f001c35242ab800e0aaa33fc0072bf119de003898a8c2f001c30b462f800e1c1a307c0070c1d18ae0038f4c8baf001c7ef4595800e5c4a2b0c0070d0d1576003867e8ab7001c9e54559800e5da22abc0070d1114be00395ac8a47001c2ca44ef800e515225bc0070bad10360038702823f001c08f43cf800e1e72115c00704550afe00381e7281d0a8e00387e5081904460068005019d004608881c50271001e008800684f315bc223425d8cc650b2113c3390a45086619b898483df12dc36784ee83c758a424141d58b96203a0cdc81311b65ab20b1c0372a91046e3388c2a81e3198c37640a9806e016c046402b8026560a008c0f109be02a40f7817d0aae03c408d855b0a3a104c26984dd005600442d081632c2e41cc82c86f50ce2066a054c0f109ba00ac00885a10152585c804419b8be200ac00885a111c2237c43788f1079e429c83940f183de05f40cd80f118b200ac3ca80a90f0e1c5c0f1801105fe16845af86f5099e18ba0cdc1ef005607540f181870022058c26d8219066e089c0cd825d209a010420d954884bb00ac3f54227805600443f08eea8433136c0f1802b002214bc0f781d5030e08643a390c310e1086677585a10bca066c4088a712099078e0f7817d0aae156c01581d5002202a440590090e8e21a446d81e30a9a14720f1c6eb0a2202a44059009005600440b196831dbe586c0f141ef805607bc69780a90f2a089c01581ef0a5e096c19680110b421794b0f8819021a1fd434c87c70cee1a1444f41ef805600442d0880b03de04b483b84e32c2e18aa0f7c02b03aa00ac00881ef10161e5405487870e2e16842ab85592c2e41cc37a8b5f02a205545f68c650a7e31aa0f7c80b005600442d080a9201240a402295e510e2206ca0a41e39cae403208dc02b01521e1c3ca84df0e2d03c601580a901e21e1c2ab855b0f2a1c5cae7851c805703c42ab855d00560f647da404390e6225c369402b84fe010c26f961920e6134c82c8671015240242ab85591dd6046c0158155006e16ac3a982590e7a1d3c40b83eb205e23c4176869f1fde0cdc15f402bac323bac02184df20e6134c82c8753023620a4b0c8eeb00ba010c26f907309a6416433885570ab615643a7802b205e07bc79780370b56096440b88f10d3e1bac28e84130343041c496411bac323bac02184df20e6134c82c85570ab2052c0a880370d0200ae01585430a7a3212021c829015221942718c590546068421d81e3008640a47f485a9082a046a021c1e30086316413c821920063f1c18387f7215908662d4961683c702a462c82791ece3e6c7b08f5b0b520c1c3fb95e483430a8c11380a910ca138c62c882904320684460825d1f363d842d48673285e078c4368f9511e21a843a7856084bb316425a80a901e2155c2ac855d0e3a3ae476f90291fd210642d4941b0ce62424089885d29aa219c438886d03c63c9c41b88f1204611ac350825d202211f42a18e848e3b31642ab855b0ab21c740868113099a3b64801866b0832061c2d4941b107a21b40e188f12c0e0faa38ec71d103e1fb443381372836061c788471d9db2400c0c3871c903f20dc41c8673103e43aa41ccf110832061c421481f8b52506c38e886d066e5812151c0a910ca138c62c8829077e15642ae90091ee641cc7f781130ce6232440f8eeb00ba061c09b87ed0fea1ef447f809f124e41b4be09053014e02c479782a31f9d207e08980a9201220a413c8fad0b96019c1838e2f1072207c13348c980823dca460c8c1008600e476848c19ee600d47754865ac323dcc2689059022a02a4804870d1052) (ReplayFast.packedGroup 6 0x2a1e69f971f16bd2a0e07d974095035d1c5a74a7f973a0ce45864a7b97b2323c5ee833719551606990858122790f56a1483d49377088c4dd4a79817608aa53bcdfb2ed639ca53acb5f1a8a0ce460241fb89a6134418181fa94e7038ca794a718a823a92161d0eb058648da49dd79112760dca536d79106e60b3c1bb802f0436087403e4a6b8d561aec25d4a6781ba035c3914a338b2a03924e8c2932e99217617e9679060513a62d3885d04a901d603a84e889e70a644e84439887213cc618837d18450f1e6508a32867b0cf41e3825894cb5bf49844a63adfa4c82530c6e10659079e19481e7064d297e1e786870dd129762cf85a526851a8e4ed82e48d3b0704003456d8d4615b434e498382ae260a52dc541178929668a2874b2291295e4ed82e294ab18d4247495591da283c27f86af12a9294e66f8b350956338a519ca331b8e0e0470e4a519c56379c1c18cac949f58649c04a4d9bb238041be8cc6945b28b42074a499c3614f47084a47abe2356a522c1d9119d290e2d085c50dd9211e1cd88469483185c34d4a3f993a23cc2558b229447288c51f8bcf09463a3a51fc49f09562ee251ec5ab278928ee3df89929473350464083831ac928deb7e92bf040e475251aca3123ce076c8cc4a33994232aa518c1dd03ae494a517c2cd2ea928b6a48868694571d7c3ac8522945323b43dd8616944f0ff422784ba83e3086c0f84a25808220f2423c6452f5107b636884ab108d07a60f681e90455189e3c9862692370b8c48d862a94472f4c75884a11d25276e09289da943b4d449a9874b269927fe237849513fd188648d855c8c3b18743104a01943a280250fd65b08c52876a388ba90942397250dd53d2f9a2d5424f8b5a943310549304a1786722d7a368cb190da22c4230fc491091e0854111861e942b2c3c62584ab1891284e1d786dd0c2d28466b18b5309563582507c57b2d09280e0228a02941b1ed436c4a098f6a1daa291c3af0a450dae1b58a07ad260b92501c03d00824662500cba71cb6128c73849fd8f261e34348863493f7075c46749f98b42000a4fbc3831b7d1cc6357873108e127d66678b33094233724f9c635092927663c5878d0bbd20ae2db84672c7d1b9e3d686e68fc31b8439145918b1a16420f8c21303e11cce2af882a82cf10840b344f98b3a13e2367c4230d9d09762cd825c8dcf0ce4b5a41ff846607fa008c03b00210626342818882f31b9c0bc46558e66276211ac2352855116632a8458837b06f43f0434182de0d021b7c68d06dd27c604c809513db009c01744b784b612da2a9c5532afd27ae1188ab087a700e41e941ff8aa207fa402c3a910091f561d487d48b935b842e446798b8a19e24f4c89d1e69279e6bc8d450706321a364ce171c2a1e84364498f931e092c19346c997d230b47068cf51c2a370c7028ca71c2e1b2c0af83ab0d912796193832d049e1b82391d6e10e45278e72a8c41067237ca4f0c339066a30624b4cc1512d125964b2931293bb365c61d83331bd913162e785d10a3a05cc27d84c50eed276e093822a93af275c64e49d985a20dca4ebd735139527566a28f051a71274e16783708d931c84364497f92fe0c023fec7fd1a6527466cf84332971273e1be8dd2939b08ec61349cb9b8232941c08e00939331fc69f83831ab5271e11983ba938b1e343b646c9834a1b224e1c15f2a4d270620d9172937f5bf48a6413f829a04fc01741e3807a078a4ded56b04b112de3e684b690930f04535479d90921e7465c853f1c910a7e272829e83ef03cc0fb81f900921c92261c4c30a6926ee10d80c302d90dbe1b7812705c924e6277893893734aec0ec9214936f1b8c2ef49b38b6e58fa4d8c9b1084e108c99049b1a27a10848a344b38966223a4d7c4db087926b617787c2935702fc2618464935326a49ce842722e126a620d841d2319269e23a83e4872700d41c949a588d23f4a4d1c05d00b64a4a4d0c5b907c9267e204840b0af636824cec4dd0605266e2e786e889e710e45f744cd89e613324cbc997187e303419a8c2493331a3417e4997ad2a0ccc19c8d9a932b31046128bdf09b230e23c3cc4d0f0e303c61347878f0e368a4c7c6e10655263680e868081ef2e045ce80f716c9262e89b92f708324bca4c4c5b10eb6175a09dc187027520ae41585430a7a33624c3c7330e6e09924c1c145005d189e3c5862693034c8c8a4841926551c5e49993f48bb7176c38b86dd04dd189e31386e092ff590c2714763803a1d8a4bec451092525ee003840e92f3009407e45238dc20f3a08fc11f0a4525de30c8733097525d65a78b0506662d2a4a7c94f1c3925a66c789691c2925ce11d8b0a8f0f1e1c19b8d8a882f105c92a91110832498220bc973084a105c8844973a20e107c92846e18dca1b8425d45398886130c29c46218c420f3a4b8c7a90f56392a4b0c961239d1d8e012817a829f069c0a7475d8eba1d8c1e7473b8d1a1cea4b7c96d229e10548a6496d883a108c9a44969866e30b24b3d0ef238e10648e441e780f2079a393c7271bf52596210930892c310848e3495f8dea4d4a145d795051522c6ac988b122ca105c8b8495dac6e23724adcde52f3925664ad895922ad256e4ac841d26a9256620d8427229d24de989842722751b6636c87168b13162449b934892972db41998b8a8793252c3c583c892ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c4a049cf990e2c842558c88926b29c475940f781ee2c3243fc2451a91203606b86ad81ba00ba294c7590ebe1ab456044c99a6a34fc1be8c7e86e35b440b6434785520a9c1a389352eae143414e827b0a5209f42649777067e44a480e961904a220643f3880d09be0dc451a83c711e658b4565480daeae13f44f489cf10fe134c17488f3101a12a45914935926a0aa415381f909be134c0e1829d04f609f42649129203a2abcb0c82591032205c3f388f12c5a2ac249ac3470a1a143c27e827b0a5209f426482a705525ddc5af8a4713ee24d45644a4798fa291c6414aa1a9465662523c91d17ad27de0ee8a4f126b17a4b9444c9926a0d1c29482a70552142c4fb9757048a13224fbc34709fa142c49a8529053a0a9c1c089c9139e0dc61758370939f2274563837089934f4c9ed852f148d0e0626489cf070227da537cb8107062c9a1c0c3510702132251bcdef1ca60e0c65a493585520a9c13d829d146d22fe286834e8f875bf49a7434784f60a7415382a90f861bac13e834b068e5ddc894901d0e222abc12a8819102e1f9c43788f10e0e21fc49a856d070658b4569487fa2ce109c9c443478f8614441a3834b0a520a7415382a910fe27245238a6f156a07e243fc7c3069609ec13e85110a520a9c1548fb5158a21fc0e18aa0893f127c2558b848ffb292c3fe8c7a882313fc20847c38a5209ec15380f3053a0aa419888bf15ae09f43e1975706922b747b59777176a147420087730caa2b7e64e84a511e52b7651b97a315aa22743ce84411bde12ac5c04ad5af4623cc51f95c095a72b2421390f28f870a9c56b88bf04fa1f0c1a78ad50a5209ec1548ad315225dda569cfb510ff11c42268ad28f872b5c32188bf0a5209c41a2887f0f86209c28e487f8a521eec1a28271075e0c1456b88bf04f60a9c079829d05521474413887f1ed644a480e8aaf04aa204440c881d10e621bca178fb508f610046fa87730aae121c94e915f2dca4de243fc0f310fe07e40a981431f6a05dc06cc0d9005d21fe4e48b51145e041c43f8d5495af22fc5624ad58296164a569c9c90f3a2a9245fc2a915a609ec56b8471054e03cc45f86af05d65d5c32184130a520a7413e843d146e2b545138adb947e288a56cc4a31c091b463688c53094631a23e0c1dd0f812b5e45f82a9054e2b4cbab864304f613fc28984130a520a74198827d067e10f451b89e9025a0ba456a83c711e610e464e84ab2bb228fc5e14ad588e203cc32a889d2da2289c0e94ad3917e13fc2098529141e164419f86e915a625ec5144ad3917e0cfc13e8ad2957b04541e18abc953f2a7c1dd4ad38a5213fc13d829d054e0aa4198975713d205141748157087a104c0798a01146e0ffc4eb96d1005d2b3625587328f831f045f748e3895611046a348bf8552284423882a701e609ec289834f0c8618f4370827d087a09c429487bb053a238c2c993db02860cbc45f8a27143522fe1d788bf0aae121c48d48e388e210f43dd83af082603cc50d8a3707fa121c54089e7079e12ac4bb8d4711c634ea55cc74f0d012a7e45c885e8f83339c66b95d919c11a4607c87c08a5314a42868645158a1444294c64504f60a9c07985290d7e1d7c3488ab92aca085c13e8a9f1ed6353255ccad10d2314a43af86bf04f60a9c0798513069e0ebc13e8a9f087914a6322827b053a0a9c154827104fa1a44aad850b2aca143c3db811d078a08441098217295214a419f8ab92eee2b346ea8a4f0bd2375a566cacd15512ae651b8de715722aa2294c34f065e4ff429484e28d231a44568c64515891a46567833f04fa09ec21e84ff0c8a0a9c079829d13d20ba4a6386910e5a0ff45004ac59f062b12567c64514212b1e1748ac6878b1e141e2480da03a1a04976901d0b560964b00880c959b375c6ea81dd159717a4564d61923d128beb7e91d48d231ca408e8691145e25fa348c4d305d21a42563d427060104763c1811c958b4f347134ac39b6a36ec36b8ea088c3118476549b7880226da560c4b70e5921fe255887e957f2d442558d54957b02944b14a37946e26fa55dc10718012ae61be8dc895632ac48f34ab781e61904298c5310ed52ad6ac693df0d1b1a347484aa1adfa4d3c55091d482db05b41974ab383ae48021b8c37306e21e04ba24ab1a3aa47b444c91e4955f16b42d585a127112ab647985e9078d2a8e5cf8e53094638da51bd6fd154628da555d6fd26a52aa66568cc517c2330c59480af19252a9e8aa934d084a4d8a453c8a72bdd2a96b7e934c939f273c6f941b5836a14d2551c10723a92a86b7e89f9020e4532410c82113092a7e35587590d0e1cb24f4c30109c627a44bf4a8f93ea2cc42518ccc8f2b186c3ca413d827a52ba318cb5f17fe0ce46a143d587aa18c23e2c14b151e1f12516d47b2f0e4ddc20f9388907320e4726469d945a007400f869c90ff455c88c887f22992a6e305860925811bde3d586f6953314c43b442a3800e08ac15180f9005d2a5e003822b017200ba54acd951bce0cd47144a938dc2545a548c9e7094e2a02547c0dd01ae05aca57469981721a622c0c58116bd25eeb7e800e8b0334ac19a8d3e8a53048c31541c1881e25ec00e81c0879716041e58528926b24d45a74a8d8926295407d840e950756fc9a3874f267d05de0bb8a8291d758e44754999933221724dac60b1369) (ReplayFast.packedGroup 6 0x6c41a380c30c8a104c1028a650f860d1c50d82a90c8618f401380d905ae054c2188fe5028627c20a9c027025210bc13a8a1b1fca054c0a18691148200ba16bd3db131d08165af8a752e9212ac0ff40d982460a7406c94210d1a0b7206cc63d0c861b841a38f7d0c8a1eec154829d01b21dcc2fc820504d60264218837081b30ebc09182d71236054c06c41b18a1606c2471c0e100a506c61a380c30c8a104c013829d05521eec0d88099087610c4139837117ee29940fc87c38ffa2a044f3889d159a238a1b8c6430c7a0ebc3f086e103760cb419480251fca1dcc4dd891b0bbe1e34b6d41b18552014c06186450f760d1c5af86430c7a104c01381b10bf210bc13a877303f206ec5fb8a6508c2273c540810703ae440a0ddc3af0fc21b841b880251fca246c19441b185520a743228413025210f4141820508221dcc0d194f9036206ec3fe865395561f0c37a8a64895f257c9a742e185c20b7c09394a888c35bf48e3445b8f2a29e414640c381ee030a21cc27304ea57aa1e2c9bb0df5030e1e283b502aa030a1e2c303076b142c50842d5855213742f94147812a09a40ba814683f71b8425d86350bf209ac1fe85de8187142c0618a10823b25dc1bb40c38a160474209830305fa048c26e80c303f60b242898157076a0b544eb8a6485ab0b543e18aab0dea56821dac591004e17741e241fb8a16047406185912d020c0c3dd84dd05fa048c01382e5053a055c27f899b025210c404a893b0f1a0ed2061c50b023a0c0c17e8123004e18ec320829d055207ecb9e86e10e5a1bec102821b044610c44f880c309a627cc23041fb8552142c08e830309ba0bf40918027299e304c289815703f61e143c3843908620ed221cc4130e7a5bf498e898d26490f16013842f076b2b8c500434d8dc21bea16ac2d5078d0c6e13a95b285ab10e419c89ca840b17e4135828283ff351c19c8c06825310f4b2b828281ef0d1c15380f7025203dc15382a9068e16dc570945703f103de08e850d023a143c5978ae104fa0f1431e8645068e119c08e829d054e0aa401385b704f60f8427e80f7069e09c437089bb065e0d3410284af18fe35446ad8bfb19da34fc5a88d5302be03ac0ff42058c8a009c3fe89c905ae0b5457c8af481ef18a41a385b705520a9c14e811d15c20f142338645165e133c27e83e104f64f2413e8331040a12bc18d8bb715e62a8ca61833f04a203dc4088a5315be116c08388970ca50c6e18082b90abe009c198847b076a0cfc18d44af93462b5a18dd3c90636530c12888111032225c44984af14a62b7c22d81070d02194e33891970a821de2102c3010c8a009c4ac83b5176e28e410294c312c62bac24d865294732bcc5518a3714de0e0c2518de8876b19541678af881ef0ed407b8b9b0bce30024d1d4c3084e56e218dcc99196e32446518b2719721c8409786cd0635258e254849d010e3152102c2051656126c575495987021e6647984a90a631e645918b7f06fa2cda1e2cae1023a0a7415382a9068e16dca2b963f07ca004c13e84fd078a097cba78647141e164430c840f0a6228e44ac8d4c8a632cc419f82712792258c1a88cbb298614c44ac89a304a251344088107104a46bca5091d68a632944213841d24c2076c9cb43c5823a2b841a385b70a1e14341f28017054e009c3db876b0a620f143c887290e5e2d541a7862b04e25744109956496ab0a9c1a3833f12c52d2e6388beb070630ba598c497067e08744e8896295c3142c08e4adfa2a6041c8ec4acb891e12443c28a7094a7476c083915492c7005c0288dbc829f2c8c0a74539975a2ca42a08ba4825313742c9411d855204741538b2f03f1047608e8129157d12b6114879b09250d361a681b9283104a65978347023a0a7415382a9004e16dc1808ac51f6a119c32283e104f609c413e8349067e0d2c094851d095a05dc20087730a721954169802f013e2b544b183eb0f3a2b8452994c3084e56da529cacb14a5258e924935d22aa4a5c1e1811512c52b5656f8ad4823b14441a383d90239185e1fe8657091d04765088b2f068e16dc08e86470c321644ba787bb04be0a9c180861714022ba424983fb0452297a597c4dd068d185e1d783210c2d047615383c5023a09f4138863b0c8a009c1a385b70852177c25d8a01092a123c10e80f928c2118a592cb631705116e22d91de8d1f124c2488657081d04a6347812915f12afe5698abf1aad053e59b8b711792053c5e14aff922e027257ec94301c92bee12389da95232a444e44af595ea5ef4acd4af98d222bde31a849295eb2d5424d8b5c840b12741024653975e2c4448e8b84876b2cf45c98b9b1702194c1da4af3964e32d42518cae89e3123c24880732e1d117e365815f08be13c2578c5a115df0764b594aed82721fccb6a45318f6e14c2565cacb16612bae5998b8b07062f4a574c0270b22590452a8a0095cf1ee4a874a1988422862572d61926992b8e348849495c312943994ad795ae12a456ecbeb19aa32a448e8ce295af2cb45928b01123a2cd2569cad316ba129c6ba4ad3895212945ad4acb99ba02bc64a497d805e1a444be49f793ee2e2a564d64704a52b1e2d08ed2956b121c2384ab1a6a64d5c20c915a94e308542b34a41a7b601f21b8c2d706e1187e6cf861e93ef127c5c4499b8b22266c52045d78eb21d7c2eb4941892a)) (q (ReplayFast.packedGroup 6 0xb60258071005929762349408817f02fc38b4757abea21f2262cacd12a60b540d784c526464d0c56b8a98898b2b3c26281af159a0b5452e93210eae038c3318d6294bb2a6452e8ad7adfa037456682d5035e104c4d89543192d297654c80e3159a06bc4a98a5d159e556c26f923b1f0659a2567c95328bd2b363ab8953073e1dbc3598a9901c60d5254cc39f12a613143b74a6794ce4f6c196475792a61d5a4e6c39f2ead17ce1f58ac485ab0b5426d945e872f0a6c1cb41af873e254c0d7876e85c303cc3da85f70bf62a620d7c4c504fa137c1cf89532aa209d453382e10be606bc07185ff0d260bec5fb85ff0bc2556cab189cd1b722b265928dfa85c309d44a9839f2aa21a1414d827d14ce1afc1704ac1805e09a417245f38a2606ba159c2b3077506be35981af098b137c2f941afaab6035c06e85b10c020e7c13f84c509be2ef40d781f4898b085412184c492a719141cf80d92ab62b124a0c94128cd1dde3c18952835f08740d78776937b169c4de4ab5970612a46fe4aab9bce2a865c88e2116f638a236ac6d5069d29f63b38a7d0e561ca41324a8f8d02460253ec93d0ecd29e601e9611286529beb16954f04ed046e1e1811a8f8f1f1c5c04a53887e5462524c2390d960ce4b5d43ef87de5db2361c23b0d86062a147c60b051d0de617f8378948329f47ff49cd939a37ec11c8c48939b09044e64a3d8b562b2251cc3331b5d003eb0c800e9453586498f4a23ab661e1a509c1d905b927163c289c4916f583445b445b891e1254111845a8cff0f3c190867e93ef00dcaee407989ee01e24face271722128c70f49e78e9e4ffa4ebc6bf01ed274603580fc8e0b087438249bb87520e946c44069a2fe01a487b432f93760cba4e5c4dd08ed0cbe313832e938316cc1f249b79986129466040cb81960f924d5d291180245324d1c5d528d1267e4cf8427083645b24cfd397083a461a4cdc99b084e27024cdd39f083a463a4c7ccb71be2391c26c8e5482f737bc65a8e4509b2394a03cc07902f5263627e899e9313170c29d49798b8a099a4bbc295055925ce10e973b2f951da639787b70ed125a6343840e88334e2c8c88419274125762cd866312ba3cc23afc7590ebe297a4b1ce551be60cd46ce495f8b5a51fa4aac44d09252536b6094390c69252e3319350823b03cc08e41fb8f1a07ea49cc25b0f9a5edca5b855a926b24d489a8421226124d6213842325e1247e9c3842722c923262818be6916f194414145558c1615523f7c2592e1a28f2398c22b13b602f2385c1132195127e159849e8dc30acc370823717111c16111812b0d211b86159849f18591b2643a87ee87630ec49a7468d82aa54721d8d38925e24b241d893868a9f043409c453193ee52fc2558ad8866f0cdc42f449f847e25ca1b3c2e312f20d9a21ccf1717b90ff66088c2887d70a9c06c4225885212420fdc3cf0bbe110a0dec0bb13e506ee9259217220a465c0b2c5a10ee9036606c814f868e136c07b400b8fba002c04640d98d1a136c34681bb0d7e14440dd82250132026c218827300fe232434685b50552104c013850b09fe1abc26884df17d20bec15c83fd0c7a11c40b282d7193e030c53280d913e618d40a2844d01ce0b3c0a78acd1939059628584ff0826009c1ba8a610fc207ec0ad81bd204e10e40a983eb0a120594364849f1491142647985310956327221ccadb15c90ff62da8ae88377089404c809b086209cc464868d0826009c288850b159e16d414e88b72b32246c3dd81bb11d9089634685b50552009c11283fd0d7e142c27f86af09be0bec21c8283085e17e43988ae888731eec2da8275087224d421e8a2708e10ff6013868d044a232415484130a16144c27f84df00a60ff4141842f0bf21424355872c8a1316d414e88b72b321eec48d869b037706ec5fb8a6487fb16d4154829d04b609d448f84390f9a10f40948b8f116e56643dd855d0dc20cac24389ba844b16d415485ff0a121c2c3828283087a04a421c822507fa284c0fd854f156a157249ac25b0f9a28a41928954923f1aac3ac875f1581246e55087fc919313ac34647058bfe14243858705050610f4094843907fa0cac509854f0d0a1dca346c5110d1923064a58b188a5310a44644205840a230215fc21f057d08863a6822086d7092c29440bd817a0daa482c657136d1cde39b89d09173093c48f44c58b1613123aac3a70ea90cde19b88b882b315440ac477d877e1df2464c5d129a11ffe3b089888f97093c48247c3849e253215fc211057d08862d182208f8302dc3e545538752154a1b2c0f306c91a3628980948ca7295424882d30d210ffe0d1826b0ee50f162fc84ba828b05144be415382a6337c673853d19b50dc637083c4812b142c04a4205867236320a2c3ff15c50256154809481b327d454784ab0ffd030e0a181dd03b6465204ac09501860f641a3409581860f6406c84710c360c0c09682fd09fe081420980270c8a02542fc843b0ee60b3416882d714ca327c2308a3f0f8102561ec8471060605140ab82fd0492104c013837108720a0c04a89f1135602ecad48a230ca628fc1d682c912710dc60a2815707b21144348898313e20ffc36a812885bb00f446442d792d22c1c255856a840b036406181b181c65d5a0a9c9350a8614fc7564143a45e4c440ec91c481b3030c1ec850b053a) (q (ReplayFast.packedGroup 6 0x49fc20d9265018246940848bf92502198c0cd911500961bb45e3850f094e3a8a292c0c1234a04245fc9281096249b493f8663033644540258e27004e106c9328071099e130c93d92750a4239aa258d27f018246940848bf92502198c0cd9115009611a452e85831c4e106c93280710196122c281944e8213066c21b911481830424940927b018249b493f85a1054e493c0ee8a7882130304936803d24fe1684b2494528183066c88a81092502030493d41098b6e119c1f5963e818349fc331819b222a00f402594e3212a15244088819102a499430586070c0a207444b87e7112623a4038842d244218cc12680c10e9200bc08685730ade133c93a8603097a12fc23d84e50a8214f429284b10ca2034c0808109242600242a982668fef029ca7187f70c1229e42a095008faf422c444419b953e4a040cd829d2441066e93f966d10321f9c0cd9485234909e60538033020e09e43eb4a9fa4fe066c8d28a93acda204c46d84270ee1066e93f819b0552198c940419b83362fe4940829b054a4884927860b006e26f43a8927a8337066c21492648337066c93f40d9854e03644d947718b42198c3b885488eaf16843ab861091cb2394412828e95074bc49c493e324a9296e5d58b0f170624745d14a4da78248240ec927e941b087410a81f28f87508c3e195b284f321cc3df805d08fa09e41fb47338e665e92504c54314b5275e0ba832693a31e2410b85669253137400748e1a7e6436a447cae303a5222e541931726221d2c98a48838f461ec41c3481f89761d8e1358a928baf16d42eb44af895e4c2235ac5a90d410c5e01e900e8497092c4ed832311c200ba170c7630d3102be40f8883015e0b841be8c2706920c5c057888305c20df4613881f06f6034218bc317149a1afc40f44e7903e0c5c52686bf06f6207c44182e106fa02bc61386b501a10b861708dc9015e144c60f42e19baa12a45bb40af85c20cc40578883045e207c1a58dd709ce0cfc6c1837b153d02be170881f067e02bc6ea46b5903e0c5c4eb8a4c85c31ad417083eb0eef2ad46f342e1862e293435a8dd505c2375c40f837b06721afc3bb8303025a0a023bbc317149a18ec320881f06f603cc0ad815d069a360a35ac777103d139e3d48dd485c30c5c526881f0d6a0dec17084e711060df44478cf091072ca46ea8883111633021e4c50b19590b8617083c8911f08e418b8a4d103e1ad41bd80f30c52190431d8dd5141a19342f097890666360cb9e82649117142c2548cac910712ac594481f9a8232041be8d36815f360c0578d410eef0c5c526837b2f5102be2738dd717060fac0578de689cf350418b8a4d06f61ad45048317149a1ca43958d410d6a0dec079834b06e7099449e4317862e326c65243178706139a0ffc3511b3d07ae18b8650833b174408fc5b12d2104660c3888a81e3076c09a407b8b56521a00cc0350d01000603d928900324c140009139084e016c07891c3020e5b72078c019260a01ec94485c5000244e4154966d260e204c018c8db211100060138019260a168480080010842106c97a92f9009601c4376817d033206740c9922d0062470c2ca9303005e0434a7681db03fd00c600c93050002108497a804b08364be43768199245a16842f28031260e205447488190fea01040be8071004e046412e92fb256a0304017810d026d00c600c93050002108497a804b08364be43768199245a104c15489b32386133c233930325fa010c97d400181e200f48e1800105524c1a000c0f1007a470c020922d008a4bd40008031004e01ec9448019260a17142d090010cc617bc46c87bf06e61bb497c861107ee4bec23d80b708d205c44e886d303d6047a376c071085a02721b9c0f10082066491640f180f64a2400c93050b8a16841b980f1260d0dce1b98019260a01ec94485c50b421bb400c93050cc64c1c00c93050b42514c40c886f111e4bd42db84372c7e133c981846709ba4bf497d80432459006613f913900324bd4211c4232df9006626e922d1252006497d827f22722b6497a85b308561ddca04881f23851dde03d928900b64bec40f91c308da4c1c2d386090eee061c2f296652c3e3d7c408849d001a5aaa40fc107103d006600c827f2271006600c8929245a2b6497a85b30856297423391c3260e4c0c0838882803324a4916900104fe44e456c92f50b6610ac52e83e52386006408382ab260e169c00181d926052b6603d928900b648b42d684232cca1dda40fc81f0fce2064aef4acf883a5992494d2f9245a010403d928904fa09fc9719139030e1074054d44b01511dde13e92e286e70aa48e141ff854a4baa03dc07b04e644e203dcacf00f609d498291c30552198c983407b80f609d4982827125c609cc89c966d0336206440992f910de236c18b865115b2104c8e18569054a0bf40ff419b8b4259b420f819a827b168420f805d13ed01ee0be8275260a092c1388273227200dcb3688190fba24a497c807b2cae0c5c328816f2a3e0fac3c58acf23860a9414d92eb05fa1ddc1b987fd01ae04f2567c10704ea4c14b36881910de56d456792f895b309d498285a1159e2b6497c4acf84ea4c142d083170ca2104c2148ace95b3107cb5643d3ad1600241e94ad783b204d2567c88f25e913bea068134857f00ac0358013057e07ac2774a99a9c61524409856f2cfd) (ReplayFast.packedGroup 6 0x9fc9e48027001e16cc4768791075a1e6c1148fb504fa12542498545089e17446cf84670dd6006c15683a107ae09441bc8819102a59143fa87dd0fce23a44b085a7119e3b1476683931db9233e467948512ae3d0c3a58f5292c342ec8678f4f0d4a3e42467c7cd1e3a3d747e481072d450e4e46781d91df642bc1c990d492ab1d2c3a9493b830e2b5a1fec00f04521e6c47689a5092627447da4205840a0ff462b48ed93a2003c3cd82290852125444048eb8b8a046a396c72d1df510e60b097510871224e0498097005d0d762cf835c8dff0eb437f87fd20710ef62d6804504aa206443783bc9113038c23c48858f62271a440cfb507b2280243ec691092121d61d486cd2809210e0c1817f286920ce3a58e789043167433086f311d618ca404c3bb07151fde0838b268fb34d8c9e0874d277d1e963d281db03b247723d2cab326c51e5611996b88ebf076c0eb920484131d342d182088ebb1d3c93c44b1aec6109c25841d5877e075215bc64d056d1d561cd82ac8e9323c449245558b4e155239cc00504b1002e02088f52c3e002c40c4553ab22593c0aa82be878b0e342a9434386860f12396c5a70fed0afe49482be8ddb10a44c6419592520652031c64500c51b8602586ec8d3b06dc4e9449f8dc2157c24f40bd824e02f232bc0f314d9194e10e89fe86b30d643aa46178c6a2a32301c73d147d1766127865287ab16941ea424d849a2a5a2a9c0f3127505663d2815889cf104c57a445d956e1dba22dc821132506fe0df87392e99006e00d97c2878b1b743444391867e0fa20dec463037a117218ec5fd078908463d487a31ca90586117823104662c2a0a1c143265210748a341438836109c89f40c38186050c8e681d72471018e1f58d4d055219041cd814f00c6515cbcf4063829e27346568de71c4e2e4411e83a50f622a2c1cd80f30c8218ec10880c9018e0c7425197bb1c3e218442d829d105a33ec075864d0116041c48989bf04b60e446e481a5041e056c0318a611b2a0584b2f4391873603cc32a8391113a1cb43ca802c863b0a741cd80f30c82139c32a8391113a08743ca8af713e908467138b91073603cc320897b053a12ac71289f50f6e556c51784e70e5e19541c8889d0e5a18d4108831d0bb2116a299c04b086e0272258d1110842441a256c66313bd100661d8b0d095630f213cc9711c9a1ecc6f8419b9bda12ac6f741418bd205a2016c657091e185c0a0802d0282066c1a382791066283a13cc657091e17642e88a048337050432b848f080a185c0cd851507d9066e30b819b0282143456241e183c21ec43d38e7883c337f43d18e00833715ec29984728283078432b849301f2085410e848f0802101430b84ad04f605042bd858b054e0a7413c963f0096066c322802f03721eec34e89d3157d09e615482a70b0a15ec2c585870a3a154c13c847111d905062bd84b1054a180c1f6858b028211bc0fa94488c070fb426d855381a22afa258c4b10a67012c4d344b188e62b121e9cdfd1cee0cd46d3427994561d7a0f0c657091e101430b81af03c209e4237421984320c0a13cc1e10c2e195c2478405035e20ca10cc13f2b2107860f086171ac635342548b5283c3195c24785d1080a100424980f9043a185c0f083ed28920e645ca41e18b0a09ec2bd82230b160d340d7821d0b0e143cac8944f0f0e2dbc3498aab128a25845548a292c32076491841af8096143c04e419b97f2162c025872529f61bb2010c0212c324962060c4250b3e0f4a010c0c1086a008203ac03704aa300440884a314750086060827f222a066c0108469234a041c93d846710865094001922103ba0a649274021818216cc10c827924ca14a423d85d128da154c91f853304fe445493684b103c200848d28033020e06bc153830312e9008610c926d018216cc13c92650a5211ec2e88bf9250249ec267850124ea583403a85212a6e008431a8889110a19ac40d93f1097e00144218254896309d40604279818209fc88a805d083a180c936827908fa46945fc928124f6133c93a9537110221d430884b08c07030413f9115033611a48d2810708ce4a0420e805d0e9108662a9923f0a66066c060827f222a16cc30096df0ba2174c932921300ba10743019281043211a48d281070e935f443ec881329c50866932926d091e184423e887d043238d2301c0c104fe44542d986010ba2499420e805d03362fe423391a504f249b22a9c27d018114ce060827d018209fc39a85b30a1e14542a28fb48a4b143c56241afa8164a020cdc19b1f0606ba258c275242506be060827f222a16cc1f28013035e017493285d127ce103a0d7c0c104fe44547e991a5020e51320cdc0c10b660f9400a80131fa6469413f9115033606bc940884329c620443df84fd0a1a49ecb06860101221fdc93285bd24da0174a6c41fb820e2e420d7c0c10b660f9400a8fd3234a3e5c267850d24f649d430096df0b9e283c0d7875d249e310c0ee828d203649b20cdc0c10b660f94009819b24ca1744a56419b818209fc20e91148213148440440c181824694292927b096249b493f810917f24a04331819b222a012c7cb83df099e49d42908553004e3914261853300e201bc3c5878103f5154e258926d0a4a49ec93a85210212066c88a804b24fe106c93280710aa614d42618533043a5bec3c689548aa7)))) (q (q (ReplayFast.packedGroup 6 0x43f48c581d9043d00c6018920b02ca4b72018c0310cc618ca018c03111cd05a60138299054a09ac0b685de8283191401386d907c253043db87670e5e0f7c4848ec90e5609ac194827d0f6e009c1ef83e129823b243b3872b0e5e2424209850d04d60ca4198876f2ab61c641bd82bd0bbe0f9c14c82a502da0ae427e814102d205d41978bd682d310e40b48b5f031a12a45ab4175887205d40b4cb5f031a35b20a0c14102d22d740438c0682d32d7c19785e90f52021c0b48b56865f0cbc2c784a916150cbe42d884d065e12a4584432f834a0d820bacc2f18c630845c3858e82832b740a084a9160105060438b352e860504596416d865e5744413816d02ea114420543298fc20ca401285608db35d7436c827d0c8a09fc15282992ab614345fb87910e7a137426793c90f12474c34091ca8db31edc32287670e565d74152829907be556c39e84dd117e009c36c8bf716be1e443c49195235a473c8e880410bd226d23c4c789267e076491e4791964212a46444789aa02182c4dc46a3a4e2107c92e400f801e1a8a170c00f05c11c5e00787168497003c12545d7801e175a05fc00f017d1a6600786988cff003c33f4755801e25a2398c00f0e611cb60078a328383003c0e0424d801e0932151c00f05451c0e0078a5e8dff003c52b46ad801e276a0f4c00f03d11876007861c8c43003c3104687801e1ffa33bc00f126519d60078702800f003c003462f801e1a1a315c00f0ced183e007862e8b2b003c3074561801e18aa2aec00f0b29156e00785608aaf003c2ae440d801e156a1fec00f0aad0f5e007840c879f003c1e7422b801e08aa1d7c3eb05590eb60078699052d06ee0dd924a87435bf49a8439386725ce21bcc245297a554c35681f886b3003c121892e858b12a424d8ba08577091c41142ab87325d5a09fc3912e7e04fa0d0c1bb2496068403d924d2c32490426d84cf249200844aa9246837706ec882966d037601ec92691052492198c2d396192482205440988e911b642242b7862d0e96034a0ddc1bb00f64934b0c924124920aac8cb8469248a182415d80210e961dbc02580f312ba490c03886e1099e067c5a684c3060635ca15dd61909b64902155c07b249a198c2d39619248200f412a881511d211fc06941bbac32490403d924d0cc6136c01092490ede20ca069c4db004101ee03d80d3053a0aa40dd40d380f6492c2d082a9232e0a7490b803d07d60954408881910e61f9c15580a5007a16dcb1f882b0c8a491418b80d324923e7c6fa854108f6127455142ab8552465c01e807b2496168412a881910de411c920407b80f6586492041a184fe441203dc3eb09b600842d5827f220a09d4907805b17f2465c0d0827f09b6104c882802100f6204443982ab083a490a155c00f0ba25a8407982ab248a14a423d829d1bea485a144c6b92ebd0146028867483cb0ce46dc40618a821c7c0d3823310c2200c42c8a8903ca5414296811500c1087e01e85a714dd085e028804d08f103de0078afb289d006e822881711e21bd43a5856c801f03dc00784db09ba085c17f8303058a143cb2e84cf02fa0a2400d963d07360e6415d821f06b2054c37a8f8b293e42d21acc2c502fa003c26d84dd01ee085c17f821f099e3e14a4f90ae843f008486088a0842f003c26e84db0f221e6c3c48217043e1e5c1ac828916be0b14287800f2cba137426d801b11da1e441d68789042e087c0fa876b0dfe1ff4399972b0bd240fa1acc2a7054a07cc3f242c5851203dc476800f09b6137426782c517f20d647b29017204a404c512901e86b303dc1d7963d17ed0b1600784cf09ba136c144801b042e087c1d781f3057629ec1c9835906f200f486390d5058a42ba1c9c01b1e923c4c79d8f53208a19c4b0090a686b3006c0ec8379007a3e2c0108f7f058b096437a880a857703dc7928f65202e404c1bc8aee851303dc00d961d001d03de07b84db001d03de07b828904f63c32144c2bb0512439a15dc37911da003c14e8bf91fce1dd47a9428980364384b36881311b61f342e2908881ef0de400d80f704f63c0401b828921b6238412a881511d20de400d93f7218d0a2600d88ed001e0a745fc82891fb650947a44289803623b40078bf9020e3d2207bc27b075a0e4c07b8ec512523b3447a8819102a1f9c47482891e0e0aec76a8d9f0e5a3bca15dd0851df50a2601e829d1daa599cb1640f78726109c07b418b858a3c8207bc0370f9a016c2e28379066223b41d683af04b224b4bc08cc91022204c37586f302fa08dc40e88db069e5b9430684d501ee062c15d95fd108a2104418885b291e00a41428dbf14d21d5414491011be50aee09687cd103a183432680eb2dca20dc02d88ed0572044c9f1830105320e6415d959f1e3a29a465180c70f790aee3e6828781160d620c5c15d046e23b41d68281031636fc53487f9105a2104a478fd1050e0aea1c9c37911da003c5fc87cd0b8a0f5c1d090cf1df64274b3683c10c1220441c9880f0ce242ba1d0c3d712525a74476800f17f20e84783969b1de50e861eb88ed001e2fe44948393074242ec7c890a90ce259b47f9891887af23b40078791043e02dc52e84690afa287a1d0c74b12520e4cb4d909900323de21c9c4cf001d0de600d85a12cc508a62d5800a803723b43c482170ace2b141fe82171252087c0f987890ace) (ReplayFast.packedGroup 6 0x4854473861511b6440c1398059a41a1c9c26a4033807e48c401991030e0648f402c923b0b36198c13994e30a924834409856f0e4e41e202cc03304fe440a019c03f2462033491d85b3020e3d8c02c923d006648d42d382750b52538c3ba8003241a104c20e881110324854bbd9233106e1f9c11785d1287e52e408f86010146028401085290e261d6424383fd02ba156c16192228067016491e80330b4e095a02cc167019a48ec20e92330ba219fc01085ab00b1059e066923b020e09d4906805b2fa21f6c3f18107062e1c3a066c5a1152648f402cc7750e1d00fe01f923d0e06440c14e82a9242a059c8ca403f819a00fc3318058807f072c90a803f053646520e5c045007e465415489b52479059e05285ad0d9d00fe01f80cd8846440a01fc03f00b309fc91d403f807e108402c8703247a0f542b7816680b33d8c88184210b3e041c259835d10d2236c43887df0ad25f44a3c800900ae0164361823b019a072c3ac452ba47a48e429591031526465414d82a5242a48bc01b860b0ea20142295c5e10a551c9e91d85c5247a198c20984270836440c91984cf09b648dc01086bb0a76465401e84e9247114ee23492390a7648d2381d6190e0648c2388c0270af616143b1470f853a4852381c27f247616841f58bf9232a20ac91a8a79054e030a35dc04b00e2032c56285070dc114ae216923d246614ac8ca9233212a48ea295d23b053614ac90a46ad9bfe11f44a388768c2b1854256467f885e047a2d4c1070b4e50cc496881900125aba2a9c0c307911546ad9826b0f85146613489d687930f242d48cc08793154465285530f5a0f245f08b29047a0eec42f89070cfe32f4661830f0a3232b21e4c5530cfe32f448e83c88aa332942a9833917c216a466085190aa116a62d48b288cff19fc2a8ccad0aa2330a33fcb290a0a33042d4c4ab1985154e66285530abe26dc2888cac8ab3197c2ab4553998233146618b290952145c656455189522ca227aca4718fd002e2ce800a898b20a45db448d96662f4c5c58b9b163224445df445f8b5619c444c852111f2240444b881b0e7212fa22bc8630b1d0fc61c682d106010e762e1916c872b169c47a874b2ad506560ca855286cf205c2b987c8865f1d2c3a89352864300dcbb940dd81ba014a18fc4db278501de020807685bf0b7c3c742e3a346482c9e4807723f90b7e5048bc90a7e2f3a03bc8f510321fd440888970d0250442a0941680e701cc03b41498b5250ba07ec32f01fa0d143b083950eb60bbc07e867f0eca1a1417182df065e0c84388831f0662136c00f93fd02921a4c13e827b073a0d9c1f88f6b2db22a846a043f18c5e52b21b3c2e3024a007c124836712b50e763b280fd04fa0bbc13d8761072a1d6c33f8685063e0b8c092801f02920cbc4d7850b04920d9e356848d06cd03f63b2868505de0e54171814901fa1ab41ce824907e2142ca2743f18d0a0bbc1ca82e301fa1ab43b28149073a092426d82df003e1d843ad824f0a161aec35984fd06aa1a1c3aa89b113e627d21cec76505be1d840858513158903f63b2839505be0fc41978761042a159c07e97b701362b1207ec761042a159c34282ef072a0b8c092801f004a136c197824f073a1e4c19680fd04ea09cc246870f087a256a1cec765029210e43b082150ace136c177839505be1fc4197875b0d2615642a883550d8a28a43a096bb0e4d0e5e27a8702865f0bbc1ca962e85bf136ca74424388ae11d20a4c39f0d7605220b4c169171905261db80e3072e0fc44a189c50d66556c342824f0d26052417182df0dfe1fc400b801f065e08b4566824328ea1f043cf95a1158a27cc27f83e7073a2c94706845f18590e76ad096bb0d960e3e7318ba309563992121c4931401052634282eb098a0524121839d2aa22ef44a1838f2962157400780470b9201bc196408b811621d23c4c08b10851d9e04594348eb3022caba473181162012397c08b2a951c6604587d48417022c1054717811657ca36cc08b2ae5192e04588d28baf022c3e945c78116201a2c7c08b1241158604588d68aaf022c46845518ec21d6c1e743d7873a192a0f9c24303e62f2c10e8169296d0d863da8a7c80db01b4ac8432f82de0d62194c5b10aae12ea15ec1870b8d045e08b8765057a03cc2ee4117822e283c10f42bd8bae1d641eb421f8bba16c4b50821f097502d605980b50e2d087e30c83d6841f5ac4480418d83b202fe47b88f4817702ec05f4175854e07e203bc07704d21cc20b6d6fd227905a6013809701260d62028c5a729fa0952018c4db0a1e01440184165a8a61fba0a0ca7113e5014632297a6806319141ec8031028214343db87670ede556c397837b057a58244dd843916a231fc6a98d3f17f634ac5af8dcb0aa25ce40ae8861041e03ac676403180621edc1ef80271212174ca608567042609f419640318f6e0f7c01389091d925304018842904d6177a018c7b70ece0c143b7955b0e5e0f7c01389090b7a1cac76494c1028210e439e83e10a1a2a1c0b4805127fa1584012801f289e13f413585df07ce102c2b38215052e1a3c52e803102ca05b4b3688111026207446d95972112484400c92aa82db4f24aa48bfb031a35420b2d3c902da0594547416d8d024ee20b2c5a31dda09dc8db8abb250900c6010816500624f145269209043e4b6a0b2d191225a)) (q (ReplayFast.packedGroup 6 0x4db202bd4090b06133c5fc84dd09b658ec02780132c9a03940b8809f09860a943b78057135201a67118cad0a8238aa02bd399276a49e48c483bf00ba0454020965e802710a426d80bf099e1374009805717f250242cc806901960a940dd80d3278600849b681db0269034e06c813701a6444c0ed918881a719c401b81650d0220441b08897022a034cb0f4183826a04deb59911306c21d4a09ad6b3004103669b283630341032e376842900ae50242bd84fd081e03ec00e946d0afa013c26e80e500f707a4122820d0ace518c29540698852015ca0485990af62fe4027801309ba133c05f84db277a49cc9dc804100d213f432880cb081e4aac8c18055003a23d4408881d2dca1074b328229125a5e0407281830206070c38c874480d310a4562405783920a9c09a84290392137406c93c90026133c05f84db00ae01a455c80210ebe0454576406989b610a426e80130392036409a80bf099e015c0fc807b00ee179c8ef40578b6e0f9400a806927920f9c02b807b26ce4d8c08a88f50d0219c42d58811102e587c44b88f1282212f4242871f2bde1bcca3b88a280af015c01093c1240a04545634057a7920f9c2d58137022a015c76987f32402205cb3641378ce249dc37c814f0065015e33883c3022a505c83281c7026e1e940e78f4102fe59b440888970d16504425e851f2bde0a3445491f500ae171a09ac429039216dc1f280d90026137426784db08424ecc034926f2cda20643fa81fb26ba47e40eb8135030e053c99a44218842133c26d81c901b2004c15391ff21ea47ecb36881711e247643a7856d0dea053c8e5417589ba05d2210c4dd039210841e481d903ba0a9c0d0442189ba07e40fdc2a70393137426780bf09b616fc0fd93bd039206ec8c141c98b5647f401e927303b223d43a28819001a1f9c0e441fb8852137405f84db0b7e139406584cf00260b8c1fe8429017e10840fd44e589ba16fc26780bf09b606ec17184db017e16fc21484dd09ca06ec009853b2226464408a86710fd21a9229dc5cb0a764f122e5c5cb0a7649f22e5c671022a172a2f3c1d9079116fe26780bf0852136c90193c3276a19c426e9279022a16fc27285cb913612f22dfc115078600f432880cb255a462402d88f51022225c03287bd28224b5c053851f2df24eaa2d6c6290ede4ecc93793b722fe4d7499a874d030e59c428a8c0a81571d2c6b2405780ae02acb2f4019878619c42cf81a122aa4d649b19037022a59b430480191022205c40787430e7e225c47885bf0b8212f432588a52c3e57bc242459f924a240440d948911ea443a2adc3310c521dbc1ca93b704424d721cac39500424e9c9b0854980825a621cac74b072a45d4bb7910c872b1d2c01b83951eb24e921cad66d102e205442b88e9006e1d2c12c881711e21a842b685730d8e19bc2a49247072a17a471545498de600dc3a597cf1eb2196c2f4909724ce155c11481db10b6060c40440d38d1605f406940bf885202fc562453b884e07ea0ddc4290d75032eb1f857b1f5502fe21484fd0026143428786ed019602fc26e84cf09b61b840dd853b0a9215a42ad91a100ee48222b4d18f00ee44422adc10714b616a22a4d201230e4b542d387748a77198c259c4b51c4d06ee14c81f908c65be41e494c309661e9452692770376117c93544b38cc612ca231d5d71b3e25cc29a40cb854a10a4a04857d009e137456284fd0dda032c00e80fb2c9a083412284630ace14ae3c28492896b13f4287850d1cca37f4625891d1ced108e152876e817f004c26e84cf0852136c05f8423096a14ac93893bb0e9623d440a88e90536255c968452b8cc612cc8c2910d0a53010427444b5a76645fc9378663006e109c7788a43266a09c495444b3884e389a211c429281215ec7d585030dc102fe00984dd099e10a426d84b3017e47e48ff919d003601048e5827b084502fe26d84cf09ba004c25986630b422a4c25a917f24de4edc13d8a990dea02fa25ac03d09b610a426784dd002612cc549866309d200848c281d9009601c41e480cb04e609ec0f9850114464cea259d1fb24e24ecc0c693ba802710a42d985d11382180400985012c19108e33184231c4d116ea7195470ee1108e213866322fe13a48c2442189b6107626784dd07fa109c9df93b9278a01dc93e43fda306444c8c8807723110f5625487a9291e0adc30980670b96116c3be85e72bb50ea6583856b0952265a1b1c07726bd0d860d0874d0eb90d762d997252a1a1802161c9870c1d0a7e152830084af061c3bf9664845f137413e963c839706940d5885306c5059e1d483a5074e35fa05fc0c5113e02fa08bc077267d034e14f84bc819b076453c4059906a163a01fc1170d561642019c03f246200cc8ca80cd246a016421a89a4819b00fc91887d1007e48c406992390a4212d421f803f246201642d98033232a1a4c21a963b17f248f43a580cd004e237c30083610a1a332a066c033232a00fc91885bd0a7501660199195055248ec91e859b0cc600cc8ca803f246203342dc802102ce11a491a92390c121d2c31688e711b6016414d92150c2a09cc8814059a47648f42cd8663007e01649184167807e48c406685b900664654152963d0ede222c6b240cda47600cc8ca803f246203342959408819b00fc918923b247a166c3318033232a11a491a829b2086) (q (ReplayFast.packedGroup 6 0xc6e13e831a87233ffc456950683e7052c0f94261871a0b241c8973f0a32013438e82610b91154641d96f88a5f14bc5cf453b85320c0a299cb9f1c9e14be2558e528a57351c1bf8d3a8a3f48148cf817123f113d6086944f02fa587a272d13b261a4adc98986ad261505a61a48168897b169ca16449190f6124207ec0fd13590c860228320872708e41c94345868a1c4225acaa7154912ce1bd891a89330e3432b424f849e2b02248c345103d0b0e16189990c1d0c9e1648326891f08744f9448985be1e7425487328373009c7da844d03720f7c321846e837311340dc84c715f20f84070847088ff0e640d84463887e031423a442d818a294ca834421942a107e20f8421161d108e03197a8884312a4625441f8a1630ca20ec9530edd0f7626d830287b72854ad08339164a29da1eac5512cad0efe38f8456876b2804440846e873b0a94046439596d612945b643639bde129c70943619a8e285c603434f855a0ebcb50432b99c60ce45f542e3ab2e4a4216dcdbf183a0ccc6c0418f8f722542036c18f00d90b6613d827f0be90b1607d8489056b00b4207428d8dc2125407d8532849710b47d541ed847a07b2113c6dd0e4508964fa82c51cba12745d4420f926e02344b2420dadfa45920f6c7a711222a120d7c4b9039d067eb5294e0811b09ec046843709b613740d7850d033d06be26e81a1099e136c21b808d035e143c18181ed150e18c424e974883db4c5c9888077261d06be26e84db086e02340cfc3030931023621b808c82a7123c43e812313f903ce399879d0bd2054a046c4db011a012c26e801908d2245c0d7809d033e073a046c08d07be006a046c08d09b6137413d81ce811b143c27e804b07ca143426d84dd03da113c228809d04fe01bc046804b00fe03cc13d83030fc206dc5fb93ce83f7169c54c41ed80960f9423a808d87d620ac046891704f606bc26d81e989ba073e1818abe811b09fc1f589b317f201fc26d84dd0342164c7da850d0a1e13f413d8303036e2d7c27a87a5011a17a454341c991921b820ddca5509221a0c3428704836f2d7c6038d470dce35b20dac44f14a9060eae3936a82e3202c47a414789ba068209bc5b10c0104d637a95e68263174433f40c78ba2031a095c0f32b1e0d6208dd5a71ca1045e08b8895094e230208bc4a9094a2dac5c48333162d0426363871b0d2a1e842ab90e481cb07b436840cb8a1622ca063c42f28d902ce1bd8127036e0bec3fe408d84f6030a041d5351866389c7148de71c4222140af86cb1492217c34988a52e22138a03ec6190c1d01d6020969f011900d601d8fa50262031cb2f401b899e136c009807d004e2b1450083dd07b6006c30f84632df2123c43e8a5505b627f200dc01300fa2b1450083eb0032136c26784dd086e10d41ee83db0a22144cad084ff1f06020c05982710196006c0838ba7161e2ea45c182271745006e06593c9122a006c171920280370954408881511d201d4902803523de480400d91b480eb03948dd91ab23e201d4a1640e58e9611fc13b8663236d032e1fe80cb21ee034e87a90fd00ee43b2065d4e31026236c3b891870ad24602059c03300ae169c05585e50b5220645229144815747348e5807723a5020e013833106aa1e1c14196a905fe051c12485d905961a44125407d80f611ec03e850f0872142c28684fd0966020c5c895351c5230cc7108de719f62dec3d486cb074a5ae4075864d10be216c4528907105a155caf7866f07a9020e2548a5a80fb004c26e8019128a1b4c0098acb00f7142c4fa82c50969015e06593388033020c03d82a504f6006426e8bbc803301ec1388019054a03cc041804f0026133c26e85130a1614441ed805700fa1c94055812b01a60d3c16980b281a703cc16c80b393e62202055c2a5010603cc406407b854a020c02784db09ba015c5de8303015610dca04857d157e353403d84e68157136c15284dd06060ed400c4083809e137407282a5010610dc05a40838032142c027805702e20894440405781662bf201ad3912dee4eca00dc5c30235006600984dd2812133c2be8019003606d47d8878d054a250200dc2a509ba00644a194090afa518c00985830afe58ec24882b509ba2ef44a184db0026143c2868379048a159c03e852f0f06006c138830280371b5437f832b0752050c6a6401997f2136c21181712812160c267804f003259342614019809e015ca048599099e2fe426e84db2c76004c00d8069003245fc069810923150066034803500320084937925f24d219c41e185c3189e59b200cc069053600649678615274500d671582a50fb1006608a83c3006a01a4041939b054a0062041c05d01ca027cb30401b80ae50242cc84cf17f2137426d963b009e004c04182a500361a8ca048599099e137426d963b0ab60c0c2d688d501564d8200dd17f230244348c2801b0729020e14d808301a60104084918b22fa463c89680b10a421f5cbe94109808219c4512918722ee0e7442440d9841e249a069c021221e442c88889892211020e15283c30536039404f80d3022a00d412c881110321ef43fa80830efd034e01081a106c219c42cf80d3083e4874084926a81a7117c92d40cba47a045c9a34057a81216642678bf909ba136cb1d801300ae070c1528183272a4ee48c1841f0ede02fc0c193b5277a1d3c71540bf81b2) (ReplayFast.packedGroup 6 0x366c6f88e470c9a1b5c1df802881fb1c3406f8bb681c31afc06f870d16bd037e0ce84fd033a009c2d8870d2dbe024426884db026200fc084847908de02dc07084df048a543c06f87811f62194c23281f50a8a03f438240e1807e042426d847908de02dc0ce870d012209dc23280e10d0e07f2070c027007e042426d847908de02dc3868277033a047c2e786930bc2067c287843903aa36e41d480e10d1107560ea83c70936127424643c79bde128c5c042778b621c34b52819d0262009c08481410f6e143c08f85cf033e02442a282230df60ea401f84db08f203ec1f687810ba609f4a75829b0196038424c895912da29920eacde9170a12a470341bd8d7e0b3c1e3419d823e173c26881310e1a137c01385b12dbe5a947da89f307e60854111888682130424112870d021209f413f811f09be16c426885cd0b1602442c385cf033a0fcc52a89f3037a087410a87350a6e524c28e41098e1a1a4c2f081090a16568437e890f10c62b24bda945b174d042638685130a160f6a065cedb07f60f4c20983eb22921c3421a842f227a44fc2d2960f10ce21ac3df88e904ea445c3088993228211ec2408637223e182c13b81d50212032a1e9c4db227a0f4c0b643fb89b60fec877913d007e0ef48a443fb87f60aa423743fb88d6452489e85a5228a1c1c43588e929d644ec3a882770536447a1e9c415033a44fa1d9c7fb114a241c090c1952a26017409043a390c25eea1bac3fb089a101a090c7a7074a5f1caf78a490d961674b5685c30d2a236446d87bf101e0484481864f0b1d0dce1ec801a8377012c2da84e1004e245c01680c30376140c20743298e2a1eea16ecc2514823072155d7772df90a2e0dc848884c316cc21597b0843f1cac3948372826f0ca4384813682375a942bd8a548187012c57f409f82362e7201fc3eb09b609fc14583b3043e17dc130803f09be0aa415583a30ba617442e6858504fa16c41538053053a027c3f080c307a6227434e888e8187265c0b6846101861fda04fc471013e115422882dd06ea0f4c1c08ae503422bcc53289bf03b2061c4ca43d392b225ba16ec3d312de586451a8a7b05ba259a1e9c99701862bca1d1c27f05160ecc10f81510a1e17442e6827d0e6a0d1e24a8fb4843f5a84354821e85170fac130870d033d0986322803e84371bc42e0954883e3200c42c842d1d6d065611c88a72d7104aea2793f5004e0274344869100e2151a08ecdf1070632da017c02f07a611e4059c3a31ed609cc0ca83d31fca009c20986450c860a9c14e828b03e2064c0cc80970126224c09580b3023a25620f8c3a32f4207c4182859f08263daca2782a7053a0f4c321827307465e840f88305032a009c10d804915c625341d4421b86060bec34282e513e6087408e41f19ed609ec1e9848f0c861914013819504c25e8420f83471fca16b437585c903e20a9c14584a70b960d343f083750436084ca9988f28b9715ac2878db68b9312a41a345ad868e12a41e9848f0c8a009c0ca841f005e07c4153829d051616b432a975711e516b632186350ee61b6c2ef86e51b7507c61e9848f0c861914013819504c2107c0178f6b082634b46a38a61054e0a7410d806d051607c408e8a4a891f0f4c0178478868f00bc1e98479068e107e1398f6a868f0a9c1e986430c8a0d1c0ca8f6b08260a2c247829d083d123e209848f092a1e4c3c2950f14ce0e52247c06b0972563a20fc02712b22a0408e8655091d0f4e7b5827b2f420f4c2d68413158a2ad4254850d1cee0ce4287841e8b5b3dac209827b04e62d9c56295b30a1a143c52d44e796ce12a46d343d3956a104c56283d30666146c21043d3860a0f4c2548b83066a2eaa130c57d0b1a186c52a4195805e104c7da8225032a12a424d8b8508f20a9c322828b17720dfc1c18b7910fe2caa0cac413044a3ed40178195093a11e47038413044a3ed4153864505163a4c1bf83831bba21fc6674195805e2e2c23c82a70c8a0a2c5e9837f07062df443f8b32805f104c7b5827b2f420654152828b016a011c0138273005e513c273963d0b5a089cad9872304c2147435f87830b7f543c4ac45ad88263dac13d8195008e02d4bd08273005e513c273963d054a0bec342809d00d60aa401383a9121627cc2d688c1093a381c51c8c548b5b12a424d85ac89cf009c2738ae30f261c8c2cfc6b1095225d2017cf6b008e104c05a82a92f0606542cf8027012600ba2d6cb8516220ccc5b441959ed6104c0cc84b9057e02d402381950a1a0d0c1a581172f4106567b58413032a066425c82bf01c6211c01383a32f420ea4a75826112b20a2a2cfca190b3d00ae25c81990055167e928841b24a9166616096cf2bbe49521abc3570f0d13d6583856b0946081218fc31f094e12a4634431f9632129458b406f834a1c843b3404584fe166418f80450b0601bc0258027097202d4010802f89ea00ba18fc5830b32133c9de920b09ba0c7c577802080df09fc9e2806f255e16b42cf8021008201c49d09045103221bc2df8bb1271516fe00c84692762106c3ab45ada416167c010961927160c7c0ec84cf277a5acc13f85828b3f13742ccd6192715011621b938b008a257c209955d086e5b3c9c545838b4e5e12195c32b1951154e0fc8552823b0ddc4ec811c8af71744b50408381060f222b4ce51067237ba2adc4db0601))))) (q (q (q (ReplayFast.packedGroup 6 0x218446381371ca60dfc0a88235196a0d040b4807f01ce283406294f0826f211c562411d8e023ed45628345004e09e45cc8dcd1c96340c326818110b620b4489825b07c6047436287830f161e4c04881370e2e393c1cd836483032e643bd812f19660f5c727411d804e0f8c02f828314163f94449409f8202047419c809e823b1004080c3a5056a143c08083390f5a3104586811d183a1c84097885b17e220b40a5833101d630f432682b70aae096c36595b3186d04762878101067230f4287833102960ad40808339161a2a1cb198931186e1b2c62087ad074a128c3269535186a3bd461c871f0aae216c7ff887f17bd04065ce82b51caa143ca9a810106f604741bf82452ad23742080c50f187e54d415a8e550f4e08e4543814b06620ee442d8bb71dea391c38f81012a1e52543c196ed1ba206b436c80eb126104067238e550f4e08e41dc885b074a32dc4c781a70a8204044f581810bad04fe013813e856b0ad42878a7e856b0ad42879535150e009c0a580312aca084c16086390c7e0d32160ca87004e052c237844f069a1af4bd342b5976e575419c8c3d094630d20a5c997056a052c47f84ab1b310ad62878838829733cc6f782b5132e052c2c0883f15290ad63268df10f52362436688ff0b0226ec15a8ca305be36fc1c682c112c62a5416e8deb061a066a16ec71f034e0b72186cef50f8d0b7e4dd899711fe36246f886cd0f52193415a8ca3034a0b743908df30b020cc4bc642dd81d6163c3b38835061a244a160c4230b010ad6118823d19450a862e185c52535008e0119715084a2eca13bc1d909de23d212fd6cf04a20b0401e91e8840b265c102849d160d07a6208966e83cb13f472041d5839200120ddc3eb15a105d618f840082c70e5425384a91b6d001600283e1003500160d182a70b6e0a741f583e502c61314002850d0a1e18f40ba8bf904be053c0dd84fd03aa07a40f2803f03eb2674ad541e9804e0ea41b895aa83cb13940a18aa307062bca0ddc14f2cde15ec1414163800a0fac2db850d0a1e097c013814f1596030c08d8153850613f4328400587d63ed412f815300fe06ec00241538b6e097c1f585f307c23ed4013814f054e058c0f28a5510fa1a9c2658153039d07962db825f07d617cc1f08163054e25241f5814f050600fc0f441639f6a17cc013814f02360a0c3dd81630ca207ac1ea8fb5004e18d4b2b82cd157d058e7f2816309e105d61f58bf902e90726322801a834701fc0d141bd96c22d6c29e8b5882e316ac0b841b58b56160a0d1c4db0009067e3a689bc833b0f3401796fc832f188435387ba83230a6487f4163829e0ffa09ac3f116dd04c60c881970d3201cc33440d386da0da417e40cd8dd60cf204ec0e303e5010e15491c7053a4ae41539309008622f4241932500524c82021c8190fce00f4847931e800b006c233814f01a61374267813104fe0014053803d008616ac04e803304b2204443980cd24e249dc290844508fa058c93040cd8b56096440988db102e23c440888730269027606980430b56006c26e8437099e04c413f8005007a029c1e0804b029e23d44088817102621cc47888db013a03342d593b3266a04d685386f50ae615c4aa485ed0936111a04ec8f5102216ac01e8115013a587a021c4dd0042006c21b84cf0262119c13f8005007a029c1e0804b00865ee42d08135022a4114b0f8811013b05f43de8055013904d62d08021019a4eda021c4dd004200f4053827f099e010c9db93bb03b24114408881910e61f9c45d97048087137401080a704fe010c9e09045102221cc44b84490ae61de2021c4dd00860082002c46d000a481401091ff2412148408a85a1208a1d14408875f10e602347cf82a123750016236814f0b5604d48d08033233e467437a86710a42121447c8901112e206c25f800528a504d62d5846d029e02ac09a92010dea147a09ac8f51026236c40b88f1102221cc020846d00ee47ec37a90a70ada15c43a784f92a92023424d82a11bea46ca098c4cf09ba006c233846d026247dc8fa91f300ee466a098c4cf09ba006c233814f033a09fc01e819f026200cc92d813524d504c62d588f5102e23c409893a3266213b49d4413180ee04c4997938d026b106c09a419f80424eb49d78af1274d067600d846702c701c421b804b013a072428182b481a7006c233846d01a613749e481630b56096440c85ab033a29e415394c2833b45dc522910a82c7006c233918b004245f402184cf2309034e26e801b08da43dc26780d282831684293816282634ebc93580772749025635f80950edd047e227849682130b7462040fd804e29aa070c3990559037e6019106815300dc054402981fa16c40848027026200a406f86af01c103f626f80290a26042426d803f111209f42d88109004e04c401480df01c21a147f2843b09a2136c01f870d11c61c140d18c6717ee104c28586ab145211e4a7582df0e660a6c53294a309562752070c1b50639037e014851300521c3434985e10a1656a4298849f03ca0392014c0270e1a02442d880df01c2067c014834d044615145db4029833a1c3407084fd09be16c4b52850f033e037c08f85d3004e136c098803f021203f477a81410a8a11e43cf878101f60fb4014827d29d60a6c17d888911c625bc24c81bd05c900a672a8c3f1ca2341471f89971376) (ReplayFast.packedGroup 6 0x5bc002814f028a00a4153830301f217cc13a802b1f6a05dc7f282c08183112c25283b2800b03e427f800509ba05140a782a707b900160c4802b055205142f986430c7a06ec07c814f02f200140a5804308c2298c0b681070181062628080f8800b04fc321863d02f2595c002416f89fe03e20a2c5f30c8a05ba07cc1bb01f205ba07dc487028903e6153814f01f200a418181bb0312048c2f9863d07d60aa414e81972eae034412480fb0af617440e08655046903ee153814f01f200a418181bb0312048c2f983eb005603ec154975703320b74321829d032e0dc432a84dd03722b544b741b98f3a0e04552419987d63ed207cc3eb005617cc07d80f91f6903ee0ab816881f3053c1f5802b050617cc321863d054e0a740dd81970332088c07c80fb05ba0cf4160869d04de0c0c17d873b0d721eec25b419987d6053c01582830ca217cc32182a706e2125435796c101a214720cbc5f307d606e20c4c14f054e0bf40b7c3eb0165046e1b184a9094a2e22059c16f03a62afc573850f057e02cc10c819909fa065a059c2450a1e2b9c0ea8189029e0dec08d80b3136201c41f681f6857f0d842549748823716bc2a2811b0122191c23593d283a72afc0b7850f0a1a086427e81d284332d3c2548d4683a706640cb8a8109525c6a0cccc0709522c120cbcb5f0726285c42f8907032e2d7404381b6832f12a41878b5682df062455f850f0a1a2a1c076821116a2356c6a68d3f16be098c77a84fd074a217c42d8d531aa2241c0b7418987d656aa0c0c18117a6127474941818952126c5dc40f3ac32010a04bd619264101ae135824080572afc01586b9012e4fd40a7806b054e0862035c02b05b201ac03883468057025c9fa85f3029e1474153802b01e60c0c10c84d329ba1b7c371824081e700ac0d1827f012e0a9c139814f0a3a56cc9fa944f09be1abc14e82fb031217cc1548241120a074a015c1a304fe0a9c0dd85f3005606042c980f28057068c04b851d27ea17cc25c84d3005601ac03882bf29ba1e2c3c98fc1092a074a0c0c2a7029e073a04bc515012e064c0cc809303020d14153894283030a9c7da814f034609fc0dd818101e616d4268829d012e064c04982730be618f44f2819709122b945148a4f02962ab434e834105ba19da0cbc44d063d03ce14e85f32b3212cc1538197098e000c0798ae48303024c0a782a7035d01f62c88a0f0d360d3c0c0807c8767129c599419b83362e02115c2492f2e08aa1cac02905050dfe219873702f502d605a80bb08e90d8e1b18b8a86fb4cf49a2803300ee4cda08fc17b0306047a1bcc3ab01d6171a0a3c0410d2d009e01381468263009c098411b804e046a1b8c02713e5087e013821e8587009c1614369804e25321b2c0270b2d0d6601387c4869b009c1bc4345804e0d621a0c0270e3908660138218828b009c0a2433d804e0d3218fc02709850c760138ae2861b009c4be42df804e2be216ec0270d210b060138982856b009c51342a3804e0a8a155c0270c2d0996013852284ab009c3134241804e1dca11ac02704c9078e013848a835b009c221419f804e5cda0c5c0270d11060e01386348303009c2ee416b804e05aa0b9c02702e505ee01384ba82df1c7c36585592f8d05a61f088e2828f2534571403d807a58648a6403d807a00a48ad814709ba068447a881902d245520a3c1d522b200f4014915b0032169c234915522a21d2c0a393fa807b05bc14d800302de05ec14e91590cc643c401e915509b613a48ad416f82de05ee155914c82df05bc0ea915882df000c890860b1fa9051e477881b11ea051a0b4ca4521e104868cf91cd030e43da076ce27024203b47258def02de3914729853d02f605a40c094ba82f705bc06280e302f506061bd97571aad05a60768e4b02de3914729853d1bde090465a8a3707221f3c21f86248243211c6ab40ed973614347288169196a37bc090850f2e621e5442f8907114a1fec42d8c3d046605bc72281a72e3a0e9427e8e3d02be29240ca951303de5f1c2eb808101da1922090cdef02d204842878c3c82d314347288def0a1e30f4b98955b1ca62a740b4823903065ae20b7ce2702de062c0c08e528317062c0b7864503f9062e0b784fd1c7a0dec0cf8e530062143c2868c3d02be37bc72897312e3a29241c9818b0d26217c096954509c5067e0b781818a1e06046f78121187906065cd816f09fa38f4aad850f0a1a394c0c0837b1ca21e8461e8237153a37bcb9897bb0307217c43183b28303038c7dd416f9736392c0dc8f74824308e43d3873d146e0ee443088c7196a048411a8e4a82431cf411c87a7146e0ee442f8907114a1fec4318a9d09fa38f42868e510ad204820b4c4fd1c790016002802e827f053c141413787b20062097c4db0edd047600481e2821304245ef40e7964e12ac65a400380060234b0c934e8007000c9b481d50239000e8ab86290b4e000c08e812f0b4e455c01b8255102a23a408e935b27f6136c0c14003a3ba039c08395b9000504be2348018823b0aac9a740e7a3ba4da426e83bd269d027ea72819f102e15cc3a4409d8296027c0808331157e02741648519027d0276080809f157e2b140a582790662047412080e716ea04dc5cf837f077221844638235013a2c9a073cabf0956373c073812f2f76394c1be83d71969039e2558abf02de)) (q (ReplayFast.packedGroup 6 0x12a45d14137ad725d9c73b410b920e358c6a6830f16bd018e3db810b00c61ebc1f586450f6e159c10a82250c820fac0fb839b029e151409f836b08ba0c0c17e876b04d6048ca6740638f5e190431d83eb03ee0e6c322814f03921edcaad827f2c9e159c1098063067a00bc3c381990aa504be0c18fa281b300143d740bf8f0e0f64a7587868147142c1d4409b929e2784639406788de078c23c405188265bf41f5843708765e0c04d827b086201fc209800900a209cc129881110261efc40e88db00ce14449b992a1132603644c240999296000a028c27b087601fc004843707d602fcbc1805101b627c40718099013610c4209827305360a940978517044e074c358869d04a61424409800311b6028a097c36100be15aa05fc43707d611e402840678cc64dd413985c325465dc42f8806712f211ec37580be81b311ec05fc30509e902eebb8866326e6264c95040a3854217ba028c50b01361444ad0807f08422b2424f94a50672270c27f838e809f14340024041856e244c9b7402d8e96010406c857300a10066152812f026e136c00c8469005a1374286827d06ba06ba016c019025e00c4027813709b611a401680a30536038c05f8081017600c40c2826312b102fe26e82a9003204dc26d81cf025e11a405180e305362b2c016803102a6175424984cf043a085405f8567116a25620a9c03109b6133c05f895902a6109c0fa918b0e9a46220fac7510e9e01120e7c22f0fb1054e11a84fd07be195415540bf807a000c05f8a9b0959028e097850f09ba00640978031026e054c23484db005a0aa428684fd099e05bc05180ed039e000c33180be839f1f1c0c0838301c62bca051c18103ea073c2058409003e161c071829b01460cfcad540a385ca0d4412587d9084e17a48939189014645da125c4390f420cc411784270bd200f45a58ac32902279a117c0030e9e1d449e241f5860256aa0a9c13709b6054c0fa41cf841e26a20d7c3032b55054e00c8469026e136c097802d02a62b2a016c27b09ba0c0cad58acb018600b4283824a825f04dc26d801908d23ed415281cf025e09ec48b81ae839f137413e81ce825f006409b84691f6a0a9407182a9025e0a2c14d804f045e256454882638d3a19541ef82de845f11a4154803d00064b0c9ac861526c9083e4cd874b133d082e19c842083cb301458284ab180d02062978e4f0102143c6204081810205f42978e4f0a1a278a040c081173e08dc2978e4f01da37cc3d889c303c902066f98b9f010203b43d8826310be2294483820b1caa083c7208a49032a5734be3867109461922107c52f09fa393a105c52f0a1a393a0fdc4a9094a2f32073c0e7196507e622d916283e74bcc86f937e8303060455141db8e96248c2b98a3c83ab03ac11b8730820b0414abc41cb806e1a5a0c9c2452b09061654089c9095235f2074c0eb01d23fc2060c1ad08a6099205dc03d084e000a05ad32313025bf2058c4fd1625028e25e80b111c90036004827f0195002606580ab016a06149908009000a2b14991866301da00bc03884b90066179440a88e9097a4ae414d8478801302ac99080cb04e64a342e280b5030a143c05d802f00e212e41f680331406471c2f288111032205c40a881d0fce215c47480432646198c0ea81fb04ba41f4319931b257215d430286070f420a646cf820f06a2075c2f5838513f2002400680a3014208f4133820b006902ee06580ab264202d4076866300864c8a05ac27326420fac99186630826061494684d508b623748e388e9053612f495c40ab8196076c05a80c104fe02ac00d8469239e4cf40c684dd006502ae0608663086e02ec26d804b01da006c20d8469032601c43708199099e27b40be8033021a42fc0554193a392219499340c189b609fc9a286630326006c20d8469265a474c9a086e1033207cc01981d90a1e03020c9c43701d902d626d84dd006602d4999819323a64d042a4839c8327182413f8b97268902d626784dd006610dc26d827f016a1b841be866301da106c2949326816b140c287819309ba10dc02581a30036072c05a83df122e00b434789ed05560874af08abe83b7032c26e81a309b6133c02b41d58b363fea065c0cb0532076a065c0cb21de0a940ed40cbac3244f40ea9149223e182c0fc80cb22962964a8041f9ac3244f40ea9149223e182c5cb91468077076401d962c83b707e48a59619227a07548a481db2282451401e85490066117c26b914283f3586489e81d52292076c8a09145007a07e42a4803283f35864270913c83b7076c019961909ba44f20edd1452c3244f40ea9149007a1d44137914701961dbc0ed8469045e35920edc03d2296586489e81d52292168c3b7914503b604b43a890ef03f200ec46a8a6f0a76447a137c03d228a076cb0c913d03aa45243a8866304de11a487788fb0af109be1e482d51cf108d626487691391088e3bb850b159108666a38b4f0956351410c850b1a7d087e2888b5e83ef0e6c0e9c1d30d66053c3b741d38d661ed410f876a839700141da41c1871a0dfa0cac339032906ee0a782ac83730fac53940cb84fa032a022c0452321066603884c080c30e0c0304197874e072a0c4c397079d05e63a1882082df1314112416d80ba2b3a0a2c045083103e62d394e306ce5402015c12f2eed001607c800502de00ac280857a8057) (q (ReplayFast.packedGroup 6 0x4da0a3c15b028e1cf428a80650a1e34720adc50d1a45051e5fa850b09fa03b448e8d168243142c67e41158952142c680410d80ee2cfa07cc3990511035601c839b00560014bd440a5814a01941a4978a814b1afc032c06500ae12ac69240658072015c5a4855f01b1015e02b8b47167e2cec03280610672035458f807788fe00e2032c057168a12942898b3c80af015c2558d2280af01942558bf519ee0ce41f784a70882345c02b80ed0a7a34341ba8d1a80cb12ac253851301d9015e25584a11a2501162828d08806b10d426e827d005200e429d801904ea09fc04282a7099e015c0108045006a474c87e91ff0b4e0af201ac2750052006401c84dd04fa14ec04282a7099e015c010804504fe4f2412888190fce00d48c2948525a500d612888190fba204401a912d014a284c8c540358b4e00d415e928e806b04541e1805b00ca4af40c380352d450116022920b25ba4ef455e92ae80af09d413e84dd0052040c01c8085071a133c153827f00324f2429d85ab04b2204440c8817103a1fd447880f900ae0ff403b812124e6484490f83c3090a016c375806504c25a9408692630fda0b92090c1871276527c9da4077a34647f403b920281f309f426e84cf04fe00649e480f9028e056c8fc8121293d056e2d58259102a23a440b88f10e960fe20a3d3c9233a20f48cf40f984fa13740148103007209fc00c93c90a760ae40a380f90e96443c082921a828f09d413e84dd0052040c01c84cf04fe00649e4853b057206340a392cf2576449c0c3949e828f16ac12c88190fce20444128147136a520cb15962d062e1cfc3a183ab0c9a290480c81c5039a03ac4298851109e06ac418856102b6244c25486c5065a0c646c441058b56096440a88e910321f9c40888250d2e081cb15962d210a04120ccc4792df10616b7e92ca80c75bf4031417f8f260c320b6cab1007a00dcb0c934b143a1a0208dd20921fa10948f640ff81fe0212087c11b033503febd6810a81eb03fc2eb817f021e03d207ec95f2dfa03f4991415f89ba040a0acc4df0215054e17e8038827f07ec75784a717a104f69b891610d3e4e02085c2fb0071040e17f803881cb07a421e8fb4816358649914085860600e2030c421007201844238b1c80c32c2c04280b1162a2c040308ffe816300e4058800501ca040c0ba40b182162c740428b0116163ffc42d882d160602c458481bf050a54245888ef5084102c60858b1d010a2c045858fff16322c0c32680b11636108458c8ef50a2e2c4424d8b0c821710840158b1716321294586802b06ca0392058c85b16321e8c38b86cb0161040e0d48420810b00e41cc81b1084100e601c821880bb08f41dd885f120e22943fd815f2a265f1c0ca95cd0502017404285e307ee1b24a0b4039821600e409e8103005635f4076813f16be054c603808702b235b40db89111912040c0158d7d0a5621fc6b1415989fa040a0a9c50f020504fe2868102827b00e45ae410b8a16040e01c810302161eac50d8abf14222d7411f8005035206e427f8d71191235b40d38991119604f42898c06827b2d740af837919dd042e10c810b16be074c6be8abf142204f41c1813e827b2d7c08581d31afa286c55f8a11020600140a994ee82172afc10f810304321ecc1bd8b5d074604f41cf8c8914362afc5088103118e042a0a9c861035206e464481f11ae104f66be8abf142204f409fc1b9191104f6081821906f6150ca5d41378a2203b2085c7ab13220d946b840b38e4206941d380b306220c2c0d596f481671c841d3858f016621541849018820700e46ba40b3846201ba01cc03916be144401c8b5f0a1a2afa01cc0b30072040c5ab810b16a2143c582891d0431042e2858038820713f401ccabf09fe02cc0028a11157e286c0d48b5916b600e429f81b9139d00e60028abf1422040c39e80b316ae1b2c50d81a916b22d6c3d480390cc604dc46289070dee1a4c3b7837b021504dea66821880731b2c55f8a1107b2286c23d8ad3000a4e0c289805103ca46240af823b0072158c1e888c510ce21b445289070f7e23c4af781ef2dd21ad437b410381662d5c3658103026e193459c4137800a284455f8a1b035206f45b08b5916b64334289815904760792081c0b3000a284455f8a1b03522d645b0871f037a2d5c3658b5b02061d34085d4bb0431040e3d486630cba1bdc397890d0406230a059c0b3000a284455f8a1b035202cc55f84ff043208f41d284ab016635ac6b78abf14221ea437581b9139e069c2898c0514ea5c840af89c310c2040c0d540b38952042c28580b28217142cbde40b39a9a3bd46a98219095200ac0408d4d0166042c63f84d908c60e42085cae70a162d7c28787b1074a12a40158bfb1a9a56ac04e80812e423bd442f885b1aa6241c38f81370cbe155c365810a826f2d7cbe3810b89fa354207ed37524ae05b48b24063827a4c62018d619001900ae015810b006253aa015c10b0c8a042c2859565042a575401887b708de11e40fe876d138a1dbc05b87eb092a1cac01480fd080a0fb4031802b01da586404c40638216575401884790a1607f423780b70f6e1db43f59565042a271424a876f0e5603f420283ed2a7e0a6caad806309be00a439e84c922525e0c19096190d2e247a085c0632aca08b412382230a1a142c27e8355026e217c0858e651c42) (ReplayFast.packedGroup 6 0x142c03896fd029602040218069016a1d44532407187520f2a035c047010a00e435f8047010a00a401c8065000a00e42cc88190fba021400483952cae1ae426880712dfa1624035802280e3021400483952cae01a4036803d0342000c98485891de101b6002800900d61424aeb81290f3901ae45883cb0ea2026a034d253027a4c7a032c047010a1a140048395064a019415d80050a261afc3608a21092218742378ac480cb011c0428009072a09ac16480290d0a1ae435f86c102f601a4029806b052a0192034c047010a1b0435f86b900120e54192832305960b24342806900ca036c05b855d04920b7c03d4069810a1344004839504d209ac471806903d25b6403d88ae80d305ec2688009030601b428584fd12b222dc25a858908b201a2036c00914420f3c0d686b7015e12d2035c02900120ebc1568959000a01ac27e97770105011e02382ed0071019e95c93230112471a023c04705de00e2032c3250315011e152804705ce00e2023c0650a9a011a032c04707d6011c032842f12be0024190825910321f7420980fd00ce16a403691c680cf011c2098065085e002407e803906420dec15c853b2246019c4da406580120a0c02380650012142c288851309fe108421e83e72b420e3c0ca822280cb0194023406da33207448f04065807200242dd8053087a11cc0f480fb05a60ad2024d0f303f24592023c2a700ca5bf4153806500720ae4025806d0092011c5c8810700a101b6153847880cf257c12c8817109620643f38811104a00240658ee521e645948b391230cca197434b82072c5658b4074873f0462406452080b3109e0cec377856080cb0194004832112be5852032c0390572012c03280498092495a028c05123d90196025847900120c844af825910321f9c01c837b05722b14015838d07322ad40f084e3079208cc1dc964310b60aec426842100ca061c8e34047a7164c8c02391ea809314ec0244065820e52145d6835f16ed017601d92cc80a300b48f3404b801243cc8839167031a4582024c009064200848cc81052431011e0c382772705009e92b93870cf24a8a004c009007100368cc925701124862004c00902a2002426e8051001209ec013850d2b2201c413f804900fe00bcb7e80470019009e0288ac500a209cc13d827f00125644038806d289e012403f819d001a009c015850d008e0ea401789d71efa0c9c17687830b7e0232023c09d029604ac3e3402780fe06740068009009201747da810f005e009c04e400984f60022018c20b0445002602880310a1e0024025944f008e58fc4d0857f16de012c0958224808f00c413f80090096513c9fa80472a2201fc05581a309fa019cb1e829b08d216e406180650409019e018827f0012012ca2793f5008e01fc05583a9006220fc13f80090096513c9fa8047031604ac36287830f261b9403f80ab034600ac26d830308ea0f7c0b7837b087e030403381010f8d019e0c08067091a12747438e0707220caa033c4a9093617a403082011709011e1a184db026a011a004c0090a1e00c2004c03100121434b0c8421044601fc006953506ae0ce452d84a91ced019612a8f7c801320fc004404780be040a004c27f0b3220443df803129d6042c03280470552036c1398067001201c41f689ed048e141c0b580f7024e0b143154009805e03b4b7e8009078e02ea033c0470056146ca2783ed00e200bc01380ed2dfa02043e38af307060262032c0310a1e53ac13f8599103200c4015807f00ca586400683a907d225640d091d5148a4d32032c50d0061017e2fa87b9031e1652018cac504fe00c4139805d80fe02ac0258fb5021e0174004813f06720cd40ba816301260f8c02f817e80bb3ed428a8369051900c6018944f000a09fc087805d0d720024017807100cd0176a75830280631454139827f021e00c4004c07f2dfa02740044031821e01fc09f802f1002058c19a803080af55dc80c4045808a33dc59d8057095233ca02bc50b00ba019402b80451676129c2888cf280cb011406a8cf880bb33d4022c05d007206a402280a5168604dc28981aa808b017402281a903622fca02ec0450a1e142c5f880450a1e01842548136808b011402e802b026e2d24254850b1a0d01760d48039008a03640324045835206c411c8137074a01140db8b4313de0ce4b9084a910be218442d8d030ff6200c685805d18ee0e0c03b8d190a82069c1c884d91512029c06484ff01ea544c68a4077968600140a3813680bb06a40d881af008b08e409b87b1074a043408a871f00ba3ffc1c18541034e0e4426c885f10c2216c0f6953913d610fc1e080a7018a03243fd88590c5201dc19c84a908ea06e407a9513008901de2a0871f034e05c4296405d826e043425480390352017463c847f1a1d017609b810d0f620ce403b84fd094601746844077821a04dc19c87b1024201740ad80770a0a31d20adc50b19fd04862518136822b04dc0868115021a04dc25481210a1633ea090c10d026e3bd42518120821b06a45a3810d163e056c488850b167906e609b84a919f506de0d88d1e80cb019469041b181aa01920d4c1a9026e129428881a9026e12ac59e41af80ee342a0d4c50d035204dc28881ab8952340a0d4c50d1685056e27e8b4081f30d2c07c41478352128c6884137826e03546924137828e347402b8b45094e)))) (q (q (ReplayFast.packedGroup 6 0xc410488b1033e06242b28006806300844fd811a804f0014018829b069210e40a7800905d20c8413e82eb02ca205c42b88f110321fd4408881d067e09c44af8331008a0eac02382b9009a013c1a8806500c6002c3a6809f124a0e1c32688832ece19bc336845680175bf4004832124ae4e1c013820d2546071c00596e503aa3002032d6fd00120c840b2881711e2204440e882512be00f40d0800307424d4c95f89ab25220504114828f01d65b940568730809f5bf4002814f00120ba419082eb02ca2054474881711e220444af8045008e0ae4b21804f00c60194338820926fd019630186a080c75bf4004832102ca20643fa8811103a00849c4938b22ce4a940e397812dca02a40ea9774809f000c1d09353257e4a44475934a809b0014018829b029e0024174832104fa0bac0b2881511d2205c478833f008e01341f882cf113a018c02780092c32082448f404f809e28b2031c589009f1334271404d800a0bac1748043808e25fa018c005067e011c0dd80bd050a0d24124843904fa09c41a58331008a00c402184ff05c2013c14b858d0099013eb7e8009000a0ba4029814f06420bac0b2881511d2205c47888190fea204440e85bb12be011402382b9059e07044f685bd00aa004402780630412495a031d6fd13f608848f5404fadfa002419080212712459c9528075038e552402796dc80235bf4004803d0342000c8ea89ab26a64a440a089f70022013e0ea96e4809b00141a48249067e011c0dd804506620d2c21c82850062010c27f82e12e4e0a5c31185850dd20f3c04a83288087066c07682792b3e0acc5ce8061066e2d92018c047000a06ec1a48249029e0024174832104fa0bac0b2881711e20d2c209851d006219ac2c683f1075a13dc51688b1124a1622018c00506960d2419f8047037602f400482e900a60924175814f04fa00c401282cf2e4e188c3b787bb0f3206242c4403185ca0a444f68007005d001601c800502aa011c042800509d6001400480dd008e02141ca8031009a035c0218245009e0b3c0d9867513d9013e07f801f0699010e0028043008e02140148031009a035c004835901ba166440c87f5072a1a1419081c305ae00cc2a7824f13da06cc39b826d0d8205ea026c047010a0edc00240318012011c00280dd010a0e5419286c10061010e07c800480630c8c0c5833d01ae25da011c0bd0382281a002c03900c6001403293dd008e0342002c0650062008c00280a301e5008e018802304ea018c03293dd008e257c129881711e2010c14d84d3009a142c1d4804f12d5013602393dd0ede257c00482490f760134209842f2dfa0b5c065888b016a072c95c404d808e4f7402684d302460024b52851d10ba01a424c878b09f601ac0b9406981225a9406385d105461f2c1b784030cb20622021c02300c601949ee8047055a02f402185f90bfa070404140438086011c01182ad00c601949ee80312d4a01a442e406d81162dc2034c3a900564f7426995d71116066423b8a291b56020455a84210a72078483a404fac3228a498e88992649010e032804700460ab405e803104ea018c02184130bf217f427981c108e65bf405787872611010e9ee804700125a9428e885d02ae034cbc888b902ee3ed2018c04f00460194023806327ba0b0c3c681d30bfe09d40048031009a0a6c269850d0492010c24c850900d2299455280e70a66150c4ee4069801205b2021c0c7134611bc3964031804617ec2fb806300ca4f7402382ad017a13cc0e08030804700e403280630046054400483eb000a0a0cb2b850d00e2052cb7e80428047019400482832cae018c9ee804700d201cc14d80d100120a0cb2b80230a1a142c038814b2dfa01dc98f402389a61dbc00482832cae142403d806d00460b5c64f407b8caa01342dd8009050624f4bc88377078a1a3410e826d023e0392039c0090506018c02382ad00e60534098407380ca011c15680bd00c64f7400482832cae01a42dd807300561434038807b03820a4413688b90252085c528407b8056142c1c0407380ca011c15680bd00c64f74004828304921034039858710ba0a4416040698012011c2c496fd00d1019601c806500c6011c166815100f600ac0148c0904ea0c14004807f07d60aa414e901d00fa094412088110b7a20744ac803d2c320b8a03fc02b0052020c14d850b12b201fc04096fd154a0cbc1d0407f801200f401b895f2ec2586403f935081070ab46cf80318062272c057407b80520344014800512be302418d82750012055cbd48509007a00dc018829b00f6147420996fd07424afc03fca1d0d2d01ee2ff822700d7036c562403192be094c40a88e9055a367c4e5896b2c322b94018935303b64d42032c06300ca0bc401c406580c6011c03280470072302455780090506094c40c886f04d201aa034c003001201a401e406b8056002428584fd12b222dc01e80031ffa01a625783f526910196002803918120194bd4850880cb00145578253102e23c440c886f001200f40018ffd143a4d4c269977d2695018e0238085005200e40328009072a595c034817d0072166440c87f5010a002428986b900d6052c0658063012d01ae2c4841701e2008a034c04700720194034806a80ef00ac1d480810ea24c8a038c41300e101a60158085005200e42cc88190fba00241ca96570d72) (q (ReplayFast.packedGroup 6 0x4003803900060bcc01e82f70442459a003d61904fa00e400182f7000a003c00080372e1a204c46d82f3029e0a6c00383b0801f09f401c800305e6000401b970d1026236c17b8007001e47a2001d619000600e4004800106425c3440a88e9002209f417a91630cc6002401e857922c100460028011053e00e2001d61904fa004c00a8001000a00e4180801105360014978800325921554268937c802b000400483212e1a204c46d800680270a94008d6190026000400490f3220e00148988113002200f40eb90ca80270054000827d002600440008017000a4d349778a310e15005e0048001064223f4b86401580020024190970d002209f4009881710ae47540dd91e7146a1d442a4838903fe478a009d19915264952008c0112c3200e417a827d002a002400083212e1a204441b800515064bc49c490eb04fa000401c82f5271200149788271254247a4b8688190fce169c1a4814f0532038402292c90872002c34b8743002500560009255077a4682008c039002a004417a800900020c84b86881910de1d1c0254015802200e419f838d02ce0d2414c814f01c210e4022827105ea002400083212e1a206443787e7102220dc0028ffd00a2005c0c692ef253e0054875401780ba4e1200ac00b0b4e00140c692ef258e19cc9f1831506261a5cb1682b102f201ba008c03905ea0a64000800906425c3440c886f102a23a400480df00423ff490c908524a5003e0a7876f006e00e4128881511d20cfc1a58331039e18cca8086050c0e041c332806d17a9000626e8039000a156c152800100720bd401a82f30012003c88890f9231e06348c3400f8072000417a8035029e0bcc00493c902ca20643fa8005001e43ec88991370226589c8c4400f8072000417a8035029e0bcc00493c902ca2054474800f04ba0a64896400f8072053c1798001006a0bd400493c902ca2054474800f005a002412e8299224d003e12e8190800300d4000800f00720bd40a782f300124f240b2881311b620643ee8811106e20740da8011240e1dd414c92d88023109c0088107023a023a008c03905ea0bcc138814f2416468c8d490eb27c619e430680a909aa300437982370c9a03ac14382992371003e0008011001d004e1588286802300e417a8035029e0bcc00493c902ca20643f381b506f60d2454981070eea50fc83f811100c202840b08a4d102e23c440888370ce62234717815d271e065a007c03905ea00d40a782f300124f240b2881311b600d400391a1241200b490040078cc642242b78f18800300e417a8035029e0bcc00493c902ca20643f38005000247049158299256658b40ec93008003001401c82f5000200d40a782f300124f240b288190fce001c01a80051526041c914892b25fd001e0029193005a46fa002c039000a0064003400b81d603bc0674007800e002c0dd82e9029e001401a82eb067e0d24bab800f059e0db414880110026574c00d4013800a133caeb8291059e0b4400984750035004e00485510a9604bc0b4831c802302f417480050012004c03c816907be093401182490aca18ba007c0052eae133c19f81bb017a0d246cf8535001e005400e802501720b942bf80110a1613fc466822a8023053c4d38004801f0014267833f037602f46cf85352eae053c1a48a072a9a005c092857d001e00441f2850b0c3e59441154011829e11d2007c429134d002e00284dd000e0f740024007854e0bb400482a507320e6c1c68005006a0b9c14182ef036a094c40c87f5000e595c005817d001e091c00880ab006601043bf89f6801f1cd449c8587001d0046289817d05da00249e482ef000a00d40da82b9003e0044066814a803f0b9c00482ed2c86001401a828327920bbcb2b803500123ea44cd89a9041e1a02005c38d000e001401a82e700120a0cb2b804505da0a949e4839907360bbc0da825310321f7412d82b9087200c4055800b003e0104285802680170014055803500120a0cb2b8045279206d412988190fba096c15c804106e603b4040800b01ce015c0154041806a00240a14031800e0e34002803505ce002414182ef0062010400f80bf075101061cc839b071a001415c83730212020416d89dd127e039a018c007071a001401a82e700120a0c177841300620ea400fc05f0f72007c2ed4031800e045a015c64d0081009e07680810c9a0844020882f105a213c42d83bb1b7e406465140118102002c52080e6801703b46e684ab16e9001e152800505ce0bb417782cb006a00241418323003600d4004828304d205a4ae989ed04860cf2002c039000a001c0a782e904fa0bac13883490662011402382b90022070c004832102ca205c42b88f110321fd4408881d12be0eac20e96fd004e018c0058925013e1d34337866d0c9a5e4c1c580810f52142c2c788630565009e0048321007a068400189ab25224d4c1148139028203ac11b87192dc900460038005067e0ba4175804708fe010c0c98f82800f009c00282e904fa0bac19f82710696011c27e8007053627a2003c50b005600140a7800905d20c841758165102e23c440c87f51022207419f895f008a011c15c80530376001c040897f059e0a444f680550022018c3a6800a800f02f4004800505d2014c0a7832105d6059440a88e9102e23c440c85bb008e25fc1f882cf05220db414989ed2eee) (ReplayFast.packedGroup 5 0x4002815e801700fc0054003800600340008005054e0562006c00300020014005c2a702a5001e00281ea800700040028007000600a40064003800e00440058003006e004c000800905065e0c00282a52122134c14d81eb08265bf40c292f306a607ca009c037000e0044bc182591026236c40c87dd10221efc005800911625bf49c38fd726e9004600184e1001f0004002800d854a054a003c007001a09d401b802912be096440888370016000c00284d3001e586497992a310f24dfa007c001016100360058007006e5e0c12c881910de003c3f387dd001a3f84002800100120a0c20981ea801f47ac7fe9206801b001c005803700020014006802904ea257c12c8811103220744378011001e583a008d32325e64dd433e92a2801f00dc4af8259103221bc408881d000a00040058009131626040a292a7060e26140a49374801b002c01b80092f0622c412c96fd103247ac3ee87e71fc1002e00080050016054c26f80028017002c01c800305f20a9414c80072dfa00dc2d4800c801700e41cd838d0732002c022400d8b4e47b48d891e70e961a5a005c37b0016000c20985a7025a14942108439044607841e4808707722ea45d68b7710c21c84ad281a510061dd40ef400b854a11e4003c4dd00070004004800502060e54014800700060034b7e83cd0012104ca948425001622c2006c001000a040c003800300523aa493e400b915604ec9dc400380020014003800325e6495c08c9322800f58640018007001a169c0008037000a094440c87f502160a9414c8257008a169c0008009000a040c1ca8251102a23a440c87e704b61a4c085837b238e4b8403392b9001600ec1ad942d0d2e0adcac594a6801b000c0038001000a040c01480370066495410d8f6d000a48942d380010012040c1ca8251102a23a440c87e704b6042c1528299008a00348cc921906b6002ca1682b70cc2196c02c4007800600040048005020600a401b825110321fd44d889350962061cb3a40038002001426d81028003586401c814f00020024001916504e24a8c13e80372f060964408800525e60d2400382a505364244965835303e6134c0a7800525e600248489165270e207430682af05620d4cb728313062a20dc02d803720ce495c1808113058e15cc2bb867b2fae003c35f842103c21e22007d3870012459401b906701c610e43b3891f0cce290a003c039029e0004004800322ca09f401b978304b2205c42b88190fce47ac00382f305ee42440dd938b27060774099874f26f607fc1c440078002053c004800322ca09f401b978304b220648f587f5000a4bcc92b81132c4e4e0a001d6190012))) (q (ReplayFast.packedGroup 2 0x88c19984e71b29004e003803508f10046003803504ea002480e802912be0964408881d2c32003600080090006032c002911b226219f48ae40078002001c00282a70216137c0a94007800e104c004800d04be206443780032c1e0122003c011000200240038282802300340018009005e0674024400d89b6) (q (ReplayFast.packedGroup 1 0x14000800a800700240038035203a09d4014895f04b2204440e80032c3210bc006400380260004002800704ea00440f380090006032c562850f0842) (ReplayFast.packedGroup 0 0x8007000a05641528002800f003c001c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36271 : (runProg 6 (evenMask 217) (s36271,get4 s36271 0) p36271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 40] [30] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h82 h84 h86 h88 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z6446,(R u1 Z3 1)⟩,⟨(R u15 Z728 15),(R Z4372 u26 26),(R Z7031 u110 110),(R u15 Z728 15)⟩,⟨Z1808,(R Z4973 u26 26),Z1808,Z1808⟩,⟨(R Z2694 u120 120),(R (R Z5724 u38 38) u96 96),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z146,Z3663,(R Z6587 u110 110),Z146⟩,⟨(R u84 Z1016 84),(R (R Z4544 u96 96) u120 120),Z7172,(R u84 Z1016 84)⟩,⟨(R u40 Z1983 40),(R (R Z5106 u26 26) u38 38),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2943 113),Z5826,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3849,Z6735,(R u40 Z357 40)⟩,⟨(R Z1339 u82 82),(R Z4733 u72 72),(R Z7628 u110 110),(R Z1339 u82 82)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5468 u87 87),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3097 u44 44),Z6018,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z568,Z4076,Z6871,Z568⟩,⟨Z1510,(R (R Z4849 u72 72) u96 96),(R Z7763 u110 110),Z1510⟩,⟨(R u113 Z2528 113),Z5588,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3248 127),Z6147,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,Z6487,(R u65 Z26 65)⟩,⟨(R u79 Z750 79),(R (R Z4411 u26 26) u120 120),Z7081,(R u79 Z750 79)⟩,⟨(R u40 Z1830 40),(R Z4999 u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2743 113),(R Z5755 u38 38),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R Z6616 u110 110),(R u1 Z195 1)⟩,⟨(R u86 Z1111 86),Z4584,Z7359,(R u86 Z1111 86)⟩,⟨(R u40 Z2039 40),Z5136,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z5860 u120 120),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,Z6782,(R u65 Z437 65)⟩,⟨Z1371,(R (R Z4754 u26 26) u72 72),Z7649,Z1371⟩,⟨Z2300,(R Z5505 u87 87),Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6050,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z612,Z4120,Z6898,Z612⟩,⟨(R Z1549 u96 96),(R (R Z4868 u38 38) u72 72),Z7796,(R Z1549 u96 96)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5619 u38 38),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3265 63),Z6244,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3572,Z6523,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z768 15),Z4462,Z7118,(R u15 Z768 15)⟩,⟨Z1885,Z5020,Z1885,Z1885⟩,⟨(R u86 Z2797 86),Z5778,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3758,Z6670,(R u65 Z239 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z4638 u120 120),Z7436,(R (R Z1256 u17 17) u26 26)⟩,⟨Z2109,(R Z5161 u38 38),Z2109,Z2109⟩,⟨(R u106 Z3011 106),(R Z5938 u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z3990 u72 72) u87 87),Z6821,(R u106 Z489 106)⟩,⟨Z1423,(R (R Z4807 u72 72) u87 87),(R Z7684 u110 110),Z1423⟩,⟨Z2358,(R (R (R Z5533 u26 26) u38 38) u96 96),Z2358,Z2358⟩,⟨Z3183,(R Z6085 u110 110),Z3183,Z3183⟩⟩,⟨⟨Z669,Z4168,Z6969,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4892 u72 72),(R Z7850 u110 110),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),(R (R Z5654 u38 38) u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3319,Z6288,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,Z6558,(R u1 Z101 1)⟩,⟨Z936,Z4506,Z7142,Z936⟩,⟨Z1920,Z5047,Z1920,Z1920⟩,⟨Z2870,(R Z5802 u38 38),Z2870,Z2870⟩⟩,⟨⟨(R u86 Z292 86),Z3799,Z6706,(R u86 Z292 86)⟩,⟨Z1285,(R Z4700 u120 120),Z7568,Z1285⟩,⟨(R u106 Z2182 106),Z5189,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3057 127),Z5986,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4030 u72 72),(R Z6844 u110 110),(R u15 Z524 15)⟩,⟨Z1470,(R (R Z4825 u26 26) u72 72),Z7722,Z1470⟩,⟨(R u40 Z2468 40),(R (R Z5555 u26 26) u38 38),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3216,Z6120,Z3216,Z3216⟩⟩,⟨⟨Z693,(R Z4332 u87 87),Z6992,Z693⟩,⟨(R u106 Z1756 106),(R Z4912 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2647,Z5704,Z2647,Z2647⟩,⟨Z3372,Z6342,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3462,Z6456,(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R (R Z4378 u26 26) u96 96),Z7035,(R u15 Z732 15)⟩,⟨Z1812,(R Z4977 u26 26),Z1812,Z1812⟩,⟨(R u49 Z2706 49),(R Z5730 u96 96),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3670,Z6592,(R Z162 u20 20)⟩,⟨Z1038,(R Z4552 u96 96),Z7331,Z1038⟩,⟨Z2016,(R (R Z5112 u26 26) u120 120),Z2016,Z2016⟩,⟨(R u113 Z2953 113),Z5830,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z368 40),Z3861,Z6739,(R u40 Z368 40)⟩,⟨Z1344,(R Z4739 u72 72),Z7633,Z1344⟩,⟨(R u108 Z2276 108),(R (R Z5475 u38 38) u87 87),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3108,Z6023,Z3108,Z3108⟩⟩,⟨⟨Z586,(R Z4086 u38 38),(R Z6879 u110 110),Z586⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z4855 u72 72) u96 96),Z7767,(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2532 113),(R Z5598 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3252 127),(R Z6156 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,Z6492,(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z4422,Z7104,(R u79 Z754 79)⟩,⟨(R u108 Z1846 108),(R Z5004 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2753,(R Z5759 u38 38),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z206 1),Z3724,Z6622,(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4600 u38 38),(R Z7384 u110 110),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 Z2049 40),(R (R Z5145 u96 96) u120 120),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2995,(R Z5866 u120 120),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),Z3884,Z6790,(R u65 Z452 65)⟩,⟨Z1389,(R (R Z4759 u38 38) u72 72),Z7657,Z1389⟩,⟨Z2304,(R (R Z5510 u26 26) u96 96),Z2304,Z2304⟩,⟨(R u127 Z3151 127),Z6059,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4136 u26 26),Z6930,(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z4873 u38 38) u72 72) u120 120),(R Z7812 u110 110),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5623 u38 38),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),Z6252,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3582,Z6534,(R u65 Z63 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4470 u96 96),(R Z7124 u110 110),(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1896 u38 38),(R Z5025 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z5782,Z2806,Z2806⟩⟩,⟨⟨Z258,Z3763,(R Z6691 u110 110),Z258⟩,⟨Z1262,Z4676,Z7450,Z1262⟩,⟨(R u106 Z2116 106),Z5166,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3023 63),Z5956,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z497,(R Z3998 u72 72),Z6827,Z497⟩,⟨(R u84 Z1434 84),(R (R Z4812 u72 72) u87 87),Z7688,(R u84 Z1434 84)⟩,⟨(R Z2372 u38 38),(R (R Z5540 u26 26) u96 96),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3191,Z6090,Z3191,Z3191⟩⟩,⟨⟨Z678,Z4176,Z6973,Z678⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4897 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),(R Z5663 u38 38),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,Z6302,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z113,Z3633,Z6562,Z113⟩,⟨(R u84 Z951 84),(R Z4515 u96 96),(R Z7148 u110 110),(R u84 Z951 84)⟩,⟨Z1957,(R Z5051 u120 120),Z1957,Z1957⟩,⟨(R Z2881 u24 24),(R Z5807 u38 38),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z3813,Z6711,(R u15 Z302 15)⟩,⟨Z1317,Z4708,Z7586,Z1317⟩,⟨Z2204,(R (R Z5418 u26 26) u87 87),Z2204,Z2204⟩,⟨Z3068,Z5991,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4038 u72 72) u120 120),Z6848,(R u15 Z531 15)⟩,⟨Z1482,(R Z4830 u72 72),Z7730,Z1482⟩,⟨(R u49 Z2509 49),(R (R Z5563 u26 26) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3225,Z6125,Z3225,Z3225⟩⟩,⟨⟨Z705,(R Z4346 u87 87),Z6998,Z705⟩,⟨Z1770,Z4917,Z1770,Z1770⟩,⟨Z2664,(R Z5709 u96 96),Z2664,Z2664⟩,⟨Z3380,Z6404,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3488,Z6464,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z742 79),(R (R Z4386 u26 26) u38 38),Z7066,(R u79 Z742 79)⟩,⟨Z1817,Z4983,Z1817,Z1817⟩,⟨(R u49 Z2717 49),(R (R Z5744 u96 96) u120 120),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3692,Z6598,(R Z167 u20 20)⟩,⟨(R u86 Z1057 86),Z4560,Z7343,(R u86 Z1057 86)⟩,⟨(R Z2025 u104 104),Z5117,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,(R Z5835 u120 120),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z411 1),Z3866,Z6745,(R u1 Z411 1)⟩,⟨Z1351,(R Z4743 u72 72),(R Z7639 u110 110),Z1351⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5484 u87 87),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u108 Z3113 108),Z6028,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4100,Z6883,(R u108 Z595 108)⟩,⟨Z1533,(R (R Z4859 u38 38) u72 72),(R Z7783 u110 110),Z1533⟩,⟨(R u113 Z2536 113),(R (R Z5605 u96 96) u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),Z6162,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z6499,Z35⟩,⟨(R u15 Z760 15),Z4432,Z7108,(R u15 Z760 15)⟩,⟨(R u108 Z1853 108),(R Z5011 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2776 u22 22) u38 38),Z5764,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3739,(R Z6659 u110 110),(R u1 Z213 1)⟩,⟨Z1142,(R Z4608 u38 38),Z7412,Z1142⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5152,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨Z3002,(R Z5870 u120 120),Z3002,Z3002⟩⟩,⟨⟨(R Z480 u26 26),Z3903,Z6808,(R Z480 u26 26)⟩,⟨Z1394,(R Z4764 u72 72),(R Z7663 u110 110),Z1394⟩,⟨Z2338,(R Z5520 u26 26),Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6066,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4144,Z6936,(R u79 Z646 79)⟩,⟨Z1619,(R Z4878 u72 72),Z7817,Z1619⟩,⟨(R u113 Z2569 113),Z5630,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3273 63),Z6264,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3594,Z6539,(R u65 Z70 65)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z4478 u38 38),Z7128,(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z1901,Z5030,Z1901,Z1901⟩,⟨(R u63 Z2824 63),(R Z5786 u120 120),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3769,(R Z6695 u110 110),(R (R Z271 u22 22) u38 38)⟩,⟨Z1268,(R Z4684 u120 120),Z7476,Z1268⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5178,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3031 63),Z5960,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4006 u72 72) u96 96),Z6831,(R u106 Z501 106)⟩,⟨Z1447,(R (R Z4816 u26 26) u72 72),Z7695,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5545 u26 26),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,Z6095,Z3197,Z3197⟩⟩,⟨⟨Z684,Z4186,Z6980,Z684⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z4901 u72 72) u120 120),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2623 113),Z5670,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3328,Z6314,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z6567,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4524 u96 96),Z7160,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5055 u120 120),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u49 Z2920 49),(R (R Z5811 u38 38) u120 120),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3823,Z6720,(R u15 Z315 15)⟩,⟨Z1324,Z4716,Z7594,Z1324⟩,⟨(R Z2214 u44 44),(R (R Z5445 u38 38) u87 87),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3080,Z5996,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z550 79),(R Z4046 u72 72),Z6854,(R u79 Z550 79)⟩,⟨Z1494,(R Z4837 u72 72),(R Z7737 u110 110),Z1494⟩,⟨(R u49 Z2515 49),(R (R Z5578 u26 26) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3229 u110 110),Z6131,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z718,(R Z4356 u87 87),Z7008,Z718⟩,⟨Z1785,(R Z4956 u87 87),Z1785,Z1785⟩,⟨(R Z2671 u20 20),(R Z5715 u96 96),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3415,Z6416,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z6480 u110 110),(R u65 Z22 65)⟩,⟨(R u79 Z746 79),(R Z4404 u26 26),Z7072,(R u79 Z746 79)⟩,⟨Z1822,Z4990,Z1822,Z1822⟩,⟨(R u113 Z2731 113),(R (R Z5750 u96 96) u120 120),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3701,Z6606,(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4576,Z7351,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z2035 40),Z5128,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2986 u42 42),Z5855,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z423 1),Z3875,Z6768,(R u1 Z423 1)⟩,⟨Z1361,(R (R Z4748 u72 72) u120 120),Z7643,Z1361⟩,⟨(R u108 Z2286 108),(R Z5499 u87 87),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3124,Z6038,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z606 108),Z4108,Z6891,(R u108 Z606 108)⟩,⟨(R u86 Z1543 86),(R Z4864 u72 72),(R Z7792 u110 110),(R u86 Z1543 86)⟩,⟨Z2541,(R Z5614 u120 120),Z2541,Z2541⟩,⟨(R u127 Z3260 127),Z6167,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,(R Z6518 u110 110),(R u1 Z39 1)⟩,⟨(R u15 Z764 15),Z4452,(R Z7114 u110 110),(R u15 Z764 15)⟩,⟨Z1860,Z5016,Z1860,Z1860⟩,⟨Z2787,Z5774,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z3746,Z6664,(R u65 Z232 65)⟩,⟨Z1235,(R Z4620 u38 38),Z7424,Z1235⟩,⟨(R Z2104 u42 42),Z5156,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3007 106),Z5906,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z3963 u120 120),Z6817,(R (R Z484 u26 26) u42 42)⟩,⟨Z1413,(R (R (R Z4799 u26 26) u72 72) u87 87),Z7676,Z1413⟩,⟨(R Z2345 u110 110),(R Z5528 u26 26),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3166 127),Z6071,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4152,Z6944,(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),(R Z4882 u72 72),Z7840,(R Z1630 u24 24)⟩,⟨(R u113 Z2575 113),Z5648,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3296 127),(R Z6280 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,Z6548,(R u1 Z90 1)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4494,Z7136,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z1911,Z5035,Z1911,Z1911⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z5791 u38 38),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z282,Z3793,(R Z6700 u110 110),Z282⟩,⟨Z1277,Z4692,Z7486,Z1277⟩,⟨(R u106 Z2172 106),(R Z5184 u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3045 127),Z5980,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z506,(R (R Z4014 u38 38) u72 72),Z6837,Z506⟩,⟨Z1464,(R (R Z4821 u26 26) u72 72),(R Z7708 u110 110),Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5549 u26 26),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,Z6106,Z3208,Z3208⟩⟩,⟨⟨Z689,(R Z4318 u87 87),Z6986,Z689⟩,⟨(R u106 Z1749 106),Z4908,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2634 113),(R Z5679 u38 38),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,(R Z6336 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,Z6578,(R u65 Z129 65)⟩,⟨(R u84 Z1006 84),(R Z4536 u96 96),(R Z7168 u110 110),(R u84 Z1006 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5100 u87 87),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u49 Z2929 49),(R (R Z5815 u38 38) u120 120),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,Z6728,(R u79 Z341 79)⟩,⟨Z1333,(R Z4724 u120 120),Z7604,Z1333⟩,⟨Z2235,(R (R Z5463 u87 87) u96 96),Z2235,Z2235⟩,⟨Z3093,(R Z6013 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),(R Z4068 u26 26),Z6860,(R u79 Z557 79)⟩,⟨Z1499,(R Z4841 u72 72),Z7745,Z1499⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5583 u26 26),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3241 63),Z6138,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4364 u87 87),(R Z7023 u110 110),(R Z722 u110 110)⟩,⟨Z1789,(R (R Z4968 u26 26) u96 96),Z1789,Z1789⟩,⟨(R u84 Z2683 84),(R (R Z5720 u38 38) u96 96),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3432,(R Z6436 u110 110),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z6448,(R u1 Z4 1)⟩,⟨(R u15 Z729 15),(R Z4374 u26 26),(R Z7032 u110 110),(R u15 Z729 15)⟩,⟨Z1809,(R Z4974 u26 26),Z1809,Z1809⟩,⟨Z2700,(R Z5726 u96 96),Z2700,Z2700⟩⟩,⟨⟨Z150,Z3665,(R Z6588 u110 110),Z150⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4546 u96 96),Z7296,(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1989,(R Z5109 u26 26),Z1989,Z1989⟩,⟨(R u113 Z2946 113),Z5827,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3854,Z6736,(R u40 Z360 40)⟩,⟨(R Z1340 u82 82),(R (R Z4736 u72 72) u87 87),(R Z7629 u110 110),(R Z1340 u82 82)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5469 u87 87),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3099,Z6019,Z3099,Z3099⟩⟩,⟨⟨Z576,(R Z4078 u96 96),Z6872,Z576⟩,⟨Z1516,(R (R (R Z4850 u38 38) u72 72) u96 96),(R Z7764 u110 110),Z1516⟩,⟨(R u113 Z2529 113),(R Z5589 u38 38),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3249 127),Z6148,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,Z6488,(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R (R Z4412 u26 26) u120 120),Z7095,(R u79 Z751 79)⟩,⟨(R u40 Z1831 40),Z5001,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2744 113),(R Z5756 u38 38),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3718,Z6618,(R u1 Z199 1)⟩,⟨(R u86 Z1112 86),Z4586,Z7360,(R u86 Z1112 86)⟩,⟨(R u40 Z2040 40),(R Z5138 u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z5863 u120 120),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z6783,(R u65 Z440 65)⟩,⟨Z1381,(R Z4756 u72 72),Z7650,Z1381⟩,⟨Z2301,(R (R Z5506 u87 87) u120 120),Z2301,Z2301⟩,⟨(R u63 Z3137 63),Z6052,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,(R Z4130 u87 87),Z6899,Z618⟩,⟨Z1553,(R (R Z4870 u38 38) u72 72),(R Z7804 u110 110),Z1553⟩,⟨(R u49 Z2546 49),(R Z5620 u38 38),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z6248,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z6524,(R u1 Z44 1)⟩,⟨(R u79 Z785 79),Z4464,Z7119,(R u79 Z785 79)⟩,⟨(R Z1892 u38 38),(R Z5021 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2798 86),Z5779,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z244,Z3759,Z6671,Z244⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z4640 u120 120),(R Z7440 u110 110),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u106 Z2110 106),(R (R Z5162 u38 38) u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3013,Z5942,Z3013,Z3013⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z3994 u26 26) u72 72),Z6823,(R u106 Z492 106)⟩,⟨Z1424,(R (R Z4809 u72 72) u87 87),Z7685,Z1424⟩,⟨Z2364,(R (R Z5534 u26 26) u96 96),Z2364,Z2364⟩,⟨Z3188,(R Z6086 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z671,Z4170,Z6970,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4893 u72 72),(R Z7851 u110 110),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z5659 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,Z6290,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,Z6559,(R u1 Z102 1)⟩,⟨Z937,Z4510,Z7143,Z937⟩,⟨Z1922,(R Z5048 u120 120),Z1922,Z1922⟩,⟨(R u40 Z2871 40),(R Z5803 u38 38),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u86 Z293 86),Z3800,Z6707,(R u86 Z293 86)⟩,⟨Z1286,Z4702,Z7577,Z1286⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5190 u120 120),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3061 127),Z5987,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4032 u72 72),Z6845,(R u15 Z525 15)⟩,⟨Z1471,(R (R Z4827 u72 72) u96 96),(R Z7727 u110 110),Z1471⟩,⟨(R Z2477 u44 44),(R (R (R Z5556 u26 26) u38 38) u120 120),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3218,Z6121,Z3218,Z3218⟩⟩,⟨⟨Z694,(R (R Z4334 u38 38) u87 87),Z6993,Z694⟩,⟨(R u106 Z1758 106),Z4913,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2652,(R Z5706 u120 120),Z2652,Z2652⟩,⟨Z3375,Z6343,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,Z6458,(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R (R Z4379 u26 26) u96 96),Z7036,(R u15 Z734 15)⟩,⟨Z1813,(R Z4978 u26 26),Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R Z5738 u96 96),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3689,Z6594,(R Z164 u20 20)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z4555 u38 38),Z7332,(R (R Z1044 u17 17) u22 22)⟩,⟨Z2019,(R Z5114 u26 26),Z2019,Z2019⟩,⟨(R u113 Z2955 113),(R Z5832 u120 120),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3862,Z6740,(R Z374 u24 24)⟩,⟨Z1345,(R (R Z4740 u72 72) u96 96),Z7634,Z1345⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5477 u38 38) u87 87),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u108 Z3109 108),Z6025,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4088 u38 38),(R Z6880 u110 110),(R Z588 u44 44)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z4856 u72 72) u96 96) u120 120),Z7768,(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2533 113),(R (R Z5599 u38 38) u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3253 127),Z6158,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,Z6494,(R u65 Z31 65)⟩,⟨(R u79 Z757 79),(R Z4426 u96 96),Z7105,(R u79 Z757 79)⟩,⟨Z1847,(R Z5007 u96 96),Z1847,Z1847⟩,⟨Z2764,(R Z5760 u38 38),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z207 1),Z3733,Z6623,(R u1 Z207 1)⟩,⟨(R u86 Z1122 86),(R Z4602 u38 38),Z7386,(R u86 Z1122 86)⟩,⟨(R u40 Z2050 40),(R Z5146 u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z2997 106),(R Z5867 u120 120),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z455,Z3885,Z6791,Z455⟩,⟨Z1390,(R Z4760 u72 72),Z7658,Z1390⟩,⟨Z2313,(R Z5511 u26 26),Z2313,Z2313⟩,⟨(R u127 Z3152 127),Z6062,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4138,Z6931,(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4874 u38 38) u72 72),(R Z7813 u110 110),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5624 u38 38),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3270 63),Z6254,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,Z6535,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4472 u96 96),Z7125,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R (R Z5026 u38 38) u120 120),Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z5783 u120 120),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3764,(R Z6692 u110 110),(R Z268 u22 22)⟩,⟨Z1264,Z4678,Z7451,Z1264⟩,⟨(R u106 Z2119 106),Z5167,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3024 63),Z5957,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4000 u72 72),Z6828,(R u106 Z498 106)⟩,⟨(R u84 Z1435 84),(R (R Z4813 u26 26) u72 72),Z7691,(R u84 Z1435 84)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5541 u26 26) u96 96),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3194,Z6091,Z3194,Z3194⟩⟩,⟨⟨Z680,(R Z4178 u120 120),Z6976,Z680⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4898 u72 72) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z5667,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,Z6310,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z6563,(R u65 Z115 65)⟩,⟨(R u84 Z952 84),(R Z4516 u96 96),Z7149,(R u84 Z952 84)⟩,⟨Z1960,Z5052,Z1960,Z1960⟩,⟨Z2912,(R (R Z5808 u38 38) u120 120),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z3814,Z6712,(R u15 Z308 15)⟩,⟨Z1318,(R Z4710 u120 120),Z7587,Z1318⟩,⟨Z2205,(R (R Z5419 u26 26) u87 87),Z2205,Z2205⟩,⟨Z3071,Z5992,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4040 u72 72) u120 120),Z6850,(R u79 Z539 79)⟩,⟨Z1490,(R Z4834 u72 72),Z7731,Z1490⟩,⟨(R u49 Z2510 49),(R Z5573 u26 26),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3226 u110 110),Z6128,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z708,(R Z4350 u87 87),Z6999,Z708⟩,⟨Z1773,(R Z4918 u120 120),Z1773,Z1773⟩,⟨Z2668,(R Z5712 u96 96),Z2668,Z2668⟩,⟨Z3397,Z6407,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z6470,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),(R Z4398 u26 26),Z7067,(R u79 Z743 79)⟩,⟨Z1818,Z4986,Z1818,Z1818⟩,⟨(R u49 Z2718 49),(R (R Z5747 u96 96) u120 120),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3694,Z6599,(R u84 Z175 84)⟩,⟨(R u86 Z1058 86),Z4568,Z7344,(R u86 Z1058 86)⟩,⟨(R Z2027 u104 104),(R Z5118 u38 38),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R Z5836 u120 120),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),Z3868,Z6746,(R u1 Z414 1)⟩,⟨Z1355,(R Z4745 u72 72),Z7640,Z1355⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5485 u87 87) u120 120),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u108 Z3114 108),Z6030,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4102,Z6888,(R u108 Z600 108)⟩,⟨(R u86 Z1534 86),(R Z4860 u72 72),Z7784,(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),(R Z5607 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),Z6163,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,Z6511,(R u1 Z36 1)⟩,⟨(R u15 Z761 15),(R Z4434 u38 38),Z7109,(R u15 Z761 15)⟩,⟨Z1854,(R Z5012 u38 38),Z1854,Z1854⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5765 u120 120),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R Z6660 u110 110),(R u65 Z221 65)⟩,⟨Z1145,(R (R Z4610 u38 38) u120 120),Z7421,Z1145⟩,⟨(R u40 (R Z2056 u38 38) 40),Z5153,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u106 Z3003 106),Z5871,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z481 u42 42),(R Z3915 u87 87),Z6810,(R Z481 u42 42)⟩,⟨Z1400,(R (R Z4765 u72 72) u120 120),Z7666,Z1400⟩,⟨(R Z2342 u110 110),(R (R Z5521 u26 26) u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3163 127),Z6067,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4146 u96 96),Z6940,(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),(R Z4879 u72 72),(R Z7837 u110 110),(R Z1627 u24 24)⟩,⟨(R u113 Z2570 113),Z5638,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3274 63),Z6270,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3595,Z6540,(R Z87 u82 82)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),Z4482,(R Z7133 u110 110),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z1905,Z5032,Z1905,Z1905⟩,⟨(R u63 Z2826 63),(R Z5787 u120 120),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3771,(R Z6696 u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨Z1271,Z4686,Z7478,Z1271⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5179,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u63 Z3035 63),Z5968,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4008 u72 72) u96 96),Z6833,(R u106 Z503 106)⟩,⟨Z1452,(R (R (R Z4817 u26 26) u38 38) u72 72),Z7696,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5546 u26 26),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,Z6098,Z3199,Z3199⟩⟩,⟨⟨Z685,Z4188,Z6981,Z685⟩,⟨(R Z1735 u38 38),(R (R Z4902 u72 72) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2624 113),Z5671,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3342,Z6316,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,Z6568,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4530 u96 96),Z7161,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1973 u104 104),Z5056,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2921 49),(R Z5812 u38 38),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3829,Z6721,(R u15 Z317 15)⟩,⟨Z1326,Z4718,Z7595,Z1326⟩,⟨(R u108 Z2217 108),(R (R Z5454 u87 87) u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,Z5998,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z551 79),(R Z4048 u72 72),Z6855,(R u79 Z551 79)⟩,⟨Z1495,(R (R Z4838 u72 72) u96 96),Z7738,Z1495⟩,⟨(R u49 Z2518 49),(R Z5580 u26 26),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3233 63),Z6132,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4358 u87 87) u120 120),Z7010,(R Z719 u110 110)⟩,⟨Z1786,(R Z4962 u87 87),Z1786,Z1786⟩,⟨(R Z2672 u20 20),(R Z5716 u96 96),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3417,Z6418,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z6482,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),(R Z4406 u26 26),(R Z7078 u110 110),(R u79 Z747 79)⟩,⟨(R u40 Z1824 40),(R Z4991 u96 96),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2732 113),(R (R Z5751 u96 96) u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3703,Z6607,(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4578 u120 120),Z7353,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2036 40),(R Z5129 u38 38),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2987 u26 26),Z5856,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),Z3876,Z6769,(R u1 Z424 1)⟩,⟨Z1364,(R Z4749 u72 72),Z7644,Z1364⟩,⟨(R u108 Z2287 108),(R (R Z5500 u87 87) u120 120),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3125 63),Z6040,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4110 u120 120),Z6893,(R u108 Z607 108)⟩,⟨(R u86 Z1544 86),(R (R Z4865 u72 72) u120 120),(R Z7793 u110 110),(R u86 Z1544 86)⟩,⟨(R u49 Z2542 49),Z5615,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3261 127),Z6168,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R Z6519 u110 110),(R u1 Z40 1)⟩,⟨(R u15 Z765 15),Z4454,Z7115,(R u15 Z765 15)⟩,⟨(R u108 Z1864 108),Z5017,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u86 Z2788 86),Z5775,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3747,Z6666,(R u65 Z233 65)⟩,⟨Z1247,Z4628,(R Z7430 u110 110),Z1247⟩,⟨(R Z2105 u42 42),(R Z5157 u38 38),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3008 106),Z5914,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z3974 u72 72),Z6818,(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7677,(R (R Z1416 u20 20) u26 26)⟩,⟨Z2347,(R (R Z5529 u26 26) u120 120),Z2347,Z2347⟩,⟨Z3175,Z6078,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R Z4154 u38 38),Z6945,(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),(R Z4889 u72 72),Z7841,(R Z1631 u24 24)⟩,⟨(R Z2593 u82 82),(R Z5650 u120 120),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6284,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R Z6554 u110 110),(R u1 Z91 1)⟩,⟨Z917,Z4496,Z7137,Z917⟩,⟨Z1912,Z5042,Z1912,Z1912⟩,⟨Z2860,(R Z5792 u38 38),Z2860,Z2860⟩⟩,⟨⟨(R u86 Z283 86),Z3794,Z6702,(R u86 Z283 86)⟩,⟨Z1280,Z4694,Z7487,Z1280⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5185,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3049 127),Z5981,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,(R Z4018 u72 72),Z6838,Z512⟩,⟨Z1465,(R (R Z4822 u26 26) u72 72),Z7709,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5550 u26 26),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3210,Z6108,Z3210,Z3210⟩⟩,⟨⟨Z690,(R Z4322 u87 87),(R Z6988 u110 110),Z690⟩,⟨(R u106 Z1752 106),Z4909,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2635 113),Z5683,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3353,Z6338,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z6579,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4538 u96 96),(R Z7169 u110 110),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1977,(R Z5103 u26 26),Z1977,Z1977⟩,⟨(R u49 Z2930 49),Z5823,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3843,Z6729,(R u79 Z344 79)⟩,⟨(R Z1335 u82 82),(R Z4726 u120 120),Z7611,(R Z1335 u82 82)⟩,⟨Z2241,(R (R Z5464 u38 38) u87 87),Z2241,Z2241⟩,⟨(R Z3094 u44 44),(R Z6014 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z562,Z4070,Z6861,Z562⟩,⟨Z1500,(R Z4843 u72 72),Z7746,Z1500⟩,⟨(R u113 Z2525 113),(R (R Z5584 u26 26) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3242 63),Z6139,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4366 u87 87),Z7024,(R Z723 u110 110)⟩,⟨Z1796,(R Z4969 u26 26),Z1796,Z1796⟩,⟨(R u84 Z2688 84),(R (R Z5721 u38 38) u96 96),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3434,Z6438,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z6451,(R u1 Z5 1)⟩,⟨(R u15 Z730 15),(R Z4375 u26 26),(R Z7033 u110 110),(R u15 Z730 15)⟩,⟨Z1810,(R Z4975 u26 26),Z1810,Z1810⟩,⟨(R u49 Z2701 49),(R Z5728 u96 96),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z152,Z3666,Z6590,Z152⟩,⟨Z1023,(R Z4548 u96 96),Z7304,Z1023⟩,⟨Z1990,(R Z5110 u26 26),Z1990,Z1990⟩,⟨(R u113 Z2947 113),Z5828,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z364,Z3858,Z6737,Z364⟩,⟨Z1341,(R (R Z4737 u26 26) u72 72),Z7631,Z1341⟩,⟨(R u108 Z2273 108),(R Z5471 u87 87),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3100 108),Z6020,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z577,(R Z4080 u96 96),Z6873,Z577⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z4851 u72 72) u96 96),(R Z7765 u110 110),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),Z5596,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),(R Z6154 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,Z6490,(R u65 Z28 65)⟩,⟨(R u79 Z752 79),(R Z4418 u26 26),Z7097,(R u79 Z752 79)⟩,⟨Z1834,(R Z5002 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2745 113),(R Z5757 u38 38),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,Z6619,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4588,Z7361,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 Z2047 40),(R (R Z5139 u38 38) u96 96),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2992,Z5864,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z6785,(R u65 Z446 65)⟩,⟨Z1382,(R (R Z4757 u72 72) u96 96),Z7651,Z1382⟩,⟨Z2302,(R (R Z5507 u87 87) u120 120),Z2302,Z2302⟩,⟨(R u63 Z3139 63),Z6054,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4132 u87 87),Z6900,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4871 u38 38) u72 72),Z7805,(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R Z5621 u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),Z6250,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3577,Z6531,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z788 79),Z4466,Z7120,(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),(R Z5023 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2799 86),(R Z5780 u120 120),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z247,Z3760,Z6672,Z247⟩,⟨(R (R Z1259 u17 17) u26 26),Z4646,Z7441,(R (R Z1259 u17 17) u26 26)⟩,⟨(R u106 Z2113 106),(R Z5163 u38 38),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3018,Z5954,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z3995 u26 26) u72 72),(R Z6825 u110 110),(R u106 Z495 106)⟩,⟨(R u84 Z1428 84),(R (R (R Z4810 u72 72) u87 87) u120 120),Z7686,(R u84 Z1428 84)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z5538 u26 26) u96 96),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3189,(R Z6087 u110 110),Z3189,Z3189⟩⟩,⟨⟨Z676,Z4172,Z6971,Z676⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4894 u72 72),Z7852,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z5660 u96 96) u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,Z6291,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z6560,(R u1 Z103 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z4512,Z7144,(R (R Z940 u17 17) u20 20)⟩,⟨Z1923,Z5049,Z1923,Z1923⟩,⟨(R u40 Z2873 40),(R (R Z5804 u38 38) u120 120),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R Z295 u72 72),Z3810,Z6708,(R Z295 u72 72)⟩,⟨Z1287,Z4704,Z7579,Z1287⟩,⟨Z2189,(R Z5191 u120 120),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z5989,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4034 u72 72),Z6846,(R u15 Z529 15)⟩,⟨Z1478,(R Z4828 u72 72),(R Z7728 u110 110),Z1478⟩,⟨(R u108 Z2499 108),(R (R Z5558 u26 26) u38 38),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3221,Z6122,Z3221,Z3221⟩⟩,⟨⟨Z695,(R Z4338 u87 87),Z6995,Z695⟩,⟨Z1761,Z4915,Z1761,Z1761⟩,⟨Z2655,Z5707,Z2655,Z2655⟩,⟨Z3376,Z6344,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,Z6460,(R u1 Z12 1)⟩,⟨(R u15 Z737 15),(R (R Z4380 u26 26) u96 96),Z7056,(R u15 Z737 15)⟩,⟨Z1814,Z4981,Z1814,Z1814⟩,⟨(R u49 Z2712 49),(R Z5739 u96 96),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3690,Z6595,(R Z165 u20 20)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4556 u38 38),Z7333,(R (R Z1046 u17 17) u22 22)⟩,⟨Z2022,Z5115,Z2022,Z2022⟩,⟨(R u113 Z2956 113),Z5833,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z3863,Z6742,Z406⟩,⟨Z1349,(R Z4741 u72 72),Z7635,Z1349⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z5478 u38 38) u87 87) u120 120),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3111 108),Z6026,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4092,Z6881,(R Z590 u44 44)⟩,⟨(R u86 Z1531 86),(R (R Z4857 u72 72) u96 96),Z7770,(R u86 Z1531 86)⟩,⟨(R u113 Z2534 113),(R Z5600 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),Z6159,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,Z6495,(R u65 Z32 65)⟩,⟨Z758,(R Z4428 u96 96),Z7106,Z758⟩,⟨Z1848,(R Z5008 u96 96),Z1848,Z1848⟩,⟨(R Z2774 u38 38),Z5762,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,Z6627,(R u1 Z211 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4604 u38 38),(R Z7393 u110 110),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z5148 u38 38),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z2998,Z5868,Z2998,Z2998⟩⟩,⟨⟨Z459,Z3886,Z6792,Z459⟩,⟨Z1392,(R Z4762 u72 72),Z7659,Z1392⟩,⟨Z2318,(R (R Z5518 u26 26) u120 120),Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6063,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4140,Z6934,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4875 u38 38) u72 72),(R Z7814 u110 110),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5628,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3271 63),Z6256,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z6536,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4474,Z7126,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1899,(R Z5027 u38 38),Z1899,Z1899⟩,⟨(R u63 Z2815 63),Z5784,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3765,(R Z6693 u110 110),(R Z269 u38 38)⟩,⟨Z1265,Z4680,Z7452,Z1265⟩,⟨Z2135,Z5168,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z5958,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z499,(R Z4002 u72 72),Z6829,Z499⟩,⟨(R u84 Z1440 84),(R (R Z4814 u26 26) u72 72),(R Z7693 u110 110),(R u84 Z1440 84)⟩,⟨Z2401,(R (R Z5542 u26 26) u38 38),Z2401,Z2401⟩,⟨Z3195,Z6092,Z3195,Z3195⟩⟩,⟨⟨Z682,(R Z4180 u120 120),(R Z6978 u110 110),Z682⟩,⟨Z1712,(R Z4899 u72 72),Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z5668,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,Z6311,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z6564,(R u65 Z116 65)⟩,⟨(R u84 Z953 84),(R (R Z4518 u38 38) u96 96),Z7151,(R u84 Z953 84)⟩,⟨Z1969,Z5053,Z1969,Z1969⟩,⟨(R u49 Z2914 49),(R Z5809 u38 38),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,Z6713,(R u15 Z309 15)⟩,⟨Z1320,(R Z4712 u120 120),Z7591,Z1320⟩,⟨(R Z2210 u44 44),(R (R Z5421 u26 26) u87 87),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3073,Z5994,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z543 79),(R Z4042 u72 72),(R Z6852 u110 110),(R u79 Z543 79)⟩,⟨Z1491,(R (R Z4835 u72 72) u120 120),Z7732,Z1491⟩,⟨(R u49 Z2511 49),(R (R Z5574 u26 26) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u110 110),Z6129,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z711,(R Z4354 u87 87),Z7000,Z711⟩,⟨Z1782,Z4919,Z1782,Z1782⟩,⟨(R Z2669 u20 20),(R Z5713 u96 96),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3412,Z6410,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z6471,(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R Z4400 u26 26),Z7070,(R u79 Z744 79)⟩,⟨(R u40 Z1819 40),Z4987,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2719 49),(R Z5748 u96 96),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3696,Z6600,(R u84 Z177 84)⟩,⟨(R u86 Z1059 86),Z4572,Z7345,(R u86 Z1059 86)⟩,⟨(R Z2028 u104 104),Z5123,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2966,Z5853,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z415 1),Z3873,Z6747,(R u1 Z415 1)⟩,⟨Z1356,(R Z4746 u72 72),Z7641,Z1356⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5495 u87 87),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3116 108),Z6031,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z602,Z4104,Z6889,Z602⟩,⟨(R u86 Z1535 86),(R Z4862 u72 72),Z7785,(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),(R Z5608 u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3258 127),Z6164,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,Z6512,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z4446,Z7110,(R u15 Z762 15)⟩,⟨(R u108 Z1858 108),Z5013,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2778 u22 22) u38 38),Z5766,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3742,Z6662,(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z4616 u38 38),Z7422,(R Z1153 u24 24)⟩,⟨Z2083,(R Z5154 u120 120),Z2083,Z2083⟩,⟨Z3004,Z5882,Z3004,Z3004⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z3939 u38 38),Z6815,(R (R Z482 u26 26) u42 42)⟩,⟨Z1401,(R Z4766 u72 72),(R Z7674 u110 110),Z1401⟩,⟨(R Z2343 u110 110),(R Z5522 u26 26),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3164 127),Z6068,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4148 u96 96),(R Z6942 u110 110),(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),(R (R Z4880 u72 72) u120 120),(R Z7838 u110 110),(R Z1628 u24 24)⟩,⟨(R u113 Z2572 113),(R Z5640 u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3291 127),Z6272,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z88,Z3596,Z6546,Z88⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z4490,Z7134,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z1906,(R Z5033 u120 120),Z1906,Z1906⟩,⟨(R u127 Z2846 127),Z5788,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3773,(R Z6698 u110 110),(R (R Z273 u22 22) u38 38)⟩,⟨Z1273,Z4688,(R Z7483 u110 110),Z1273⟩,⟨(R u106 Z2170 106),(R Z5180 u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3036 63),Z5970,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4010 u72 72),(R Z6835 u110 110),(R u106 Z504 106)⟩,⟨Z1454,(R (R Z4818 u26 26) u72 72),Z7702,Z1454⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5547 u26 26),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,Z6099,Z3200,Z3200⟩⟩,⟨⟨Z686,(R (R Z4314 u26 26) u87 87),Z6982,Z686⟩,⟨(R Z1736 u42 42),(R Z4903 u72 72),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2632 113),(R (R Z5677 u38 38) u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3345,Z6318,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,Z6570,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4532 u96 96),Z7162,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5092 u87 87),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u49 Z2926 49),(R Z5813 u38 38),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,Z6725,(R u15 Z318 15)⟩,⟨Z1327,Z4720,Z7596,Z1327⟩,⟨(R u108 Z2223 108),(R (R Z5460 u87 87) u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3086,Z6006,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),Z4052,Z6857,(R u79 Z555 79)⟩,⟨Z1496,(R Z4839 u72 72),Z7739,Z1496⟩,⟨(R u49 Z2519 49),(R (R Z5581 u26 26) u120 120),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3235 63),Z6134,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4360 u87 87) u120 120),(R Z7012 u110 110),(R Z720 u110 110)⟩,⟨Z1787,(R (R Z4963 u87 87) u120 120),Z1787,Z1787⟩,⟨(R Z2673 u20 20),(R (R Z5717 u38 38) u96 96),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3418,Z6426,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z6484,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R Z4408 u26 26),Z7079,(R u79 Z748 79)⟩,⟨(R u40 Z1825 40),Z4992,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2738 113),(R Z5752 u96 96),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3704,(R Z6614 u110 110),(R Z189 u72 72)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4579 u120 120),Z7354,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2037 40),Z5134,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z5857 u120 120),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3878,Z6778,(R u1 Z426 1)⟩,⟨Z1366,(R Z4750 u72 72),Z7646,Z1366⟩,⟨(R u108 Z2293 108),(R (R Z5503 u87 87) u120 120),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u63 Z3126 63),Z6042,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4112 u120 120),Z6895,(R u108 Z609 108)⟩,⟨Z1545,(R Z4866 u72 72),Z7794,Z1545⟩,⟨(R u49 Z2543 49),Z5616,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3263 127),Z6236,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3559,(R Z6520 u110 110),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z766 15),Z4456,Z7116,(R u15 Z766 15)⟩,⟨(R Z1867 u104 104),(R Z5018 u120 120),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u86 Z2789 86),(R Z5776 u120 120),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3749,Z6667,(R u65 Z237 65)⟩,⟨Z1248,Z4634,Z7433,Z1248⟩,⟨(R Z2107 u42 42),(R Z5159 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3009,Z5915,Z3009,Z3009⟩⟩,⟨⟨Z486,(R Z3978 u72 72),Z6819,Z486⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z4803 u72 72) u87 87),(R Z7682 u110 110),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2351,(R Z5531 u26 26),Z2351,Z2351⟩,⟨Z3177,Z6079,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4158,Z6960,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4890 u72 72),Z7842,(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z5652,Z2594,Z2594⟩,⟨Z3317,Z6286,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R Z6555 u110 110),(R u1 Z92 1)⟩,⟨Z934,Z4498,Z7139,Z934⟩,⟨Z1918,Z5043,Z1918,Z1918⟩,⟨(R u40 Z2862 40),(R (R Z5793 u38 38) u120 120),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u86 Z290 86),Z3795,Z6703,(R u86 Z290 86)⟩,⟨Z1282,Z4696,Z7488,Z1282⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5187 u120 120),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3051 127),Z5982,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4026 u72 72),Z6839,(R u15 Z518 15)⟩,⟨Z1467,(R (R (R Z4823 u26 26) u72 72) u120 120),(R Z7719 u110 110),Z1467⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5553 u26 26) u38 38),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3212,Z6110,Z3212,Z3212⟩⟩,⟨⟨Z691,(R (R Z4326 u87 87) u96 96),Z6989,Z691⟩,⟨(R u106 Z1753 106),(R Z4910 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2636 113),(R Z5684 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,Z6339,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z6580,Z139⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4540 u96 96),Z7170,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u40 Z1978 40),(R (R Z5104 u26 26) u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2932 49),Z5824,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3847,Z6730,(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1336 u82 82),(R Z4728 u120 120),Z7622,(R Z1336 u82 82)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5465 u87 87),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3095 u44 44),(R Z6015 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z565,Z4072,Z6862,Z565⟩,⟨Z1503,(R (R Z4846 u72 72) u120 120),Z7756,Z1503⟩,⟨(R u113 Z2526 113),(R (R Z5585 u26 26) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),Z6140,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4370 u26 26),Z7025,(R u15 Z726 15)⟩,⟨Z1797,(R (R Z4970 u26 26) u38 38),Z1797,Z1797⟩,⟨(R u84 Z2689 84),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3437,Z6440,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,Z6454,(R u1 Z7 1)⟩,⟨(R u15 Z731 15),(R Z4376 u26 26),Z7034,(R u15 Z731 15)⟩,⟨Z1811,(R (R Z4976 u26 26) u120 120),Z1811,Z1811⟩,⟨(R u49 Z2705 49),(R (R Z5729 u96 96) u120 120),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z159,Z3668,Z6591,Z159⟩,⟨Z1037,(R Z4550 u96 96),Z7321,Z1037⟩,⟨Z2015,(R Z5111 u26 26),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R Z5829 u120 120),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3860,Z6738,(R u40 Z366 40)⟩,⟨Z1343,(R Z4738 u72 72),Z7632,Z1343⟩,⟨(R u108 Z2275 108),(R Z5472 u87 87),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3105 108),Z6022,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z579,Z4084,(R Z6878 u110 110),Z579⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z4853 u72 72) u96 96),Z7766,(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),Z5597,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),(R Z6155 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z6491,(R u65 Z29 65)⟩,⟨(R u79 Z753 79),(R Z4420 u26 26),(R Z7103 u110 110),(R u79 Z753 79)⟩,⟨(R u40 Z1837 40),(R (R Z5003 u38 38) u96 96),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2750,(R (R Z5758 u38 38) u120 120),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z3722,Z6620,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4592 u38 38),Z7368,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 Z2048 40),(R Z5144 u96 96),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z2994 106),Z5865,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R Z6789 u110 110),(R u65 Z449 65)⟩,⟨Z1388,(R Z4758 u72 72),(R Z7656 u110 110),Z1388⟩,⟨Z2303,(R Z5509 u26 26),Z2303,Z2303⟩,⟨(R u63 Z3140 63),Z6056,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4134 u26 26),Z6921,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4872 u38 38) u72 72),Z7807,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5622 u38 38) u120 120),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3268 63),Z6251,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,Z6532,(R u65 Z62 65)⟩,⟨(R u79 Z791 79),Z4468,Z7122,(R u79 Z791 79)⟩,⟨(R Z1894 u38 38),(R Z5024 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2800 u120 120),Z5781,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z249,Z3762,(R Z6690 u110 110),Z249⟩,⟨(R (R Z1260 u17 17) u26 26),Z4648,(R Z7449 u110 110),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u106 Z2115 106),(R Z5164 u38 38),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3019 63),Z5955,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z496,(R (R Z3996 u26 26) u72 72),Z6826,Z496⟩,⟨(R u84 Z1429 84),(R (R Z4811 u72 72) u87 87),Z7687,(R u84 Z1429 84)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R (R Z5539 u26 26) u96 96) u120 120),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3190,(R Z6088 u110 110),Z3190,Z3190⟩⟩,⟨⟨Z677,Z4174,Z6972,Z677⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4895 u72 72) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2606 49),(R Z5661 u96 96),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3323,Z6292,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z6561,(R u1 Z104 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4514 u96 96),Z7146,(R (R Z941 u17 17) u20 20)⟩,⟨Z1956,Z5050,Z1956,Z1956⟩,⟨(R u40 Z2876 40),(R Z5805 u38 38),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z300,Z3811,Z6710,Z300⟩,⟨Z1315,Z4706,Z7585,Z1315⟩,⟨Z2203,Z5192,Z2203,Z2203⟩,⟨(R u127 Z3063 127),Z5990,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4036 u72 72),Z6847,(R u15 Z530 15)⟩,⟨Z1479,(R (R Z4829 u38 38) u72 72),(R Z7729 u110 110),Z1479⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5562 u26 26),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R Z3224 u110 110),Z6124,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z702,(R Z4340 u87 87),(R Z6997 u110 110),Z702⟩,⟨Z1765,Z4916,Z1765,Z1765⟩,⟨Z2658,(R (R Z5708 u38 38) u96 96),Z2658,Z2658⟩,⟨Z3378,Z6346,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3467,Z6462,(R u1 Z16 1)⟩,⟨(R u15 Z741 15),(R Z4384 u26 26),Z7057,(R u15 Z741 15)⟩,⟨Z1815,(R Z4982 u38 38),Z1815,Z1815⟩,⟨(R u49 Z2713 49),(R Z5743 u96 96),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3691,Z6596,(R Z166 u20 20)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4558,Z7342,(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),(R Z5116 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z5834,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3864,(R Z6744 u110 110),(R u1 Z408 1)⟩,⟨Z1350,(R (R Z4742 u38 38) u72 72),Z7637,Z1350⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5479 u38 38) u87 87),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3112,Z6027,Z3112,Z3112⟩⟩,⟨⟨Z593,Z4098,Z6882,Z593⟩,⟨Z1532,(R (R Z4858 u72 72) u96 96),Z7773,Z1532⟩,⟨(R u113 Z2535 113),(R Z5604 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3255 127),Z6160,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z6496,(R u65 Z34 65)⟩,⟨(R u15 Z759 15),Z4430,Z7107,(R u15 Z759 15)⟩,⟨(R u108 Z1852 108),(R (R Z5009 u96 96) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2775 u22 22),Z5763,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3737,(R Z6658 u110 110),(R u1 Z212 1)⟩,⟨Z1141,(R Z4606 u38 38),Z7397,Z1141⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5149,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R u106 Z3001 106),(R Z5869 u120 120),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z470,(R Z3895 u72 72),Z6807,Z470⟩,⟨Z1393,(R Z4763 u72 72),Z7661,Z1393⟩,⟨Z2319,(R Z5519 u26 26),Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6064,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4142,Z6935,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4877 u72 72),Z7816,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),(R Z5629 u120 120),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3272 63),Z6260,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z6538,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4476,Z7127,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1900,(R Z5028 u38 38),Z1900,Z1900⟩,⟨(R u63 Z2820 63),Z5785,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3767,(R Z6694 u110 110),(R (R Z270 u22 22) u38 38)⟩,⟨Z1267,(R Z4682 u120 120),(R Z7475 u110 110),Z1267⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5169 u120 120),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3030 63),Z5959,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4004 u72 72),Z6830,(R u106 Z500 106)⟩,⟨(R Z1443 u96 96),(R (R (R Z4815 u26 26) u72 72) u96 96),Z7694,(R Z1443 u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5543 u26 26),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,Z6094,Z3196,Z3196⟩⟩,⟨⟨Z683,Z4184,Z6979,Z683⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z4900 u72 72),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2622 113),(R Z5669 u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,Z6312,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z6566,(R u65 Z117 65)⟩,⟨(R Z969 u87 87),(R (R Z4520 u38 38) u96 96),(R Z7159 u110 110),(R Z969 u87 87)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5054 u120 120),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u49 Z2917 49),(R Z5810 u38 38),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3817,Z6719,(R u15 Z314 15)⟩,⟨Z1321,Z4714,(R Z7593 u110 110),Z1321⟩,⟨(R Z2212 u44 44),(R (R (R Z5428 u26 26) u87 87) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3075,Z5995,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z544 79),(R Z4044 u72 72),Z6853,(R u79 Z544 79)⟩,⟨Z1492,(R Z4836 u72 72),Z7733,Z1492⟩,⟨(R u49 Z2514 49),(R Z5577 u26 26),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3228 u110 110),Z6130,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z714,(R Z4355 u87 87),(R Z7005 u110 110),Z714⟩,⟨Z1783,Z4920,Z1783,Z1783⟩,⟨(R Z2670 u20 20),(R (R Z5714 u96 96) u120 120),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3413,Z6412,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z6478 u110 110),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R Z4402 u26 26),Z7071,(R u79 Z745 79)⟩,⟨Z1821,(R Z4988 u120 120),Z1821,Z1821⟩,⟨(R u113 Z2727 113),(R Z5749 u96 96),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3697,Z6605,(R u84 Z181 84)⟩,⟨(R Z1075 u87 87),Z4574,(R Z7349 u110 110),(R Z1075 u87 87)⟩,⟨Z2029,Z5125,Z2029,Z2029⟩,⟨Z2976,(R Z5854 u120 120),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z420 1),Z3874,Z6767,(R u1 Z420 1)⟩,⟨Z1357,(R Z4747 u72 72),Z7642,Z1357⟩,⟨(R u108 Z2285 108),(R (R Z5496 u87 87) u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3119,Z6032,Z3119,Z3119⟩⟩,⟨⟨(R u108 Z604 108),Z4106,Z6890,(R u108 Z604 108)⟩,⟨Z1536,(R Z4863 u72 72),(R Z7791 u110 110),Z1536⟩,⟨(R u113 Z2540 113),Z5613,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3259 127),Z6166,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3553,(R Z6517 u110 110),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z763 15),Z4450,Z7112,(R u15 Z763 15)⟩,⟨(R u108 Z1859 108),Z5015,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5767,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3745,Z6663,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R Z4618 u38 38),Z7423,(R Z1154 u24 24)⟩,⟨Z2095,Z5155,Z2095,Z2095⟩,⟨Z3006,Z5890,Z3006,Z3006⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3959,Z6816,(R (R Z483 u26 26) u42 42)⟩,⟨Z1404,(R Z4767 u72 72),Z7675,Z1404⟩,⟨(R Z2344 u110 110),(R (R Z5523 u26 26) u38 38),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3165 127),Z6070,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4150,Z6943,(R u79 Z656 79)⟩,⟨Z1629,(R Z4881 u72 72),(R Z7839 u110 110),Z1629⟩,⟨(R u113 Z2573 113),(R Z5647 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3293 127),(R Z6278 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3602,Z6547,(R u1 Z89 1)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z4492,Z7135,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z1907,Z5034,Z1907,Z1907⟩,⟨(R u127 Z2849 127),(R Z5790 u38 38),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3774,(R Z6699 u110 110),(R u86 Z281 86)⟩,⟨Z1274,Z4690,(R Z7484 u110 110),Z1274⟩,⟨(R u106 Z2171 106),Z5182,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3037 63),Z5978,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4012 u72 72),Z6836,(R u106 Z505 106)⟩,⟨Z1455,(R (R Z4820 u26 26) u72 72),Z7704,Z1455⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5548 u26 26) u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3201,Z6100,Z3201,Z3201⟩⟩,⟨⟨Z688,(R (R Z4316 u26 26) u87 87),Z6984,Z688⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z4907 u26 26),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2633 113),(R Z5678 u38 38),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3351,(R Z6334 u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,Z6572,(R u65 Z128 65)⟩,⟨(R u84 Z1004 84),(R Z4534 u96 96),(R Z7167 u110 110),(R u84 Z1004 84)⟩,⟨(R Z1975 u110 110),(R Z5098 u87 87),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u49 Z2927 49),(R (R Z5814 u38 38) u120 120),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3832,(R Z6727 u110 110),(R u15 Z320 15)⟩,⟨Z1330,(R Z4722 u120 120),Z7603,Z1330⟩,⟨(R u108 Z2224 108),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3092 u44 44),Z6007,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4062 u87 87),(R Z6859 u110 110),(R u79 Z556 79)⟩,⟨Z1497,(R (R Z4840 u38 38) u72 72),Z7740,Z1497⟩,⟨(R u49 Z2521 49),(R Z5582 u26 26),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3238 63),Z6136,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4362 u87 87),Z7015,(R Z721 u110 110)⟩,⟨Z1788,(R Z4966 u26 26),Z1788,Z1788⟩,⟨(R u84 Z2682 84),(R (R Z5719 u38 38) u96 96),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3420,Z6428,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z6486,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R (R Z4410 u26 26) u120 120),Z7080,(R u79 Z749 79)⟩,⟨Z1828,(R Z4993 u38 38),Z1828,Z1828⟩,⟨(R u113 Z2739 113),(R Z5753 u38 38),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z194,Z3706,(R Z6615 u110 110),Z194⟩,⟨(R u86 Z1110 86),(R Z4580 u120 120),(R Z7358 u110 110),(R u86 Z1110 86)⟩,⟨(R u40 Z2038 40),(R Z5135 u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2989 u26 26) u42 42),Z5858,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,Z6781,(R u65 Z434 65)⟩,⟨Z1369,(R (R Z4753 u72 72) u87 87),(R Z7648 u110 110),Z1369⟩,⟨Z2295,(R Z5504 u87 87),Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6043,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4116,(R Z6897 u110 110),(R u108 Z611 108)⟩,⟨(R u86 Z1546 86),(R Z4867 u72 72),Z7795,(R u86 Z1546 86)⟩,⟨(R u49 Z2544 49),(R Z5617 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3264,Z6242,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,Z6522,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R Z4458 u120 120),Z7117,(R u15 Z767 15)⟩,⟨Z1871,Z5019,Z1871,Z1871⟩,⟨Z2796,Z5777,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z238 65),Z3756,Z6668,(R u65 Z238 65)⟩,⟨Z1254,Z4636,Z7434,Z1254⟩,⟨(R Z2108 u42 42),(R Z5160 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3010 106),Z5918,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z488,(R Z3980 u72 72),Z6820,Z488⟩,⟨(R u84 Z1422 84),(R (R (R Z4804 u38 38) u72 72) u87 87),(R Z7683 u110 110),(R u84 Z1422 84)⟩,⟨Z2352,(R (R Z5532 u26 26) u96 96),Z2352,Z2352⟩,⟨Z3182,Z6080,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z4160,(R Z6967 u110 110),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4891 u72 72) u120 120),(R Z7849 u110 110),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),(R Z5653 u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,Z6287,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R Z6556 u110 110),(R u1 Z100 1)⟩,⟨Z935,(R Z4502 u120 120),(R Z7141 u110 110),Z935⟩,⟨Z1919,Z5046,Z1919,Z1919⟩,⟨(R u40 Z2865 40),(R Z5794 u38 38),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z291,Z3797,Z6704,Z291⟩,⟨Z1283,(R Z4698 u120 120),Z7567,Z1283⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5188,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3056 127),Z5984,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4028 u72 72),Z6840,(R u15 Z519 15)⟩,⟨Z1469,(R (R Z4824 u26 26) u72 72),Z7721,Z1469⟩,⟨Z2454,(R (R Z5554 u26 26) u38 38),Z2454,Z2454⟩,⟨Z3214,Z6112,Z3214,Z3214⟩⟩,⟨⟨Z692,(R (R Z4328 u87 87) u96 96),Z6991,Z692⟩,⟨(R u106 Z1755 106),Z4911,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2645,Z5693,Z2645,Z2645⟩,⟨Z3359,Z6340,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3661,(R Z6586 u110 110),Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4542 u96 96) u120 120),Z7171,(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u40 Z1980 40),(R Z5105 u26 26),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2940 113),(R Z5825 u120 120),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z3848,Z6733,Z354⟩,⟨(R Z1338 u82 82),Z4732,(R Z7627 u110 110),(R Z1338 u82 82)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5467 u87 87),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R Z3096 u44 44),(R Z6016 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z567,Z4074,(R Z6870 u110 110),Z567⟩,⟨Z1504,(R Z4848 u72 72),Z7757,Z1504⟩,⟨(R u113 Z2527 113),(R Z5587 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3247 63),Z6146,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4371 u26 26),Z7026,(R u15 Z727 15)⟩,⟨Z1798,(R Z4971 u26 26),Z1798,Z1798⟩,⟨(R u84 Z2693 84),(R (R Z5723 u38 38) u96 96),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3439,Z6444,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36271 ok36271)
