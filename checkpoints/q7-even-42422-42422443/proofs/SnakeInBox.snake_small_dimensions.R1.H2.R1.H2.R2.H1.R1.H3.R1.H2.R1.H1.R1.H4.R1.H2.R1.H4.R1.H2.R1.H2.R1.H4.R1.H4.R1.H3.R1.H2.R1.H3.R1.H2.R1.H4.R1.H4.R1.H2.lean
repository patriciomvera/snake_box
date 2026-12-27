import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s25949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877532305375248) (lf 972886383511781432) (lf 57349)) (node (lf 1035927981061849222) (lf 83571205439512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038389123694614) (lf 1004418174752014344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775456441) (lf 972878683709046792) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812045835) (lf 10939269160) (lf 1044956074325377116) (lf 1812045835)) (node (lf 65424633159703) (lf 1116992771199516700) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832845004) (lf 105015708942372) (lf 14832845004) (lf 14832845004)) (node (lf 8657969217) (lf 118760409694220) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182728842672787832836) (lf 131948912074816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12027736550504854511682) (lf 113258019799080) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986798631) (lf 118759604346936) (lf 7986798631) (lf 7986798631)) (node (lf 3309867) (lf 9002956945263654748180) (lf 3309867) (lf 3309867))) (node (node (lf 10478164982626875817996) (lf 918813493921284112) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14832738501) (lf 113258019799104) (lf 14832738501) (lf 14832738501)) (node (lf 1657395039200723048) (lf 14496399455) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162467) (lf 882796790993469478) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1597579) (lf 89620398735384) (lf 1098979471933669432) (lf 1597579)) (node (lf 10920940896786378424328) (lf 7527091320773662916632) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 136903762043033) (lf 105014500835340) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056315) (lf 8117513223126915891208) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 95668450885678) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 1117004865827602460) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305049) (lf 127556167467044) (lf 15101305049) (lf 15101305049)) (node (lf 3350935) (lf 127557845188620) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 1080976071694614604) (lf 14429642899) (lf 14429642899)) (node (lf 1613961) (lf 8265060175009817395246) (lf 1613961) (lf 1613961)) (node (lf 108807751488355205487820840) (lf 990899676537126980) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522875) (lf 118758396182564) (lf 3522875) (lf 3522875))) (node (node (lf 1269903) (lf 783705503892357136) (lf 1269903) (lf 1269903)) (node (lf 16174932173) (lf 8265069198701746569292) (lf 16174932173) (lf 16174932173)) (node (lf 16846332147) (lf 134155384815724) (lf 16846332147) (lf 16846332147)) (node (lf 3408241) (lf 8560172046994641551398) (lf 3408241) (lf 3408241)))) (node (node (node (lf 107762072748165) (lf 13086556188) (lf 8560235113882099269700) (lf 107762072748165)) (node (lf 1433745) (lf 83571205734424) (lf 1433745) (lf 1433745)) (node (lf 138003542139035) (lf 120959097602060) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227553884) (lf 118757188075532) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10035172900632860393480) (lf 963877534855512118) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 32439015923739) (lf 95661806960680) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 118760074952742) (lf 1990885) (lf 1990885)) (node (lf 3293461) (lf 1044916484390027284) (lf 3293461) (lf 3293461))) (node (node (lf 101715094462601) (lf 1117010366271782998) (lf 101715094462601) (lf 101715094462601)) (node (lf 99740291233317385788735498) (lf 8265060179407863906358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 122610043633734) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 891813885987192868) (lf 3227975) (lf 3227975))) (node (node (lf 4362346513) (lf 981863889644290064) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 1117005965608026190) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 8559955857719852957704) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3219847) (lf 990899676335603754) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 117658683621404) (lf 990900776921169990) (lf 1122313)) (node (lf 1515699) (lf 95660598951964) (lf 1515699) (lf 1515699)) (node (lf 68725718605901) (lf 909808494965243924) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105535) (lf 882796790993436684) (lf 2105535) (lf 2105535))) (node (node (lf 10134659219) (lf 112161125400640) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 136347495383080) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 134153237332010) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 9002839851673342902292) (lf 3490079) (lf 3490079))) (node (node (lf 1269787) (lf 136352529088632) (lf 1269787) (lf 1269787)) (node (lf 59928551710789) (lf 1008919572671742010) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960527) (lf 118761350226002) (lf 7449960527) (lf 7449960527)) (node (lf 3408215) (lf 1044946171204288548) (lf 3408215) (lf 3408215))) (node (node (lf 10773348921001831055364) (lf 8265123208911926280208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7852499027) (lf 74773166325768) (lf 7852499027) (lf 7852499027)) (node (lf 16577880247) (lf 6789149491433807593480) (lf 16577880247) (lf 16577880247)) (node (lf 878285499884830736) (lf 972888582132416562) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971122617221136) (lf 972892980581646392) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 83567179005976) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804116164807) (lf 990866691188293640) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238745) (lf 7305793433487435923464) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5033517067) (lf 112163272884264) (lf 1099005866923688040) (lf 5033517067)) (node (lf 101717107859607) (lf 113254932676636) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 108864469516324) (lf 778327) (lf 778327)) (node (lf 141303889133792) (lf 1098986069003108364) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 1237015) (lf 136347495456832) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768159698950) (lf 1117015860944044072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1044940129259290680) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1098997066267262996) (lf 3506479) (lf 3506479))) (node (node (lf 270359) (lf 1080943082922541072) (lf 270359) (lf 270359)) (node (lf 43435743043599) (lf 117656066375744) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974505) (lf 1044957723861254236) (lf 1974505) (lf 1974505)) (node (lf 3309923) (lf 6789203551122010554406) (lf 3309923) (lf 3309923)))) (node (node (node (lf 872488965) (lf 927831143637172248) (lf 8117459212916736180292) (lf 872488965)) (node (lf 10994736874783047434250) (lf 819738703387082776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16711884953) (lf 101161445556236) (lf 16711884953) (lf 16711884953)) (node (lf 8389615675) (lf 118756383490056) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301739535) (lf 1008913530592428078) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136281) (lf 1080977167783411740) (lf 66524279136281) (lf 66524279136281)) (node (lf 141302345474209) (lf 105014500868134) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326217) (lf 120953527566348) (lf 3326217) (lf 3326217))) (node (node (lf 7896026202252887867526) (lf 112161125793868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1777801) (lf 9150593962542034059310) (lf 1777801) (lf 1777801)) (node (lf 13282196226605860028456) (lf 1044957722250641476) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440961) (lf 1098969576328445988) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 9150368766067990708240) (lf 1564823) (lf 1564823)) (node (lf 1695889) (lf 8265123241897275113548) (lf 1695889) (lf 1695889)) (node (lf 16577880243) (lf 828737101985054728) (lf 16577880243) (lf 16577880243)) (node (lf 3506545) (lf 1098997067475222566) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2617319431) (lf 100066497314844) (lf 118760410021956) (lf 2617319431)) (node (lf 16107552912) (lf 9150503878454858579992) (lf 16107552912) (lf 16107552912)) (node (lf 138003407790235) (lf 127550328922124) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 91262015537164) (lf 1056863) (lf 1056863))) (node (node (lf 1224996691971768328) (lf 1080971125167358006) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 94905178124557991190806554) (lf 100059450884136) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990887) (lf 1044940128051331110) (lf 1990887) (lf 1990887)) (node (lf 3473689) (lf 7231871355800711905300) (lf 3473689) (lf 3473689))) (node (node (lf 101715094446217) (lf 119859854671962) (lf 101715094446217) (lf 101715094446217)) (node (lf 129206375243915) (lf 8855401025763917086774) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722712141) (lf 108864469827654) (lf 62129722712141) (lf 62129722712141)) (node (lf 3244363) (lf 1044936275599491108) (lf 3244363) (lf 3244363))) (node (node (lf 15100813465) (lf 79173159223312) (lf 15100813465) (lf 15100813465)) (node (lf 7718264915) (lf 1117015861212676192) (lf 7718264915) (lf 7718264915)) (node (lf 2023543) (lf 74769609555976) (lf 2023543) (lf 2023543)) (node (lf 3506557) (lf 134154915053610) (lf 3506557) (lf 3506557)))) (node (node (node (lf 22541129293829) (lf 131954482479132) (lf 1098997069891141706) (lf 22541129293829)) (node (lf 2007219) (lf 112155286634524) (lf 2007219) (lf 2007219)) (node (lf 8389402717) (lf 990873288258060308) (lf 8389402717) (lf 8389402717)) (node (lf 2023647) (lf 107756703268876) (lf 2023647) (lf 2023647))) (node (node (lf 14161207443) (lf 113260637044800) (lf 14161207443) (lf 14161207443)) (node (lf 680003) (lf 131948912050216) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1004410480989077554) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 972885281584218132) (lf 3227941) (lf 3227941))) (node (node (lf 6107144219) (lf 684626312090026000) (lf 6107144219) (lf 6107144219)) (node (lf 59928551710733) (lf 927853678659469376) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 1044950569250971730) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 1098993765584617508) (lf 3359067) (lf 3359067))) (node (node (lf 56628540153895) (lf 1008885489690476560) (lf 56628540153895) (lf 56628540153895)) (node (lf 7852417045) (lf 860285394489851912) (lf 7852417045) (lf 7852417045)) (node (lf 9150697582724241866934) (lf 8560036922513145774088) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 783715955024183312) (lf 1044953872751984690) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1335429) (lf 89620398538776) (lf 1044953873154637880) (lf 1335429)) (node (lf 31338833158153) (lf 1080947480969150488) (lf 31338833158153) (lf 31338833158153)) (node (lf 9076798002144061571222) (lf 105012488142856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 8117450172732132589576) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15944059559947) (lf 123158389325864) (lf 1098999263142969436) (lf 15944059559947)) (node (lf 135801968320663) (lf 131948912050204) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 115461539381284) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 108858899480588) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 8322048064) (lf 5838675991) (lf 5838675991)) (node (lf 1630405) (lf 136347764326440) (lf 1630405) (lf 1630405)) (node (lf 15503777959) (lf 891820484734795844) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 9003056024455457079316) (lf 3277107) (lf 3277107))) (node (node (lf 188431) (lf 819734300642836496) (lf 188431) (lf 188431)) (node (lf 100949364644899552838074382) (lf 1080987063388209216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255348851) (lf 1099000919389798492) (lf 8255348851) (lf 8255348851)) (node (lf 3228009) (lf 7305739406784581795878) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409392645) (lf 1008895936929988632) (lf 7748542345840383574084) (lf 1409392645)) (node (lf 61026049810471) (lf 1116976278525132824) (lf 61026049810471) (lf 61026049810471)) (node (lf 104575551798932480008470554) (lf 108858027065356) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 9003001974662858768392) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 1116999921649516590) (lf 11745222791) (lf 11745222791)) (node (lf 66524279021593) (lf 1008926169741606940) (lf 66524279021593) (lf 66524279021593)) (node (lf 876645) (lf 882810541465698342) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 134148204101644) (lf 3326221) (lf 3326221))) (node (node (lf 84626873552489231146975240) (lf 1008919579315667022) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 50033081294923) (lf 918834384642506806) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 1098986074036666436) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3547567) (lf 127550328487972) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 8264961079325340647440) (lf 1318945) (lf 1318945)) (node (lf 1974477) (lf 1008918475039309900) (lf 1974477) (lf 1974477)) (node (lf 9224480056519836713138) (lf 990866690986311688) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375481) (lf 9003056034351061729318) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9597689991) (lf 4496818204) (lf 9003002007648207601732) (lf 9597689991)) (node (lf 63225610002451) (lf 8265123213309972791320) (lf 63225610002451) (lf 63225610002451)) (node (lf 9224371956382669815962) (lf 134148203995148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 111055640756236) (lf 974959) (lf 974959))) (node (node (lf 1319057) (lf 13086752826) (lf 1319057) (lf 1319057)) (node (lf 516151) (lf 1008906378532012072) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1099000915765919782) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 9002758786880050085908) (lf 3391773) (lf 3391773))) (node (node (lf 119309428072601) (lf 1117015865977405536) (lf 119309428072601) (lf 119309428072601)) (node (lf 129207314768011) (lf 113254932676666) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314408036) (lf 1098987168514957382) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490125) (lf 945863679390810148) (lf 3490125) (lf 3490125))) (node (node (lf 319523) (lf 8855355968876922372112) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 14497079391) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896983) (lf 891787497707962376) (lf 7986896983) (lf 7986896983)) (node (lf 3408255) (lf 7453367409167124955186) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740061028098951421958) (lf 8322048028) (lf 1098989367538319434) (lf 9740061028098951421958)) (node (lf 16443187349) (lf 136347495235612) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057693) (lf 1044957719029415956) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 909828284765110284) (lf 8658067577) (lf 8658067577))) (node (node (lf 7748434236364146507923) (lf 117660831105088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1728707) (lf 1008918473160097832) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1004423675128807474) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 9002893894868871446548) (lf 3162407) (lf 3162407))) (node (node (lf 14698111123) (lf 8855121781696298680336) (lf 14698111123) (lf 14698111123)) (node (lf 59929625468941) (lf 1080976068271767616) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040714415) (lf 1099000918718709842) (lf 16040714415) (lf 16040714415)) (node (lf 3318163) (lf 134154915053604) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952419553314) (lf 783709901133414424) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7852302357) (lf 882780300131205128) (lf 7852302357) (lf 7852302357)) (node (lf 70926621024313) (lf 945830694041763848) (lf 70926621024313) (lf 70926621024313)) (node (lf 878301992559493136) (lf 7305793459875714990136) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1335431) (lf 819744752580083736) (lf 990893080339775544) (lf 1335431)) (node (lf 10920724715757726105608) (lf 7600842268271616311320) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 136904298930391) (lf 105013292728332) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812229816) (lf 891787500258377736) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 42333143965709) (lf 8322048040) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 963882476215304220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348640) (lf 14967046180) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3285391) (lf 111057922768908) (lf 3285391) (lf 3285391))) (node (node (lf 10268893319) (lf 963882483530252364) (lf 10268893319) (lf 10268893319)) (node (lf 1630345) (lf 1008901980485582894) (lf 1630345) (lf 1630345)) (node (lf 66528037642341) (lf 1004418178778546244) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 828753594659684388) (lf 3277113) (lf 3277113))) (node (node (lf 1319055) (lf 1008885487810969616) (lf 1319055) (lf 1319055)) (node (lf 16040714439) (lf 131949717749824) (lf 16040714439) (lf 16040714439)) (node (lf 8255332435) (lf 1099005860212703327) (lf 8255332435) (lf 8255332435)) (node (lf 3244397) (lf 828753598149492774) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630683653) (lf 89620399226904) (lf 909834884116725828) (lf 4630683653)) (node (lf 16040452263) (lf 981868287690801176) (lf 16040452263) (lf 16040452263)) (node (lf 138003542139091) (lf 115455096930316) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 747678904554258444) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1187857) (lf 107214598045750) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 123153624596508) (lf 16711622839) (lf 16711622839)) (node (lf 942115) (lf 1004411579695415334) (lf 942115) (lf 942115)) (node (lf 3457297) (lf 882786895388770324) (lf 3457297) (lf 3457297))) (node (node (lf 10330428900450345598984) (lf 113260637421646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 99740291233317385855918146) (lf 1116992771199598646) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 945864779774967878) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 118759201587236) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 918813493921529872) (lf 6509830173) (lf 6509830173)) (node (lf 1974497) (lf 8265123242996786741326) (lf 1974497) (lf 1974497)) (node (lf 8389566579) (lf 666607514460258312) (lf 8389566579) (lf 8389566579)) (node (lf 3473785) (lf 882806686598234154) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13355835527) (lf 112155286855708) (lf 909835983628353606) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 1008889887736987672) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057755) (lf 882810540257738772) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 7248052236) (lf 2105595) (lf 2105595))) (node (node (lf 5570207763) (lf 136352529055802) (lf 5570207763) (lf 5570207763)) (node (lf 1441187619047669792) (lf 4295442472) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8929278100447367282850) (lf 122608834625578) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 7748461254658811691028) (lf 3522845) (lf 3522845))) (node (node (lf 7969822190145161576596) (lf 1117024662070427760) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8634058123378647646346) (lf 136347495432250) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211051) (lf 990902975072010314) (lf 7584211051) (lf 7584211051)) (node (lf 3490127) (lf 107759387836452) (lf 3490127) (lf 3490127))) (node (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 1089988771729391762) (lf 74773166129160) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 1044909887320260616) (lf 16712130803) (lf 16712130803)) (node (lf 100066497421366) (lf 8560172053591711318066) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 10268778629) (lf 107214597963816) (lf 8560280157574954451026) (lf 10268778629)) (node (lf 31339772796967) (lf 1116988373152940060) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718491165) (lf 105014500835364) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034801) (lf 101162317971468) (lf 8658034801) (lf 8658034801))) (node (node (lf 1946329107) (lf 123151745310784) (lf 1946329107) (lf 1946329107)) (node (lf 13758931077) (lf 963883575726948392) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 882810542673657912) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 909808495837659156) (lf 3424553) (lf 3424553))) (node (node (lf 18143888187405) (lf 783705503086903312) (lf 18143888187405) (lf 18143888187405)) (node (lf 12249124504285601103884) (lf 981897974504865856) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 70926084186217) (lf 127557845901416) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473761) (lf 127550597431332) (lf 3473761) (lf 3473761))) (node (node (lf 127005875364007) (lf 981868287690506264) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104422856248672326) (lf 1004411577682149384) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164280) (lf 1098953083654062088) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 918823943845543952) (lf 8117450199120411656248) (lf 918823943845543952) (lf 918823943845543952)))))) (node (node (node (node (node (lf 155655) (lf 1008895936393117712) (lf 972888582535069752) (lf 155655)) (node (lf 8486322024707295297670) (lf 783709901133512728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311441748167) (lf 118756383383560) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 8117396129536604045320) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2885787659) (lf 4496818216) (lf 120960775454812) (lf 2885787659)) (node (lf 93694038668630720082395158) (lf 131948912001052) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15034196172) (lf 107764957872164) (lf 15034196172) (lf 15034196172)) (node (lf 8657838145) (lf 990899676335603724) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268876947) (lf 131954482479168) (lf 10268876947) (lf 10268876947)) (node (lf 12027664488512300269574) (lf 1008923970718318632) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6912794663) (lf 118760075100216) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 990910675210174484) (lf 3326251) (lf 3326251))) (node (node (lf 10478164980977407000588) (lf 963849490866077712) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 120960038027460) (lf 1008923970718318656) (lf 120960038027460) (lf 120960038027460)) (node (lf 1657395039200706664) (lf 134154915668084) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195235) (lf 118758396215334) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1597587) (lf 107212584779800) (lf 7453376426261984362564) (lf 1597587)) (node (lf 32438747488267) (lf 8264961083723387158552) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711950553) (lf 122606686879756) (lf 16711950553) (lf 16711950553)) (node (lf 8389615731) (lf 9002956938666584981512) (lf 8389615731) (lf 8389615731))) (node (node (lf 1140973579) (lf 107214061174830) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023607) (lf 112158508154908) (lf 66524816023607) (lf 66524816023607)) (node (lf 141302345474265) (lf 12818677796) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178761) (lf 14496399372) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 1080976073842098252) (lf 12282159239) (lf 12282159239)) (node (lf 15638143173) (lf 8265069182209072152622) (lf 15638143173) (lf 15638143173)) (node (lf 13282160193960349040680) (lf 1004423676336767044) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 990883183660941348) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 783705504295010320) (lf 1564827) (lf 1564827)) (node (lf 13893214353) (lf 927853681746493516) (lf 13893214353) (lf 13893214353)) (node (lf 16443662547) (lf 666607512983797768) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 882796793678037030) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1105927) (lf 95660598911004) (lf 9002956971651933814852) (lf 1105927)) (node (lf 1974447) (lf 7600977376260437671960) (lf 1974447) (lf 1974447)) (node (lf 138003407855819) (lf 120952655151116) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 1044916484389896204) (lf 1056891) (lf 1056891))) (node (node (lf 1224988445433233416) (lf 1008906383028650038) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 67623924949035) (lf 918829986595848232) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 122610043371558) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 1098959680723779604) (lf 3375385) (lf 3375385))) (node (node (lf 119309428007063) (lf 117658683932758) (lf 119309428007063) (lf 119309428007063)) (node (lf 120410416455883) (lf 9150503894947532996662) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 990900776048754758) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 945857082320945188) (lf 3293511) (lf 3293511))) (node (node (lf 6509830161) (lf 1008885487811166224) (lf 6509830161) (lf 6509830161)) (node (lf 6107619411) (lf 1008926171620704346) (lf 6107619411) (lf 6107619411)) (node (lf 16712114419) (lf 666607518889443336) (lf 16712114419) (lf 16712114419)) (node (lf 3375485) (lf 1044942872669356074) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13745036271623) (lf 123156241842204) (lf 9003002008747719229510) (lf 13745036271623)) (node (lf 12416606357) (lf 100059182333980) (lf 12416606357) (lf 12416606357)) (node (lf 51133398229021) (lf 1004418175557320724) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 118758396182540) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 112155286855744) (lf 10403094675) (lf 10403094675)) (node (lf 565315) (lf 112155286831144) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 882803388063408178) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 7305793440084505690132) (lf 3522847) (lf 3522847))) (node (node (lf 1946378259) (lf 684626310076760080) (lf 1946378259) (lf 1946378259)) (node (lf 42336231399437) (lf 1080987063388209210) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 118761349439570) (lf 7449927727) (lf 7449927727)) (node (lf 3424599) (lf 111057922768932) (lf 3424599) (lf 3424599))) (node (node (lf 1315106069256880132) (lf 981863891926204432) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 6241804309) (lf 860278797419986952) (lf 6241804309) (lf 6241804309)) (node (lf 16577781975) (lf 7231871349203642138632) (lf 16577781975) (lf 16577781975)) (node (lf 89619861569552) (lf 8560199075189475590194) (lf 89619861569552) (lf 89619861569552))))) (node (node (node (node (lf 1106053) (lf 1116982327450206224) (lf 8117513249515194957880) (lf 1106053)) (node (lf 31338833174537) (lf 918817891967893528) (lf 31338833174537) (lf 31338833174537)) (node (lf 118211661586583) (lf 1004423672310235144) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 7453367386077380771848) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13624270987) (lf 113262784528424) (lf 134154915053676) (lf 13624270987)) (node (lf 135802102669479) (lf 117653516058652) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 108858027065380) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 909835981346619404) (lf 3162371) (lf 3162371))) (node (node (lf 1677910035) (lf 136352529055808) (lf 1677910035) (lf 1677910035)) (node (lf 14430101703) (lf 123153624596520) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 105015709368376) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 8560280123490093989908) (lf 3162419) (lf 3162419))) (node (node (lf 270351) (lf 1116971880478375952) (lf 270351) (lf 270351)) (node (lf 12322848423038629232654) (lf 1080983764853276736) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2105585) (lf 120959097733212) (lf 2105585) (lf 2105585)) (node (lf 3342691) (lf 801732000385220646) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1409359877) (lf 927848735823216664) (lf 8560181070686570725444) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 83567179153432) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1117015867454570648) (lf 107764957872140) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8255332443) (lf 1098997065461956616) (lf 8255332443) (lf 8255332443))) (node (node (lf 5301985295) (lf 1080959579020197934) (lf 5301985295) (lf 5301985295)) (node (lf 35737953443865) (lf 1117005965339246620) (lf 35737953443865) (lf 35737953443865)) (node (lf 17248821465) (lf 860285396503117862) (lf 17248821465) (lf 17248821465)) (node (lf 3178765) (lf 1098999263142838284) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 112163273277516) (lf 1253401) (lf 1253401)) (node (lf 1908873) (lf 1008901982364893230) (lf 1908873) (lf 1908873)) (node (lf 16712016103) (lf 107764958199876) (lf 16712016103) (lf 16712016103)) (node (lf 3473729) (lf 101158828195876) (lf 3473729) (lf 3473729))) (node (node (lf 1826967) (lf 783705508321542160) (lf 1826967) (lf 1826967)) (node (lf 15101190289) (lf 981896877275037772) (lf 15101190289) (lf 15101190289)) (node (lf 16846315731) (lf 882780298318807048) (lf 16846315731) (lf 16846315731)) (node (lf 3539313) (lf 8560280133385698639910) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4764803079) (lf 107214597963804) (lf 1098997069488488516) (lf 4764803079)) (node (lf 1466419) (lf 918817895189413912) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 12818677772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 97859890610188) (lf 1007735) (lf 1007735))) (node (node (lf 9731956873) (lf 1116992774085738550) (lf 9731956873) (lf 9731956873)) (node (lf 1564735) (lf 100059853537320) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 105014501408806) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 7748380189865518874644) (lf 3490073) (lf 3490073))) (node (node (lf 119307280490633) (lf 1080987066810892384) (lf 119307280490633) (lf 119307280490633)) (node (lf 129207314800843) (lf 9150593966940080570422) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 108858899685446) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293515) (lf 101162317971492) (lf 3293515) (lf 3293515))) (node (node (lf 123156108083344) (lf 7600977371862391160848) (lf 123156108083344) (lf 123156108083344)) (node (lf 6107586579) (lf 1117024657305698416) (lf 6107586579) (lf 6107586579)) (node (lf 8121147507) (lf 801715503818375176) (lf 8121147507) (lf 8121147507)) (node (lf 3539325) (lf 1044956066809085994) (lf 3539325) (lf 3539325)))) (node (node (node (lf 22541666230281) (lf 136350381572124) (lf 990902975944425546) (lf 22541666230281)) (node (lf 16443138197) (lf 113254932480028) (lf 16443138197) (lf 16443138197)) (node (lf 6510321693) (lf 1004423673115541524) (lf 6510321693) (lf 6510321693)) (node (lf 2023615) (lf 118759201587212) (lf 2023615) (lf 2023615))) (node (node (lf 12013756563) (lf 113254932701248) (lf 12013756563) (lf 12013756563)) (node (lf 1614019) (lf 136347495432232) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 891817741525762098) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 8117450179329202356244) (lf 3260709) (lf 3260709))) (node (node (lf 3959644179) (lf 684626312492679184) (lf 3959644179) (lf 3959644179)) (node (lf 59929625468997) (lf 963882476215304256) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 1044957723190165586) (lf 16175194287) (lf 16175194287)) (node (lf 3391835) (lf 120960775323684) (lf 3391835) (lf 3391835))) (node (node (lf 30239724199943) (lf 9150666003643397701648) (lf 30239724199943) (lf 30239724199943)) (node (lf 7852499013) (lf 860288693024784392) (lf 7852499013) (lf 7852499013)) (node (lf 2039929) (lf 747672312182259720) (lf 2039929) (lf 2039929)) (node (lf 783705504496336912) (lf 118759202062386) (lf 783705504496336912) (lf 783705504496336912))))) (node (node (node (node (lf 1597573) (lf 107212584583192) (lf 118759604715576) (lf 1597573)) (node (lf 57728185999397) (lf 1116976278524985368) (lf 57728185999397) (lf 57728185999397)) (node (lf 9076798002144061472918) (lf 74774039224328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 8560172030501967134728) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 42332338626571) (lf 131954482479144) (lf 1099005860212736104) (lf 42332338626571)) (node (lf 7010591510958326464662) (lf 136347495432220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 122609640030244) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 118760812396556) (lf 3227907) (lf 3227907))) (node (node (lf 5838659603) (lf 13087244352) (lf 5838659603) (lf 5838659603)) (node (lf 14564253893) (lf 95661807058990) (lf 14564253893) (lf 14564253893)) (node (lf 1908841) (lf 1004411581708681284) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 1098959680724369428) (lf 3359031) (lf 3359031))) (node (node (lf 86441664369572614215221262) (lf 79169132494864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893198023) (lf 1117015860944044096) (lf 13893198023) (lf 13893198023)) (node (lf 7852679251) (lf 127556167499880) (lf 7852679251) (lf 7852679251)) (node (lf 3309929) (lf 7453313359374526644262) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 1008913529116033048) (lf 972888583340376132) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 918817891968090136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 122608834625548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 1044909887589253128) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706439) (lf 95668451377198) (lf 13892706439) (lf 13892706439)) (node (lf 11511056563710617518104) (lf 119855089664028) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 942181) (lf 882796792805621798) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 747678904554389524) (lf 3375377) (lf 3375377))) (node (node (lf 10330320810210796666888) (lf 1080977171206242382) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 58829174317131) (lf 927841584031465526) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 1098986069003329604) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 828760191729549348) (lf 3178821) (lf 3178821))) (node (node (lf 2214830105) (lf 9150404794865009737744) (lf 2214830105) (lf 2214830105)) (node (lf 1679505) (lf 1080976069077368908) (lf 1679505) (lf 1679505)) (node (lf 2007157) (lf 1044909887320064008) (lf 2007157) (lf 2007157)) (node (lf 3408249) (lf 1098969576329019430) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10134560903) (lf 13086752796) (lf 1044942872938086468) (lf 10134560903)) (node (lf 63225878437907) (lf 981868289972715544) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810525) (lf 105013292859412) (lf 1810525) (lf 1810525)) (node (lf 974911) (lf 14495809548) (lf 974911) (lf 974911))) (node (node (lf 1204243) (lf 112163272884282) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 1080963973643681832) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 107764957872170) (lf 1925283) (lf 1925283)) (node (lf 3440925) (lf 118757188255764) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007049) (lf 123156242071648) (lf 119309428007049) (lf 119309428007049)) (node (lf 8634058124478226456770) (lf 117653516058682) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429734148749317144652) (lf 1099000917913403462) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359055) (lf 118760409694244) (lf 3359055) (lf 3359055))) (node (node (lf 352291) (lf 9150503874056812068880) (lf 352291) (lf 352291)) (node (lf 120410953375891) (lf 127556167467103) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798679) (lf 909801896485879816) (lf 7986798679) (lf 7986798679)) (node (lf 3473791) (lf 7748515314347014651954) (lf 3473791) (lf 3473791)))) (node (node (node (lf 9740061028098951421956) (lf 13087244316) (lf 990910679370924114) (lf 9740061028098951421956)) (node (lf 2007189) (lf 8321826844) (lf 2007189) (lf 2007189)) (node (lf 8389369933) (lf 105013293449236) (lf 8389369933) (lf 8389369933)) (node (lf 8658067569) (lf 118759604289548) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 119859854393408) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 1080976068271767592) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1044940128856637490) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 7748524305053594992660) (lf 3211559) (lf 3211559))) (node (node (lf 14698111115) (lf 9150269686876188377104) (lf 14698111115) (lf 14698111115)) (node (lf 12249124504285601153092) (lf 1117004865827602496) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8855513644349823500462) (lf 120960776134748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375457) (lf 1044956066809085988) (lf 3375457) (lf 3375457))) (node (node (lf 88859811084653856798556166) (lf 819738698689249304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531287651155066900) (lf 1004410478170505224) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 13872528070710259515496) (lf 118756382949384) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 89619861864464) (lf 7453367412465659838520) (lf 89619861864464) (lf 89619861864464))))) (node (node (node (node (lf 1597575) (lf 878301993096364056) (lf 9003002001051137835064) (lf 1597575)) (node (lf 10920940896786378440740) (lf 783709906368053272) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 123709622509721) (lf 81370235961356) (lf 123709622509721) (lf 123709622509721)) (node (lf 9187586568371679461560) (lf 972888579313844232) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9887580933094851559428) (lf 13087244328) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 981896874993221660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 120959097602084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 1098989367538040844) (lf 3293443) (lf 3293443))) (node (node (lf 12282175639) (lf 981896882039767116) (lf 12282175639) (lf 12282175639)) (node (lf 14564253833) (lf 1080959575597252654) (lf 14564253833) (lf 14564253833)) (node (lf 62129454227497) (lf 118760409694271) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359035) (lf 882796790993436708) (lf 3359035) (lf 3359035))) (node (node (lf 1564833) (lf 1080943082922639376) (lf 1564833) (lf 1564833)) (node (lf 8781650092016033906830) (lf 136347764326464) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 1099005867393450088) (lf 8255332403) (lf 8255332403)) (node (lf 3309933) (lf 7748515307749944885286) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630814725) (lf 107212585271320) (lf 9002920942854914785348) (lf 4630814725)) (node (lf 16040452239) (lf 1008889885857677336) (lf 16040452239) (lf 16040452239)) (node (lf 121510733439131) (lf 14497079308) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 828743699054886924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9346855575561) (lf 918834390481076278) (lf 9346855575561) (lf 9346855575561)) (node (lf 136901614297241) (lf 1117024657037197340) (lf 136901614297241) (lf 136901614297241)) (node (lf 106994141370981130044981282) (lf 909832139229970470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 945837291111481364) (lf 3490065) (lf 3490065))) (node (node (lf 10330428900450345582600) (lf 113262784905294) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 99739700883462732043010058) (lf 100063880151094) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 1004418178912763974) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 990889780730806308) (lf 3342661) (lf 3342661))) (node (node (lf 2214797329) (lf 918813493921579024) (lf 2214797329) (lf 2214797329)) (node (lf 1843345) (lf 8855446074954330406990) (lf 1843345) (lf 1843345)) (node (lf 8389599349) (lf 7231790284410349322248) (lf 8389599349) (lf 8389599349)) (node (lf 3506553) (lf 118759604289578) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208417415) (lf 112163272884252) (lf 9002956972751445442630) (lf 11208417415)) (node (lf 12282388627) (lf 9150666008041444212760) (lf 12282388627) (lf 12282388627)) (node (lf 53332555816989) (lf 882786897200971796) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 134148203511820) (lf 2105591) (lf 2105591))) (node (node (lf 3422740499) (lf 10939760698) (lf 3422740499) (lf 3422740499)) (node (lf 1441222253865320504) (lf 112155286781992) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1876069) (lf 14497079338) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 972878684514353172) (lf 3359007) (lf 3359007))) (node (node (lf 7969822186296669536392) (lf 131952335093872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8634058124478159274122) (lf 8322023482) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 1004423676739420234) (lf 7584211047) (lf 7584211047)) (node (lf 3539279) (lf 1098986069003108388) (lf 3539279) (lf 3539279))) (node (node (lf 1315073083908046852) (lf 8855364976076177129488) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1089990970752647314) (lf 860268901815189512) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 74774038741000) (lf 16712130791) (lf 16712130791)) (node (lf 10939293760) (lf 7453376416366379712562) (lf 10939293760) (lf 10939293760)))) (node (node (node (lf 10268844169) (lf 10939220008) (lf 990907373990936658) (lf 10268844169)) (node (lf 65424767508531) (lf 95665833492508) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890977997) (lf 122606686879780) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658034785) (lf 1098979471933243404) (lf 8658034785) (lf 8658034785))) (node (node (lf 15944596496389) (lf 123158389325888) (lf 15944596496389) (lf 15944596496389)) (node (lf 15369543813) (lf 1008919572671741992) (lf 15369543813) (lf 15369543813)) (node (lf 7986815079) (lf 882806688410271800) (lf 7986815079) (lf 7986815079)) (node (lf 3162411) (lf 972892978165727252) (lf 3162411) (lf 3162411))) (node (node (lf 51129237020685) (lf 819734300642738192) (lf 51129237020685) (lf 51129237020685)) (node (lf 13758980293) (lf 1008919572671742016) (lf 13758980293) (lf 13758980293)) (node (lf 13577380161132323242088) (lf 127557845188703) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490145) (lf 1099005860212703268) (lf 3490145) (lf 3490145))) (node (node (lf 819750800901554310) (lf 1008889885857382424) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12617996332616565440534) (lf 909832137216704520) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259417144) (lf 7231925392399170682888) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 918841536031588368) (lf 8560172056890246201400) (lf 918841536031588368) (lf 918841536031588368)))))) (node (node (node (node (node (lf 548871) (lf 1008913528579162128) (lf 8117477220718175928376) (lf 548871)) (node (lf 31338833174565) (lf 819738698689347608) (lf 31338833174565) (lf 31338833174565)) (node (lf 135804250415315) (lf 122610043125768) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283625) (lf 8560117987306438590472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5033271307) (lf 13086752808) (lf 1098999269853921372) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 136347495383068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 107758515421220) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 1044942872669356044) (lf 17249018097) (lf 17249018097))) (node (node (lf 10268876933) (lf 136347495432227) (lf 10268876933) (lf 10268876933)) (node (lf 12027736546106338197510) (lf 117656066375720) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 122610043519032) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 1044953870738718740) (lf 3359023) (lf 3359023))) (node (node (lf 10478164982626875768844) (lf 981863889643995152) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1695823) (lf 1080981565829988416) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 134155385634932) (lf 16175194345) (lf 16175194345)) (node (lf 3228003) (lf 1044926379994726438) (lf 3228003) (lf 3228003)))) (node (node (node (lf 7158066364012550996100) (lf 918823944382414872) (lf 7748524331441874059332) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 8855256894083166552088) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101272217) (lf 105015306240012) (lf 15101272217) (lf 15101272217)) (node (lf 8389615723) (lf 990910674404868104) (lf 8389615723) (lf 8389615723))) (node (node (lf 1140973575) (lf 918841538044854318) (lf 1140973575) (lf 1140973575)) (node (lf 31339772715033) (lf 963883575726948380) (lf 31339772715033) (lf 31339772715033)) (node (lf 17248821469) (lf 134153237332004) (lf 17248821469) (lf 17248821469)) (node (lf 3211529) (lf 134154915053580) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 1117004868713644108) (lf 14429642887) (lf 14429642887)) (node (lf 14564237449) (lf 9150512897748741242926) (lf 14564237449) (lf 14564237449)) (node (lf 13282196222757368004648) (lf 1044942878508122180) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375425) (lf 1044926379994693668) (lf 3375425) (lf 3375425))) (node (node (lf 1826971) (lf 7527055287578597376016) (lf 1826971) (lf 1826971)) (node (lf 1843407) (lf 8265105227498765598796) (lf 1843407) (lf 1843407)) (node (lf 16443662515) (lf 74769206706184) (lf 16443662515) (lf 16443662515)) (node (lf 3457393) (lf 8117459196424061763622) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1006706695) (lf 95668450738204) (lf 990910678431400004) (lf 1006706695)) (node (lf 16174669969) (lf 8265060162915189489688) (lf 16174669969) (lf 16174669969)) (node (lf 120410684874907) (lf 122610311200780) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 81371108376588) (lf 1056887) (lf 1056887))) (node (node (lf 1224996691971784716) (lf 1008913531129298998) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11585104751532957909018) (lf 927837185984806952) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876131) (lf 990896932522786854) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 747678904822841364) (lf 3408153) (lf 3408153))) (node (node (lf 88520954912905) (lf 117660831416406) (lf 88520954912905) (lf 88520954912905)) (node (lf 129206509478091) (lf 8265069186607118663734) (lf 129206509478091) (lf 129206509478091)) (node (lf 137454927306954) (lf 1004423676470984774) (lf 137454927306954) (lf 137454927306954)) (node (lf 3342663) (lf 118759604289572) (lf 3342663) (lf 3342663))) (node (node (lf 6510092321) (lf 1080943082922835984) (lf 6510092321) (lf 6510092321)) (node (lf 7718232147) (lf 9150666047623862812768) (lf 7718232147) (lf 7718232147)) (node (lf 16712114405) (lf 9002677715489687502856) (lf 16712114405) (lf 16712114405)) (node (lf 3391869) (lf 107759387836458) (lf 3391869) (lf 3391869)))) (node (node (node (lf 22541129293831) (lf 123158389325852) (lf 1044953874362597450) (lf 22541129293831)) (node (lf 16443187379) (lf 3892641820) (lf 16443187379) (lf 16443187379)) (node (lf 68725718605853) (lf 118757188689940) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 1044926379994693644) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 112163272884288) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 113254932676648) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 882810542271004722) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 7453367392674450538516) (lf 3178789) (lf 3178789))) (node (node (lf 1946378251) (lf 684626310882066448) (lf 1946378251) (lf 1946378251)) (node (lf 59929625469003) (lf 1117015860944044090) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449731119) (lf 122610043732050) (lf 7449731119) (lf 7449731119)) (node (lf 3473751) (lf 118761349333028) (lf 3473751) (lf 3473751))) (node (node (lf 1368103) (lf 8855446040869469945872) (lf 1368103) (lf 1368103)) (node (lf 7852417093) (lf 1004393985495842824) (lf 7852417093) (lf 7852417093)) (node (lf 16577781943) (lf 972868788104249352) (lf 16577781943) (lf 16577781943)) (node (lf 89619861667856) (lf 972892980178993202) (lf 89619861667856) (lf 89619861667856))))) (node (node (node (node (lf 1138821) (lf 89619862355984) (lf 9002956965054864048184) (lf 1138821)) (node (lf 57728185999399) (lf 927825091356852248) (lf 57728185999399) (lf 57728185999399)) (node (lf 9076798002144061571270) (lf 1044940126038065160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 7748515291257270468616) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13624369291) (lf 117660831105064) (lf 1044956067077619804) (lf 13624369291)) (node (lf 100617327796375) (lf 119852807749660) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 122608834625572) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 118760543928332) (lf 3187075) (lf 3187075))) (node (node (lf 1677910023) (lf 8322023459) (lf 1677910023) (lf 1677910023)) (node (lf 15503909063) (lf 1117024657037197352) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 101162318291000) (lf 16577781959) (lf 16577781959)) (node (lf 3195187) (lf 9003001981259928535060) (lf 3195187) (lf 3195187))) (node (node (lf 221207) (lf 79173158928400) (lf 221207) (lf 221207)) (node (lf 12322920488879339945998) (lf 1117012562409111616) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 120953527591004) (lf 1990771) (lf 1990771)) (node (lf 3178857) (lf 9002812839971183280166) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 963859940656201752) (lf 891820485607211076) (lf 2483101701)) (node (lf 1433647) (lf 918817891968040984) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 107758515421196) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 8560280116893024223240) (lf 8255266907) (lf 8255266907))) (node (node (lf 11745222795) (lf 1080971124630487086) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023593) (lf 113258019799068) (lf 66524816023593) (lf 66524816023593)) (node (lf 9445746397716005191840) (lf 1004400584578973734) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244301) (lf 127550597431308) (lf 3244301) (lf 3244301))) (node (node (lf 31338296188949) (lf 963883583041880142) (lf 31338296188949) (lf 31338296188949)) (node (lf 1044953874094915720) (lf 100059853570102) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712016101) (lf 107759388057668) (lf 16712016101) (lf 16712016101)) (node (lf 3506497) (lf 107756703268900) (lf 3506497) (lf 3506497))) (node (node (lf 1564815) (lf 819734301314039824) (lf 1564815) (lf 1564815)) (node (lf 16174932113) (lf 8855446073854818779212) (lf 16174932113) (lf 16174932113)) (node (lf 16846315699) (lf 909801896485683208) (lf 16846315699) (lf 16846315699)) (node (lf 3277173) (lf 990883184735125542) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2617434119) (lf 4295254044) (lf 8560280149878373056580) (lf 2617434119)) (node (lf 32439284424723) (lf 8265069170114444247064) (lf 32439284424723) (lf 32439284424723)) (node (lf 8191345281055680184474) (lf 7248535564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 101158828146700) (lf 1007727) (lf 1007727))) (node (node (lf 1187983) (lf 100066497888310) (lf 1187983) (lf 1187983)) (node (lf 532543) (lf 918834384642424872) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1098983323579875366) (lf 1892515) (lf 1892515)) (node (lf 3522841) (lf 972868788909555732) (lf 3522841) (lf 3522841))) (node (node (lf 119309428007061) (lf 1080987068958376032) (lf 119309428007061) (lf 119309428007061)) (node (lf 120410416439435) (lf 9150666024534118629430) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722662989) (lf 122608834936902) (lf 62129722662989) (lf 62129722662989)) (node (lf 3342667) (lf 1098979471933243428) (lf 3342667) (lf 3342667))) (node (node (lf 1335331) (lf 7896125277042280857616) (lf 1335331) (lf 1335331)) (node (lf 7718199315) (lf 12818571300) (lf 7718199315) (lf 7718199315)) (node (lf 8121147479) (lf 828737101985251336) (lf 8121147479) (lf 8121147479)) (node (lf 3359103) (lf 7231952437086679138354) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740061023700435124228) (lf 136352529055772) (lf 9003002010946742485066) (lf 9740061023700435124228)) (node (lf 1515669) (lf 123151745089564) (lf 1515669) (lf 1515669)) (node (lf 68725987057741) (lf 1044940126843371540) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445859000902036996286) (lf 1044932977064558604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161240211) (lf 113262784528448) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 8322023464) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1004411580500721714) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 8560172037099036901396) (lf 3309861) (lf 3309861))) (node (node (lf 6107127827) (lf 7526956208386795044880) (lf 6107127827) (lf 6107127827)) (node (lf 51132458639373) (lf 981896874993221696) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 115461539594322) (lf 16040943791) (lf 16040943791)) (node (lf 3473755) (lf 127557845188644) (lf 3473755) (lf 3473755))) (node (node (lf 56628540203047) (lf 1116971880747565072) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241689621) (lf 828737104602660872) (lf 6241689621) (lf 6241689621)) (node (lf 66528440393833) (lf 9002758780282980319240) (lf 66528440393833) (lf 66528440393833)) (node (lf 878297594512916496) (lf 1098997068280528946) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1138823) (lf 783715955561054232) (lf 1098997068683182136) (lf 1138823)) (node (lf 57727112224777) (lf 83571205537816) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798001593970114710) (lf 1098983321566609416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360920) (lf 882780301003620360) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15944059559941) (lf 136350381572136) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925158) (lf 8322023452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 14497079332) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 990902974870536204) (lf 3252619) (lf 3252619))) (node (node (lf 5838921751) (lf 927853684363739212) (lf 5838921751) (lf 5838921751)) (node (lf 1777863) (lf 918829986595995694) (lf 1777863) (lf 1777863)) (node (lf 66528037642343) (lf 1004413780731969604) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 91262283989028) (lf 3424567) (lf 3424567))) (node (node (lf 1319067) (lf 918813493921382416) (lf 1319067) (lf 1319067)) (node (lf 16040714443) (lf 123153624596544) (lf 16040714443) (lf 16040714443)) (node (lf 7852679219) (lf 127550597431391) (lf 7852679219) (lf 7852679219)) (node (lf 3342697) (lf 972878685722312742) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630618117) (lf 1080971123154092056) (lf 8117477227315245695044) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 927825091357048856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 111057050353676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 138004951548122) (lf 9003056017858387312648) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 13892968591) (lf 100066497347638) (lf 13892968591) (lf 13892968591)) (node (lf 11511308769138242404392) (lf 1080987063388209180) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 942183) (lf 1004410480183771174) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 81366679322644) (lf 3408145) (lf 3408145))) (node (node (lf 10330428900450345598996) (lf 1117005968225271886) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 50033081278475) (lf 1008906378532094006) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 1099000917779185732) (lf 7449976939) (lf 7449976939)) (node (lf 3195205) (lf 882803388063301668) (lf 3195205) (lf 3195205))) (node (node (lf 2214830097) (lf 819734305340571664) (lf 2214830097) (lf 2214830097)) (node (lf 16175079629) (lf 1117004866096398412) (lf 16175079629) (lf 16175079629)) (node (lf 68727597867123) (lf 74774038544392) (lf 68727597867123) (lf 68727597867123)) (node (lf 3424633) (lf 882803388063301674) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208302727) (lf 112155286593564) (lf 9003056050843736145988) (lf 11208302727)) (node (lf 11289668611578869858322) (lf 8855446045267516456984) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510321755) (lf 81370236092436) (lf 6510321755) (lf 6510321755)) (node (lf 909407) (lf 120952453365772) (lf 909407) (lf 909407))) (node (node (lf 1543675923) (lf 123158389325882) (lf 1543675923) (lf 1543675923)) (node (lf 1564855) (lf 1116992771199516712) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 122608700391466) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 972875385979420692) (lf 3473693) (lf 3473693))) (node (node (lf 6789122479188201341064) (lf 123158389555296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8043708269824413548682) (lf 123151745286202) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788191944845590604) (lf 118760812568650) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408207) (lf 990899676335603748) (lf 3408207) (lf 3408207))) (node (node (lf 417827) (lf 918813497142902800) (lf 417827) (lf 417827)) (node (lf 1089990970954113218) (lf 134153237332063) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798647) (lf 118756382900232) (lf 7986798647) (lf 7986798647)) (node (lf 3506559) (lf 972885283597484082) (lf 3506559) (lf 3506559)))) (node (node (node (lf 84122371432583) (lf 95668450738216) (lf 118761349546066) (lf 84122371432583)) (node (lf 134152768077972) (lf 95661806960668) (lf 134152768077972) (lf 134152768077972)) (node (lf 6241755165) (lf 81371108990996) (lf 6241755165) (lf 6241755165)) (node (lf 8658067553) (lf 990893079265738764) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944596496403) (lf 123151745286179) (lf 15944596496403) (lf 15944596496403)) (node (lf 11953940561512599404548) (lf 1117004865827602472) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 105015306715186) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 8117459186528457113620) (lf 3309863) (lf 3309863))) (node (node (lf 119857170497674) (lf 684626316519211024) (lf 119857170497674) (lf 119857170497674)) (node (lf 12249052438445024641036) (lf 112158508154944) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1974385) (lf 120960775348316) (lf 1974385) (lf 1974385)) (node (lf 3408225) (lf 120953527566372) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120682653817520134) (lf 83567178907672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761367) (lf 891817738707189768) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 990866690986557448) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 79169334018064) (lf 7748515317645549535288) (lf 79169334018064) (lf 79169334018064))))) (node (node (node (node (lf 1204363) (lf 89620398686232) (lf 1044936275868319800) (lf 1204363)) (node (lf 10920940888539839889416) (lf 819738698957897752) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16711885015) (lf 12818087948) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302006923448) (lf 909801898767892488) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 9887797105876965343236) (lf 819750800632234030) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 1008918473160097820) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 120952655151140) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 1098993765584617484) (lf 3318163) (lf 3318163))) (node (node (lf 14429659287) (lf 1008918477656555596) (lf 14429659287) (lf 14429659287)) (node (lf 1777861) (lf 1116988373153087534) (lf 1777861) (lf 1777861)) (node (lf 66528037642281) (lf 118760409915460) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 891803990382395428) (lf 3391803) (lf 3391803))) (node (node (lf 1826977) (lf 1116971880478474256) (lf 1826977) (lf 1826977)) (node (lf 1695949) (lf 7896134317226884448332) (lf 1695949) (lf 1695949)) (node (lf 7718199347) (lf 134153237332076) (lf 7718199347) (lf 7718199347)) (node (lf 3285391) (lf 972885282792177702) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 10939072540) (lf 972892981386952772) (lf 10000343173)) (node (lf 131403384938639) (lf 1080947480969347096) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139083) (lf 14496292876) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 882786895388639244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143082815497) (lf 918841538581725238) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711622809) (lf 136347764326428) (lf 16711622809) (lf 16711622809)) (node (lf 1892581) (lf 945860936248999974) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 118757188206612) (lf 3522833) (lf 3522833))) (node (node (lf 84122774184073) (lf 1008923977362178134) (lf 84122774184073) (lf 84122774184073)) (node (lf 99740291179273090748661770) (lf 7600977392753112088630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266891) (lf 118760544919622) (lf 8255266891) (lf 8255266891)) (node (lf 3162439) (lf 1044932977064558628) (lf 3162439) (lf 3162439))) (node (node (lf 4362346521) (lf 927820693310537744) (lf 4362346521) (lf 4362346521)) (node (lf 1974417) (lf 9150593980134220103758) (lf 1974417) (lf 1974417)) (node (lf 8121131109) (lf 7748299118475156291592) (lf 8121131109) (lf 8121131109)) (node (lf 3539321) (lf 1044936275599491114) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355901063) (lf 113260637044764) (lf 990910678565617734) (lf 13355901063)) (node (lf 16308953267) (lf 1080947481775046680) (lf 16308953267) (lf 16308953267)) (node (lf 8389369947) (lf 1004410478975811604) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 801731996492808204) (lf 2105583) (lf 2105583))) (node (node (lf 5570256915) (lf 13087244346) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705568800) (lf 119852807700520) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 122610311200810) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 8117396136133673811988) (lf 3440927) (lf 3440927))) (node (node (lf 7969822190145161576584) (lf 131954482577520) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1679437) (lf 927853678659469370) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 111063493083210) (lf 7584211023) (lf 7584211023)) (node (lf 3391829) (lf 1044943972181000228) (lf 3391829) (lf 3391829))) (node (node (lf 1315106069458231330) (lf 927820696397660176) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8929206034056095482002) (lf 666607518017028104) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 1098953083654012936) (lf 16712130775) (lf 16712130775)) (node (lf 113262784528419) (lf 972886383109128242) (lf 113262784528419) (lf 113262784528419)))) (node (node (node (lf 684626317392527492) (lf 13086703656) (lf 9003002015344788996178) (lf 684626317392527492)) (node (lf 30239992635415) (lf 100059853537308) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160135155916) (lf 12818137124) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658034753) (lf 891820483057057804) (lf 8658034753) (lf 8658034753))) (node (node (lf 1946361877) (lf 131948912050211) (lf 1946361877) (lf 1946361877)) (node (lf 1026932878448541828) (lf 1080977167783411752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 1004410481391730744) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 8117513229723985657876) (lf 3244331) (lf 3244331))) (node (node (lf 85837127537679366701088780) (lf 79168729743376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14832738507) (lf 1080977167783411776) (lf 14832738507) (lf 14832738507)) (node (lf 1657386792662171752) (lf 127558315868264) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3514795) (lf 134148204101668) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652258) (lf 1080947480969052184) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12618104422856248672278) (lf 945860934235734024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 972875385174114312) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 927831143100301328) (lf 882806689282687032) (lf 927831143100301328) (lf 927831143100301328)))))) (node (node (node (node (node (lf 548883) (lf 1080953530431176720) (lf 909828287046959160) (lf 548883)) (node (lf 22542605918217) (lf 83566776352792) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311441748119) (lf 990896930509520904) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 828737105475076104) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 2885902347) (lf 112161125400616) (lf 127557845221480) (lf 2885902347)) (node (lf 93696104730989123407757334) (lf 112155286831132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 122608700391460) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 107759387836428) (lf 17249018081) (lf 17249018081))) (node (node (lf 83572884127876) (lf 136350381572160) (lf 83572884127876) (lf 83572884127876)) (node (lf 12027736550504384708614) (lf 1080987063388209192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1004423675531460664) (lf 15638257831) (lf 15638257831)) (node (lf 3440943) (lf 118757188796436) (lf 3440943) (lf 3440943))) (node (node (lf 270363) (lf 1008885487810871312) (lf 270363) (lf 270363)) (node (lf 61028197556295) (lf 1117010363385823296) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952553) (lf 1044956066809110620) (lf 17248952553) (lf 17248952553)) (node (lf 3260771) (lf 1098969576328478758) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1089541) (lf 918841536568459288) (lf 972886384317087812) (lf 1089541)) (node (lf 10994736881380318601250) (lf 9150404799263056248856) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 136904298930329) (lf 105015708942348) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615707) (lf 1044953869933412360) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154255887) (lf 927848737299611694) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136297) (lf 1008919572671741980) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101304993) (lf 134148203995172) (lf 15101304993) (lf 15101304993)) (node (lf 3293449) (lf 1044956066809085964) (lf 3293449) (lf 3293449))) (node (node (lf 14429905047) (lf 1117004870861127756) (lf 14429905047) (lf 14429905047)) (node (lf 1908953) (lf 8855446057362144362542) (lf 1908953) (lf 1908953)) (node (lf 13282196226605860044840) (lf 1044942872669577284) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408193) (lf 91266713174052) (lf 3408193) (lf 3408193))) (node (node (lf 1237135) (lf 7895990169053459496976) (lf 1237135) (lf 1237135)) (node (lf 1974479) (lf 963882478765523020) (lf 1974479) (lf 1974479)) (node (lf 16577880275) (lf 747672307484426248) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 1044953871946678310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 95662008287260) (lf 1044953873959944260) (lf 1543577607)) (node (lf 1974417) (lf 8855355973274968883224) (lf 1974417) (lf 1974417)) (node (lf 138003407855771) (lf 127556167467020) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 1098959680723648524) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971784712) (lf 1080963977066709046) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532957843482) (lf 1008901980485435432) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 1004423674323501094) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 6567788569145960087572) (lf 3424537) (lf 3424537))) (node (node (lf 119307817394325) (lf 1117012567442522202) (lf 119307817394325) (lf 119307817394325)) (node (lf 129207314784459) (lf 9150512902146787754038) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930667) (lf 1044943972181205062) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162443) (lf 990893079265738788) (lf 3162443) (lf 3162443))) (node (node (lf 10805780625) (lf 1116971880478670864) (lf 10805780625) (lf 10805780625)) (node (lf 5839151123) (lf 1080987064193646688) (lf 5839151123) (lf 5839151123)) (node (lf 136355885498596) (lf 747672307484622856) (lf 136355885498596) (lf 136355885498596)) (node (lf 3416479) (lf 127557845188650) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666164743) (lf 131952334995484) (lf 118760812675146) (lf 22541666164743)) (node (lf 1466517) (lf 4295295004) (lf 1466517) (lf 1466517)) (node (lf 6510321741) (lf 122610043224084) (lf 6510321741) (lf 6510321741)) (node (lf 2023663) (lf 1098969576328445964) (lf 2023663) (lf 2023663))) (node (node (lf 12013723795) (lf 113254932676643) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 123151745286184) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 882803389875388466) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 7748515297854340235284) (lf 3195173) (lf 3195173))) (node (node (lf 3959660571) (lf 6420151563962208682000) (lf 3959660571) (lf 3959660571)) (node (lf 51132458688525) (lf 123153624596538) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194347) (lf 1004423677276291154) (lf 16175194347) (lf 16175194347)) (node (lf 3490135) (lf 990907372917112868) (lf 3490135) (lf 3490135))) (node (node (lf 30239724216359) (lf 9150593946049359642640) (lf 30239724216359) (lf 30239724216359)) (node (lf 5570600981) (lf 105012487602184) (lf 5570600981) (lf 5570600981)) (node (lf 16577650871) (lf 8117315064743311228936) (lf 16577650871) (lf 16577650871)) (node (lf 107212047712272) (lf 990910677223440434) (lf 107212047712272) (lf 107212047712272))))) (node (node (node (node (lf 1204357) (lf 89620398440472) (lf 990910677626093624) (lf 1204357)) (node (lf 57727112241161) (lf 1008889885857480728) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191327264458147414166) (lf 1044909887320743944) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185273) (lf 972885280778911752) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 111061010333835) (lf 123156241842216) (lf 9003056064037875679324) (lf 111061010333835)) (node (lf 135801968418983) (lf 123151745286172) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 111063492804644) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 990900775847247884) (lf 3195139) (lf 3195139))) (node (node (lf 3691192343) (lf 10939760704) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 131949717749800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 891820491177246788) (lf 16577781927) (lf 16577781927)) (node (lf 3227955) (lf 1044916484659019796) (lf 3227955) (lf 3227955))) (node (node (lf 221199) (lf 783705503087001616) (lf 221199) (lf 221199)) (node (lf 12322920488879339913230) (lf 119855089664064) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986913395) (lf 122610311331932) (lf 7986913395) (lf 7986913395)) (node (lf 3211625) (lf 7231952430489609371686) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630585349) (lf 963877532842246168) (lf 9002902928456405270596) (lf 4630585349)) (node (lf 25841409253391) (lf 1008889885857628184) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357961290) (lf 108864469516300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 990866692060708872) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 1116988376039227438) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 1008923970718318620) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 860288695038050342) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 1099005860212703244) (lf 3293453) (lf 3293453))) (node (node (lf 31337759285257) (lf 1008919577168183374) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663051) (lf 918834384642457654) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 122608700719172) (lf 16712081641) (lf 16712081641)) (node (lf 3522881) (lf 14495858724) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 7527091316375616405520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1843405) (lf 9150593979034708475980) (lf 1843405) (lf 1843405)) (node (lf 16309182643) (lf 118756382703624) (lf 16309182643) (lf 16309182643)) (node (lf 3252619) (lf 1044926380263669798) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 10939269148) (lf 990899677409542212) (lf 4765048839)) (node (lf 63225878470707) (lf 9150512885654113337368) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 134153237331980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 107756703219724) (lf 1007711) (lf 1007711))) (node (node (lf 1187977) (lf 10939269178) (lf 1187977) (lf 1187977)) (node (lf 516155) (lf 927841584031383592) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1098969576328912934) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 747678909252026388) (lf 3375389) (lf 3375389))) (node (node (lf 101715631349897) (lf 1117015863829921888) (lf 101715631349897) (lf 101715631349897)) (node (lf 129206509461643) (lf 112155286831162) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930637) (lf 1098987173548294214) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391821) (lf 909834881834975268) (lf 3391821) (lf 3391821))) (node (node (lf 303139) (lf 8265060158517142978576) (lf 303139) (lf 303139)) (node (lf 63227757748243) (lf 107764958093380) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147447) (lf 882780298319003656) (lf 8121147447) (lf 8121147447)) (node (lf 3383707) (lf 7305793456577180106802) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740061028098481635332) (lf 10939760668) (lf 1044946171472969802) (lf 9740061028098481635332)) (node (lf 2007225) (lf 131948911853596) (lf 2007225) (lf 2007225)) (node (lf 53332555702301) (lf 1044916484390510612) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105473) (lf 882806686598234124) (lf 2105473) (lf 2105473))) (node (node (lf 14161436819) (lf 117658683621440) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 927853678659469352) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 118760075051058) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 882786898073387028) (lf 3326245) (lf 3326245))) (node (node (lf 6107389979) (lf 8264825971336519286800) (lf 6107389979) (lf 6107389979)) (node (lf 59928551661581) (lf 1008918473160097856) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 115455969452114) (lf 16040911023) (lf 16040911023)) (node (lf 3490139) (lf 14496399396) (lf 3490139) (lf 3490139))) (node (node (lf 56628003266567) (lf 83565568294936) (lf 56628003266567) (lf 56628003266567)) (node (lf 7852498965) (lf 882810539452432392) (lf 7852498965) (lf 7852498965)) (node (lf 66528306077753) (lf 882780298319052808) (lf 66528306077753) (lf 66528306077753)) (node (lf 819744752043212816) (lf 8560280139982768406578) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1204359) (lf 878297595049787416) (lf 8560280143281303289912) (lf 1204359)) (node (lf 57728185999369) (lf 783709902341521432) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101272279) (lf 1098953083654496264) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302812360888) (lf 9002893888271801679880) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 42332338626565) (lf 10939760680) (lf 42332338626565) (lf 42332338626565)) (node (lf 9076653869361651925142) (lf 927853678659469340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337444088922204) (lf 14496292900) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3260675) (lf 1044946171204288524) (lf 3260675) (lf 3260675))) (node (node (lf 10268893331) (lf 927853686511222860) (lf 10268893331) (lf 10268893331)) (node (lf 1908935) (lf 927837185984954414) (lf 1908935) (lf 1908935)) (node (lf 62129454243881) (lf 945863686705791044) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522871) (lf 801731996492808228) (lf 3522871) (lf 3522871))) (node (node (lf 1319063) (lf 927820693310341136) (lf 1319063) (lf 1319063)) (node (lf 13893197967) (lf 1117024657037197376) (lf 13893197967) (lf 13893197967)) (node (lf 7986896947) (lf 1099005865245966440) (lf 7986896947) (lf 7986896947)) (node (lf 3178861) (lf 8560118003799113007142) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483200005) (lf 1116982327987077144) (lf 8560199085085080240196) (lf 2483200005)) (node (lf 11745419407) (lf 963853888912883736) (lf 11745419407) (lf 11745419407)) (node (lf 121510733439179) (lf 115461539381260) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 81366276538380) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7600842263877932630150) (lf 100066497396790) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639129) (lf 1117015860944044060) (lf 12416639129) (lf 12416639129)) (node (lf 942147) (lf 891817740720455718) (lf 942147) (lf 942147)) (node (lf 3440913) (lf 828743699055018004) (lf 3440913) (lf 3440913))) (node (node (lf 10330428896601853558792) (lf 1117005970372755534) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 58829174300683) (lf 1080963973643763766) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255283307) (lf 909835982755938374) (lf 8255283307) (lf 8255283307)) (node (lf 3227973) (lf 909824986230177828) (lf 3227973) (lf 3227973))) (node (node (lf 4362346525) (lf 79169132642320) (lf 4362346525) (lf 4362346525)) (node (lf 15101173905) (lf 8265105228598277226574) (lf 15101173905) (lf 15101173905)) (node (lf 8121131123) (lf 666607514057605128) (lf 8121131123) (lf 8121131123)) (node (lf 3449251) (lf 118759201587242) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 112161125400604) (lf 1098986069003436100) (lf 11208351879)) (node (lf 11289920813158002606098) (lf 9150593950447406153752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555817037) (lf 860278798225293332) (lf 53332555817037) (lf 53332555817037)) (node (lf 115457138689183988937637950) (lf 127550328438796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3422724115) (lf 131952334995514) (lf 3422724115) (lf 3422724115)) (node (lf 1564847) (lf 100063880069160) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 108864469516330) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 7231952420594004721684) (lf 3490077) (lf 3490077))) (node (node (lf 7969714099905612644488) (lf 1117024659922944112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8634004080183119200394) (lf 131948912050234) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 122610043666506) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 1044942872669356068) (lf 3457359) (lf 3457359))) (node (node (lf 1368227) (lf 7896134284241535614992) (lf 1368227) (lf 1368227)) (node (lf 981902380672499858) (lf 105012487356424) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 990866690986508296) (lf 7986667575) (lf 7986667575)) (node (lf 3539327) (lf 8117450195821876772914) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10268778631) (lf 100066497314856) (lf 1098997070428012626) (lf 10268778631)) (node (lf 1499191) (lf 963865983540641820) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 1099000914557960212) (lf 8389369885) (lf 8389369885)) (node (lf 8658067521) (lf 1044936275599491084) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677893651) (lf 123156241842240) (lf 1677893651) (lf 1677893651)) (node (lf 15369609413) (lf 112158508154920) (lf 15369609413) (lf 15369609413)) (node (lf 134155989721284) (lf 1099000916571226162) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326247) (lf 972888580119150612) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 79167521783824) (lf 15944730714125) (lf 15944730714125)) (node (lf 12249124504285601153036) (lf 963883575726948416) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129856946281) (lf 122610312216668) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440993) (lf 1098999263142838308) (lf 3440993) (lf 3440993))) (node (node (lf 100617059360903) (lf 918817891967795224) (lf 100617059360903) (lf 100617059360903)) (node (lf 65426781003847) (lf 891787499385962504) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 1044909887320309768) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 107212047908880) (lf 972885284000137272) (lf 107212047908880) (lf 107212047908880))))) (node (node (node (node (lf 1335435) (lf 83567178965016) (lf 9003056044246666379320) (lf 1335435)) (node (lf 10920940896786378440712) (lf 819738699360550936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14564384921) (lf 6375637004) (lf 14564384921) (lf 14564384921)) (node (lf 9445854496202495295672) (lf 972892977360420872) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 9887797112474035109892) (lf 95668450836526) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953558569) (lf 1080976068271767580) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585337444088922144) (lf 122610311200804) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326211) (lf 120960775323660) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 1008918479804039244) (lf 12282159251) (lf 12282159251)) (node (lf 1908933) (lf 95665833639982) (lf 1908933) (lf 1908933)) (node (lf 13282196226605860044900) (lf 122610043617348) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506491) (lf 909818389160312868) (lf 3506491) (lf 3506491))) (node (node (lf 1269911) (lf 79173159026704) (lf 1269911) (lf 1269911)) (node (lf 15101190349) (lf 8043708269816829296716) (lf 15101190349) (lf 15101190349)) (node (lf 16577896691) (lf 134148204101727) (lf 16577896691) (lf 16577896691)) (node (lf 3375473) (lf 8117450189224807006246) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221666949) (lf 4496621596) (lf 8117513256112264724548) (lf 13221666949)) (node (lf 1071961176664227982) (lf 1116976278525181976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733373595) (lf 14967046156) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619420) (lf 909808493555515404) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10035172900632860393480) (lf 927848737836482614) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136351858475160) (lf 819750793317302312) (lf 136351858475160) (lf 136351858475160)) (node (lf 1925349) (lf 1004418176765280294) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 990873288056274964) (lf 3277077) (lf 3277077))) (node (node (lf 119307280507029) (lf 1080981571400237142) (lf 119307280507029) (lf 119307280507029)) (node (lf 99740291233316286277107722) (lf 7896125297933001785398) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 118760544133190) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 882806686598234148) (lf 3211591) (lf 3211591))) (node (node (lf 6509830169) (lf 963849490866372624) (lf 6509830169) (lf 6509830169)) (node (lf 1080987069697327248) (lf 1008919574550937678) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8389566565) (lf 972858892499451912) (lf 8389566565) (lf 8389566565)) (node (lf 3187075) (lf 118760409694250) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 113262784528412) (lf 118760544239686) (lf 13356032135)) (node (lf 1089971177395601554) (lf 1116976278794076184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241869853) (lf 891794096455729172) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 828753594659684364) (lf 2105567) (lf 2105567))) (node (node (lf 5570453523) (lf 112155286831139) (lf 5570453523) (lf 5570453523)) (node (lf 1441222253865320480) (lf 123151745237032) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852597349) (lf 127556167467050) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 828743702544842772) (lf 3473695) (lf 3473695))) (node (node (lf 7969822190145161560200) (lf 136350381604984) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 51132458688581) (lf 1080976068271767610) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 1099000918181838922) (lf 7584210991) (lf 7584210991)) (node (lf 3539285) (lf 118760812396580) (lf 3539285) (lf 3539285))) (node (node (lf 10773348921001831055364) (lf 8265105194513416765456) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241804357) (lf 105012487553032) (lf 6241804357) (lf 6241804357)) (node (lf 16712130743) (lf 747672307753074696) (lf 16712130743) (lf 16712130743)) (node (lf 136352529055779) (lf 8117459203021131530290) (lf 136352529055779) (lf 136352529055779)))) (node (node (node (lf 1138699) (lf 4295295011) (lf 9003056058540317540434) (lf 1138699)) (node (lf 65424633258023) (lf 918834384642424860) (lf 65424633258023) (lf 65424633258023)) (node (lf 15034196186) (lf 105015306240036) (lf 15034196186) (lf 15034196186)) (node (lf 8657969249) (lf 909834881834975244) (lf 8657969249) (lf 8657969249))) (node (node (lf 1677893637) (lf 131952334995520) (lf 1677893637) (lf 1677893637)) (node (lf 1630279) (lf 1117005965339246632) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1004418177973239864) (lf 7047274535) (lf 7047274535)) (node (lf 3260715) (lf 8560235087493820203028) (lf 3260715) (lf 3260715))) (node (node (lf 10478164982626875818004) (lf 79169132396560) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 121509793849541) (lf 1117005965339246656) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200723052) (lf 14497079404) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539297) (lf 828753594659717158) (lf 3539297) (lf 3539297))) (node (node (lf 1035923583015338118) (lf 1116976278524887064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104422856248573974) (lf 945830694914506760) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 7231952413996934955016) (lf 136905775554793) (lf 136905775554793)) (node (lf 927848735286345744) (lf 9002893914660080746552) (lf 927848735286345744) (lf 927848735286345744)))))))
set_option maxRecDepth 524288 in
private def p25949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e6e77d83f120793b36155829f13e50f6617883d89d973e741f88ecc9d933b2476583f11f353b261f483e51d91459e235915a861b04741865165836e458e0b3817ea2c30fa481f515f87e20fa4820515da2a606e43bf817f0db31cc436c515b838a451275fc16f0c5e0f0c21945699d7e3d4475c83e31ea9127e242849e8acf15a42b384d8a2b30b5408d8292a2af121433d849b0be645563bb87b58f6e1ed28a9c485037211ac24d4a05a2a6455450482a31409455615782a91595454e15882a7055a287a8a8c885228a22428a7c5070a61453602a803d00f93a6e1b0836f1d35452e3858732944f3c3482883e720f90f662d783d89427289c509430d8922178c1868412a29331dc6b883e71a690f6607783d8a28f11ac23a8baea28b1214341849b20060b7a218c169078610c28a1ca57161201ac4f35141884a07242564ad58a76020c25d82290f161c0e3918702944f289c15582a115a9289e57582a5167106760ce81ab02a9284e5138a13053e28fa89fc0e507b544f6009801b00f944ee01e81072273005c03e51379eca0f7c7a9513589221234215513380aa0802898c48f09220f52897c50f0a1619b212bc1d504ad44b617880e507b13afe8968ebb07be3afa896c3ed07ce3d9a895c2f107b144a627e804b0a4a01bc893c7930d4f1dc43535125838e0572891c88b10560aac4765121904e0aac472511f83ae141c0fe50b98b021c1685c8704a23b029c11a46a18a02165c13f84bb03ea1a843c5511ba22e3a1a88cc4e10a493a662b7856d09b13a1e0e9808304550e661968399061d39fe73f8e871d060d847544e879cfe3a641af8e869d330d9473f4e95872a0d6a73fce991d2a0dac73f51178f1e1aaa88ac6630cb21872889c6730c7d444608e841086cf0d9c1b1904ea21f06540cf81568e731dc439c510d832a067c0ae46c18ee21b022c2c5870b0a19b2710ce211c620f94708510b86d60db46da5109897e130431a509b8a22426a883c6730c4e153c23086410afe1f143e387a0a20b19dc16e449d890a19fc24e510389d214ec0e9808321ca08a43c786e4a2030bb42498491061d43fe300860f0cd943f604482288e171efc385415f82be13b4274905682bf3d642728f5a82b7056c0cb815ea1f703bc1ee428585a20a1287cc68d0e6942561669094a1ef00bc17a41ff83ae017c11c81fea1eb1c94879c7cf0e0943c63ba86d18f8e1b42877c11d02b943a62c090e7a1721d4a871c1d703fd426e0eb909a8c1713c43058530a1ab063c06250cf82d210d2865c55f0b01403e2af81e70469400e396877b8efa1dea7ddc2d1053e42523e0c4bb21ce15523ccc2ab054a2cc20f0c4e303c11cf6281804f060d1a9610381df0d3b01b434ac6e70d1b1f0435241e389b61a3480884f31e8a3fdc0e7803b03c61a3480884f31fee404c86b868d20221bb434e873909e63fdc1718f450076136c17a468da1d238047a282151f761cf480184db202614e40ef86e90d2a1e64346855506d239ca3a3c04b025601ba346d0e91c023d1410a8fbb09b6433c80981df0dca1a343a3873d2006432c80a8e730c76403c29c82e7010a0da419f842d21c5433e28990cb09ed187e0e786e503c1186e30f865b0c353eee0168f448e7b3eec26184bf0e7a0b8c1728ff720020dec1c983568e7b3eec8748e0109b6130c25f90cf1fee3d1410a837b06ae077c372868d0e7a4352869d0d90dd1433e865901507e20fac1f28edb201e402407290ce9f773eec80950cd842a077a7ddcfbb1fee39cc86590d29f7743a47008e7300523eec0e9801d2196405426d8f452026085429d81df0dca1ba434686950f021e64876900f219a40241748593097613f41889000a19b130c26090cca1db18ec1b88554a1d742d439950cf898613041f290cea1d3432c289832109ed439e3cb87bf0f0143960e7803303c5438e1c08480a1c3073c0f150df8a76154a86ec2f50aaa436e39b90d98f5e1e62865d01321b23d1427a8ff70076073c26d81e28df7432c37d50d98dda1a7439c8f4509ea3fdc01d82e309b60bd486bc36f1ce543561c28393200213f40258304a1a73d140199015039e136c0f1836f05c6130c26086e50d1a1d1c1f883eb07ca3b6c807900901ca0f6c21684372006021429c833ea1a3179c0938296a19f4024866c43707b5432e3df8732827b051409e81aea19313b40f150c78bce049c20846bf8dd61e7435f50c58e8e1efc35550c38bfe181433650c18d961df43dd50bf8a0e0a2402d820081c7038c07081aea1631494378d0b10de142f6249857107351bde1ce8a6a8d431a8437b47438ee21d0a85dc6570b021f3485cc7cf0f3d42de3df874685fb0bac17e50b58d1a1cf2859c73d21631efc3c650a785d6429a3c7c7bf0df51cfe08e81ae8e2313f418246918d221e3a34cc6990e211c36348873e8de71bcc3e0870ca15f1d2c38050ad8aaa1d1c3df8796a15719cc2c050a98f821bca853c4f505f91d2e34e874aa14b1efc378470f8e1e1bf63d786fca1470324850c7790d731e9c35c509f82420494012411f8246047c012509d8232045c012509b80be080216fc2cd05bd426684c900706de3fca84cc36906c63ff20efc1cf03bd368e84c8da3005200b471b4da3a13236dc0198da2a13300ac01880371b49425e84b8ea306da420a84bc36f06d63a7a84ac1c505b9) (q (ReplayFast.packedGroup 6 0x42c12b86990d2d48b62af900f0e0a15fa915c10f027148a62d1912ca44f06bc146823e8dbf1ae436f522583ca0a623aac76b0ea9488e3cf857ea44304e490fd1ed018d48768bc813aa4370bfc1c75219a3f645fa90bc67723b548563a9838ca42715941c645a98b5219b2908c5650465483e292920d8d221b9a905c72d0ef6127a904c74b0dc1481e053855f21d948168ca80c4a40706d42ea8e94a403029c06251ff8cce08fa8fec675230147ee3bc87a50d721dcc87980a70abe432c3df820f018d47e60b38629058d1cfe248873ea3ef19dc16f864123eb1eb439351f3883643ba8f8d1a10afd47be24f91790271476634091d8a3db1b1c35b51eb831e476a8f4c6ef0e75479e850849ea3cb43cc35951e385ba1b2c09c51e181560e3a8efc1b708e245122eac62902ce0b3c2388675037212143b987750e361b443d682c7058a05fc0c086410c7e1f5c041853b0b2a035c04c85530f2e1e3c38587810452095c2ea85630f0d477608d8296a35b15748d651db85be46cc06251d9a376468c2bf51d78c82475636c87caa3a706640d38156a3a3046c14c51cf80aa438a8c5d18b2301473628390e2a397044409c51c98cee0b7a8e3c55d071947160b484652387189c21a51c18152157406382150b0146fe27490e5237b434c2aa458381fa05fa2bec5830c8e15f28ddc1b723731a0416f51b78c8219342bf51b581520b7c06391b38d761cb28d8c68305bd46be3bd8708a35b02a41c651ab8f4a16028d4c1670301469e0c091a5a1e246028d1c72f0f551b1636886c4a343465c24f46cb8d961cb28cfc1690c4e46761e18432a33715742c05199a302465e3bd87a8a32b1d4c35951938aca08d28c8c0c721ba16028c7c627086546360d3815ca31719048c4c7ad0ee9461e8bf9185a142031a8bbc7390dc11c0e38186e2a23b1e1c3b9405380a2014c0d751058d361b8287ec191018d435686a8180a147428c8bf50f783261e22876c0c50afe437635e87aaa19f005403e50c98616104a7ddc6270ee13afe05480c69d2b19d456ac4712301284e3d2857e8e431c843bf47d78c7e1394320461f89d6187a11ec2d704791f560e98ad48fa70bbc74a47d185c643723e7c1d722ed1a860e886a08d4b00b43524431890e10c224dc67b09351f1e27290ec8f8b121c75f436786d20d9a3dfc2d322391ede5028a128f5f0b3488247a785c643da3bec53f21f91dc624390ce8e230b94388476f806e43220f0c1cf03c11cc63418fba84ab075412a41db839e076a119c2d30465089e0e982268457074c115422983a608a21a0c2e706810c061728300860f0b94183428785a20a1a0fac1d103e907c60e881f083e707440f9423585a608d219ec2e706790a0e168828283bb073c0ee425983aa096216ec2cd05b90b6e16682da85b30b3416c42f585c60bd2181c2e506050c16172830486130b941844435890e10d21c6c48b071910be243842e8dbb1cc436e472f8e621cba390c7310e411c5e39887168d9b1cc436646bd8e621af20c9c77d03251b5e3be86d68ea31df43a847598efa1d62391c77d0edd1aee3be86ba8d971df436540098e460022377c7230ddd1ac639186b08d531c8c354469b8ee21a6a357c7710d5d1e963d387a48eaf1e9c3ab47638f6e1d8a3d6c7c70f891dae3e3876a8ebb1f1c3ae474f8f8e1d3a38ec7c70e391e1e3e787868d3f1f3c34f47698f9e1da23a9c7cf0ea51c6e3e7871a8e271f3c389479d8f3a1eb238cc79d0e311d263d787488d5b1ebc35647818f7e1e02345c7bf0d15195e3e986568f9b1f5c32b478b8fa2195a3c4c7d50cad1e1e3e6865689771e1c25d47858f0a12ea3c1c78309751e063c084ba8dc71e2c25d46e18f1212ea0c9c6e103251b7e36f81928dbb1b8c0c946db8dba064a34fc6db0325002634f80088d371a6c00446978d2e0022349c69300111a3e34780088d171a2c0045183807e0bf2164c2cf05910b1616782c4858f0b3c1634433890e10ca1fcc48907f10ff624483fc8803122420043fb89120fea1ffc48907fd0e2e245838a8723122c1c8438f89160e3a19dc2e706750cfe173833e86730b9c19c5181890a126a24bc485092d12662428498a2d707148b55141891a4502899c1d7226544462489110a27f0bc489f517f8386127284ac683212943ee2d790faa1cb13a4872473d85ca1cf211fc2d7047d0e6e249839a8897123c225435b85de0d6a1aac2ef06a90d4e1778352852b0b5414a429985aa0a6214dc2d505350f5617883d48403075c10041fd83ae07f2101c1d704050f7617883dc87af0bc41eb41fb83ae07ea20ac4910829104e248841288231244208429385aa0a4a14bc2d5052d097e0ec825e861f0bb4187435785de0d5a1acc2ef06b10f6e17883da881b1244206440f8922103a256c48d095911462478450889b123c226444f891e113a8b8c2ed22e145b615d916c861b107c186513185e244c2863c491218d434616a90d0a17f075c85f517d807e429a8bdc13522f31ddc363c7b70d8d45de84d82010a0e0cb20ffc51103fd3ea67658fa8a2eb11a48ad46f98f6e1be23b3c77d0ecd1c563db8714a2e70724212815c847b19b411e81aea2e3017c288830e816302c40568024a2df132c00d90e2a2db0b542ef811b052d45ae2428683093545a6341846b01fa454c87891649f373e6c1f483e51dd1) (ReplayFast.packedGroup 6 0x12c17281d506c214e417a87330e761cd485a87810d523312183c02f179a13f402582e503aa0b2c63e853b19221e4c37085230a4a16742cd85970cf215dc3c4876719360bd4399873b216a1aa4183928300dd326e1b78c1c992331f429d802f09fa012c17281d50e861a9c39c8711060e01bc3d3838507ea04ac1b58609192a326c21b84a1192210ac2ce85eb0f021e3488c4cc9805e1bb439c87a706de0d846654c7385ca0b2c0168c73179e34ac6648cd298e716b463987a68b5b00b42d64ccd8dde077a639c02d18e60dbc1b081e1199713f402586e50dda1b9c85a86a70d221c44037806d0a4606ec0548577240931ce01684fd0096329485a830707ea078437686e70d4e1a440378525025617ac6bf842b0942362c1f683df18e648a46b64ca5805a1b940f04bd5859634c46a78bd5194a3674171803b19c2332627e804b03aa14ec0ef86e50dda1b9c85a87810d4e33163488711060e16742cd859700de148c292855d250619e43b3878898f30c9416a82d718f212f40fe4cc1805a078265ec53b0f0132ee00782fc98f331e41924cb189c6483c0f04ca9891602ac0c9468f8e1a1a3a63cc2d505ae0bf400581fa98af0b5416b851100be080a610c2d505ae447a5f1c52f0c29182616a82d706a60d54263801504050c963048c21198a0c9462b83eb17c530862298325195231e4967835d07020df46588ccb184232ec277803b2586439404286e50dda1ba485b86af21b20cfc04f855502d206dc657d1c9195748bc0bf4be384e63332180c4fd06010c961928ccd07e21822192c325198a0fb4304ccb1063a3302192c60904de0c92304ccc109b613d465892bf0dda1ce463c803725820bd2192ccaf19824afc3738691195631e41928cb107ce32f42d186090b8e33242f5821325662f8a65bc0890a7e0cfa5f1cc79195e332410984ef006e4ac45f1432599824afc37686a7195631e401b832517c6084465b4cab84de32aa95ec085013d32ae6578ca9055e0aac9628c79257e1b9437392bd0e161a446648cab09c612d42924cab995209bc1348caf19560a8412b52c186ba4b3295fcc79006e438427784e319620c7c6644ca9995232c496092cb198a0fbc95f8ccca5974b449608ccb195232c461092cb0702333454383e9197a33041b48cbb09424b4e21b847ca5a332a46588c21258205ec6628381259f3304966c4a109054b2e96092bf84de4afc1928cc09953308463c8ca91992138c960803721c21bb439c8ccb258f0dbc17a52c198ae09b41398c791952332465782130cc219ac66686170bde2baa95fcca9199231e45f1821501e606a40cd8caf02aa4b02654ccc119524afc9638ccc8c1313c41f38cc1197a1824964c5a30b8d4af627892bd19814b1e27892bd8c12171c2d18cbd07ce4af295fd2bf19514b1606c80d7197a32ac95dc2d5237b03bc2d7825e9953308462b8ccb258631e41398ccd09da099c65590e5257646f4374863b21b2154c65490e50dda1abc372878f0066440c743808325720b042af809d036a1efc0bf86d70e1146f69618c7921ca4aec8de52c38a7632a295dc36f196213cc95d52c1825e282295fc3f119824af61918cb0a5770d741b7918319614ae6041809ea56f1ab43744cb780de012c1888cb6a56b13f40258306a23313f488c52b38636446427e8cb6a5630b5c37686e70d4e1a4403985290d2f02e434b52af8b120922956c2d505ae4aae02a81faa553157c2bf52a7859e18a43c352a58d02476e0e091daa5471cbc3e645ada3d2077a2d4c5ad0b514a863148640a42702ac909529f823a055a94ec18f018d49860e180a924c2127a94dc06f25331a540ef51898cea462294bc6870c314a568d982dca527059c948c62905894a3e33a845923014a360bb80c0a517070c90352898386127a943c5d7022a0a1a942c47103014a0e08885cd07f9475e23c91d68e2f1c5c3bf5281823e009412d8296a4ff15742bf527d8f4a1b5293dc5cf050d466e28e919aa4f3049c20a4a0188b2280293bc1bf027141ae2e685f6a06b39fc1b3903506de41aa076c0ed01d206ba833d0671d460d8c824527588da11bc22b8ab2a4e749cc236847113ed49ce525846f1401425e84b9044a3df2bdc56d91f914d12cfe0878111167d46c60df91eea3171c743934e95838a46c2509c4790a9e19cc0dc8e951426462a086c1b50ce6026408652238f0e488a86ac1b50d761b5c86a526f813249ba90cc1b50cfe11ac90c5271815249be0da8e9524db428406246df8dbe0312935c1c324d3479c0635267809207d2932c1b91d291c7e38f817ea4c7498c55b8479175d498e238846d154149861c6925f8eae1de292ec1110325496e0938412a4b304742095189a302462431f4b258152029c592518b8cea462a226c2f105de1132928d2510271495e36e875aa4ab05c40d75253a32a031a8ead1d503011c7e36b871ea3af059c31491d70301494636386da94271de43268a12a49f085c2c0524d80d64872925c11d219148261c7838d09fa482419f5249813a1ac439d524784560124922c69b0e01490e3488734a48346248c0523f8d8e1ca416e521d837203f490e9152a47b046c0ac523b8ec61dda902d205071948e63b58774a46f46cc84a5235837648ce03580c6a4630b7c0c0922f8dae1cb2903c0a901891a5e2ba8248821b153c903410b821a))) (q (q (ReplayFast.packedGroup 6 0x1244334819d1a812f965f284910926319a5f2cc5d1a762f9401682150922124c6618c2317f20f9c1f18cad22e235c2656d20f1a89308e6898491091e0bc487d8d4907ae44c46568d53002e1324379910104ee32e41018c23045a35348818cd89a27036406b8d1317f216bc6564d71862632d269dc3291985344e248848f01a603641ee8bf8995b12442498cac99db080415b82b9085532fe27e8cbf1a2613fc18e8cc2997f13f427f8c5d07e20f9c6a98d4917f132b6676917119592fe62488493197e45c469d4be58922124c5fc917117c9350630b842a998308546604c238922124c6114cbda14a1a8a646c1c3214531ee0e984dd19791b6636c87cc8d4b01243524c7797ea0bd20f9c4ff0092083c0f94c6798f645c46464c63838a1a0c16e900322d531769078c631a8231ac63b8c6707d631726a0cc631afa350418e8d4f1b0a0f846b24d419afa318c6a08d4f24ae0fac6b852579afa318c1ef8d40a487495c1c64d9b815249aa6a0cd4f1a6a0f8468c4d138922124c27f84fd196a45c46894cc38922124c66191711a813626067914c9aa712442498cd122e2354a6becc631b2235dc6a78d67063a0f946914d6b998e45c46a24c6384e6318a135c26b19e134a685b873305e931c601a809f0d621cec17a4c639a9231ac63183df18ba319e18e8c66986731c46198d491ad6123424783df08fe3622648c04f0a060c12619cc3318e335f469446938d261d246484c339b360fc41f28c3318e135f618e8d7ca4631244247849306aa0d4c00e9229899e0f72529c37f14a5485e1bd8a529867353c6b54a53891e124c1aa8353001a12fc17e4a518922123c61949f993f2485c528847114a5485e22d846514b148460559210a41f1234247847ea40b06e48769180a3eb03642c99104a3d71a042ae81c1227f430416e51198cfe45fc876d1970b011ab63568692a1a71a0416d50c1a3561caa85cd1f50c7d3a1e94c80729b3b015401e81491adb033c03e4d4f8922123c6924d498b4644c2692c0e507ad30ce17890fa984730cc8b88c229a1f11e404c81b50ce647ac91842598b3618a412c4a01890a11a42dd849b22aa17da4fcc9f9140227ea67ac6850c3933ae92185228e1f09643878cc499c313241004cd7825610aa665c08506d20272040c2e901ba0204345414382a2050c0d74c91810a14e46484cc989fa012c182433d8a720cf2662c53b1d0d329627f9266993713f42924c9186d20cf2647c5e724f130be00a83569843021429c8369215a0cf260cc033005a36aa5ebc437227d0c6e18d8c2a8de713b42ca81df0967095c38586e483e32f5c37281df096612bc12b86f303e12f5e852870b18410c6e60e8be904a200ec2778c251832035c6478c2704f208140ef86e5214a1c2c12b84b503ea01240278bd7185e0c6c61d4c8f87e209bc6274c89836e48c263fc4ef0076438263cc72f0f7931ce33e85f70f7a1cbc16e4c578cfa0b72629c26d18a530de0e09216984307c425a825697f749143be4be984ce306461592bb17d12fbe2a790ec97d30f9c61b4be785ae09223e3c53b0f8d2f568698552979b021419e4b2f81061b9437686e90f1e1abc86c8229013a154c2aa855f0ce642e43df47938a76337a3b2c4fd0a45094612883b105ae0ecc12447578b4644aa192cb2f03bd09461928c2104a11cd60418cd28db71d0c370425198f2094434bc69709c6138464146979a4a13bc650425198f20944192461f8e2a1b6a304c7570ec916b6088906b218204d2199c04b00dd094662b82d704a2343c6928c8309fa4ab45f7804b042a00b40ef86ed0dce1a9c348806d0d2e148a129d20d0a4109461298c5717d216545fd82511912352419982150e690cce62b8d4917aa14ec66b425197f609446518bcd007613f42ca81d505c6012c10a8ca50b5a42d43c082f5060a0fac1f283850666362c6b68d5d086e1822128cbfb09fa16540ea82e305aa0b5c30f92ad17be012c01781fb03fa00542638c7d0a7609443708c8f0e861e4c1ab461f8b2a187c10a92ad17aa14ec5f34be997d231cc6794be997d231ce16a82d718fe07ea30fc03b039e13f417181df0c3e1bb437387390d220bd488c85230b6e2ff62a4878084a70b5416b825317fa2fa46398c7f802e097c26481fc98e70b5416b81fa9823012c097806e97d3315c16a82d719ca33ac63f8cf503f600ec02a8be9042a301e66481de97fb365c1348cf284a7094c6928bfb9942364c9568c0d188e0dbc3d38bf58e761bbc8724793870a0c12183c0830139094e12983070f264ab45f747938f262f369568c108f272f3429d8792979b2f345fd8bd50b3a2fd25fdd2ad17f52fd601d82d505ae07ec0fe92ad17ea00542638bfd216a0d64399843705ea0dac6034bd5979a0b8c5ea81d50f061c345facc5705aa0b5c0fd81fd255a010c00a84c717ea2fec1ab83850e212f5662b82d505ae13e427e820300aa2fd25e6c36100764384597c6ed0e720bd23c9d2ad17cd0c1e12992ad17bd094e62b82d505ae0c1c10a81fb03fa320c6448ca30086005426384f9005e31f41288c8f06ae0e1438890b50e66326c3d342518a760b8c0ea82d506c2022417a87330f021a2c1298251165d0c1e62b8bd5060e343c6448d490e6b00ec62b81df0dda1ce43d3836f185d0c1e1658c7319062f346518735060e323a39ac02f09fa) (ReplayFast.packedGroup 6 0x40e62dd903588d2462273fcea506d241a21b3ce7f206a0d9c1b8836d20714c1604c846f234d4c0e02781f48b0711dc2c14ad58ce22b52976c67d25d94c0605480a716454b2e9658b74a5ff31e483552fd8836056297dc1bd036625fa97cc45915194bde0e2849ea5eb1eb431e5101a2024602925c41f24954bce07783daa5e303cc13a52ef8dae04ea8f9c16723e54bb63388b94a48311c492052eba03a39dc1b78ffaa5d31a0416e52e788b62db2972c0e5020d0a0e08782828a1314241874eef86c63bba971c67b0cfa2e42728c67d1ca14b860e281b9037e27d296fca9508b62e3a2fed2850bf94b0e96187aea5bb28ec0d98a8e87330e64284832ca5b711e42328ba89a8b139c6a252d98a820d5a96bd1972289496620f9258a5ab244c47688f111a219c42dd848b0b9a4ac2968c01d020d4b3e157846f18c5469615781349a2711c48d28d12a59b1d9c39652cb88ca2db2962c1e7250d4b0e3ac872c84bb0adc12e52c188d2318a2b9c4c9099e15ca09ac0fd037a11dc3d787290e5a1b1c36b8134a57f059c65452b7a54e1c92091c297052a048c87152b383ae076414a50f9836646043bb87750d8e1b4409ad0f902694ac69538629255b1f0c31f45058a0a14c238fc4772526059c38f52998e5a1b5c8b2528f8ce216ec2fb517988d603f424c91790265435e80990d71fed4a1617882ed081945ee86382be84bb09748ee509f837e03f48bd915282df18bc0b784328bfb427c20945f98bfa19142fc52798b7618fa935c1b912fd47ce8f98498a4cf0dc47404121882604842065241a4824a826b2c2af1ac91ab6356809e8d8b1b14098525b8cf6127a92bd17b09314956093829aa41711ac24c5201822a0ff22d6c0fd0b7616b28f9d0f10301478e33a8469230147262388c62a33f105c65c412182420f6a65ac10f196945ae2e683fea29319fc24f51458cfe125a84cc4fd19613a1e0168e869ce3426473c8e6f06c239c231bc6370f0d16462c887808d3b00b4660804b0d3944d60938298a263106430e51278076077a192c03b0649440685080c0a1f741bc756836320a5061e0db87ae830b421c750836f208d060e0198307256e077a09dc183030e061209bc13b031204da87cc18d02fd43d61538b3695a72ba41518ad2a19b0ac451e50a380b60802838c1bd23c53d8e7ac8e5906c63d8a807c05f21c5361602d8d849d630dac72746f189fe07cc37885229ca30b7463c85fa969304440878b489b43173c500473d8cf606fc24f46f58dea1d0c39e4d85851208026abc1c51aad35f638a92869ae3106c92c402b8056373a6b2c1bd1aad357e315833e9aaf1a0c90590949aa7449c0364d4d8bde422a6a2c02f00da350687c87a69a771ed43d14d359a6a3d3c1b48e4e9a6b0dbc1b08e509a5f415c83883631d61347e27e87d499d733ac17a4d1981ae06aa3d8c7b10bed1f4e2a087d28fa3139c3e84c938382324a68ac035258d28063388a009a2706e4942482f837220ba600c1c3180133fe01981de99fb00dc0ef4ca985a632a267bc1c1240133b60e1914499c3117c8cf443188be10c224dc48509353366169900e99a313bc6684ca5841e329260cc03b1831335e0db91c899ab07248f9477d83a61df23b7c1cf0edd334601d82f4998713843d34cbb810614ec1144cb98bce496a65ac5cf050932b68c0925f071d016602c81ae993302a41c54391815615941c84c9385b243d43df4c87857207f2597c53b165d319e1288209040a342261fc1bd026920be22d9180905b20b441784d8982306dc0e081bd12c530161e1845f1df93006053926d22fd2fce054855d071d2f961be808d087e0d62529c48f24a91d1e22b917e8d1b157488c465f837205fa2c6c1c3251d06060dc8180897706dc8d4433787ae130465d41ab8b2a095a0cecc5d066e06ac01b84e30d1a2f942468491097606745f98215219a347c3768c050d4e183466b8332833b352401b84e3091a12441f38d651802067410a90cd0c1a1bb421586a70e8d12ee19b8d4909760f9c1948d6489771a341948d1e866f06ac01b84e3039e1a345f282e5197e124424784930cbe32d469a83e91a320bc487d83d7226233a4069801d09921634267835b1a2a0cdc5f9913304ee095c34c84bb0a7e335232fc1ab09c6073c34680f317ca0b9465f8491091e124c1f8914919a20bc487d83d7226233dc069801d002e13242c684cf06b6357c32f82570cd309dc100433789c6073c172804b219a1b9485a868b0f020cdc664465f8d3212ec29c8da083571a342898c1114a603cc2468491091e06ac33483f1229233446c283d70cbe44c2334c48d0922123c65a8d1907ae44c468f865f802e132467641ab83561244334848f0cbe32d468c82f121f60f5c8988297002e338232fc0f303561244334848f07e245246688d8505e243ec898865f052e13248994a5398223524649419d99fe03cc600819d14a5304634683e7190d301660284dd1a5d30165f9802b01e6067467e8a53a26a085c09785eb22511a361908be518221a3418e8c048d1b03cc6d18a530d1a0c7464c468d80960b942718215187e0ccc34686e7219930fe10a84e3039e32fc09580f703be1b94373868b0d2214942f591351aae021461f4c11863a3042611c7430dd930466088d491aee0fbc6c24c119aee0f8c6b24bf98056304232fc65f091a)) (q (ReplayFast.packedGroup 6 0x67466e84ed091a02e42c483bf06ba363c5978c7e94a309ac6c884ed188a29440ce831f1a460d8c3d3873b0dde31fa528c08505ce0c9401981cf03be1b94683868a84d709ac192c491092601240258d6a84d7311413583251ab60d8c691831d1aed0c966c7836f242e348a135cc4519ba020c1928d231a92359c1748cc714a2037c1358c6a9a0f294462e4cc78066073c34d86ed19824efa192c4ef064a081c108935f198e341c28385890c154efe18f8c329a9f353c6b34a5181b2035c528419d986608240ce4cf18b2a164c528ccf114a2359a906c4e3042a33049068c9aa77b11c40dc91888ed74e1c80192e8881b177420647618ed61d829ddc2d70ade19b28d3c1b9234d4ee613490d0a76305cc9d851d5a3aa18fa9dbc4f50b8d4ed63e5872f05bd4ece23b9164a193177420e90c898f331e42fa47978f2e437a9d8c17100494ebe15e815a8c6718c431984d8a5a3003496853ad8a9e34b29d5c241201d4ea61f58d74a74f00d46948302a74b1a149d1c5dd0c294e8685a83011a7d33f600b81068607122c24383028673122c243853906710c06245848906010cee1098cfc8607021419d416b80960c0a043c78f010e08ac0b5868aa24b167412b407580ea44929cfc539067d4e763728cc0a7371d149ccc6ef19814e5e2108070a477452491d83fea2831a1c8a0536181564d82381c1d30e054e5616a85df0cd94e4e09880c1832203022f1c5e308253d9e2d585a70cd93d461f08f509d570f947b34e9d9d563a241ef8e9c8b43141c100459f8b42167c33652ff8cfa4bfc16e519385561a0494a4d058156464a681cd051a0606ba9c8c56503ce1efa9c7c5db0bb21362365c2ab0d954a0e0e09282a02b402480a83e51fed4e360e080a90d0215748c8538b8b9a17ea8e8c2bb23a14e262978cf4a52b07040359283a52a031a365c06b24ee1b2c84a45f78222173433e82dd0e521b1c3b187b5187e4a0c1f485f6a2d704448b553878cfe4a229c2c34d07354e0e865870519b14e0633c92890eee1de43da87a50be64dfe3288580a6fb119c631537b84a232541048d7880e7079c14340718bba104a000c073000201c29b9c0ab26e541fe1ef83eb20fd4de60eb823ea6ef07048d151ffa3fe0a6a9bac1c105bd4dce2af857f0e0a08d29b0c56524264d8411a5371a52a03129b7c03703be1afe35f8100a6db41341f19040a6d7168c1ea53698abe1e1a75dcebb20a94d9e2ae91a2a6cb11742dd8a26a6c7150c1a953618eb21c229afc19d1865481633f9204a6bb063c1c6535b85560a7c51153338cfe19d45cc530d9a7617ca68ac4e71a294bee2779332a5db19ec97652e383764bea65ac67925c50aa61548cb4a3c315948f0425d8bc2097289ac5e72269403e288900ea487122c921522d85a648b2913c2d7244d042e087810a87334c341cc5349a6922d0c9ad8b7296870a7c1568b42a6b70a9c598531ba63645229acd3590426083479053599eda08147d353579f3a08147a94f619ec24d649ab8b72a6b30ab41588a328817102c1ee5357855629229a1c54106a54cbe1858cb8a65704e436582d89f5701549974175811a11140ba4ebba0fe0f9c7884eaf9d5e4cac7614eaf87ca0fc475d4e5b9cce396c1048eae9e470ab452b4add82d2059c56e4b4ba6860a7c1568b4a9bcf379c7918215040e3eaa9aac0ab19b1142e28581fca6a72cd41528a3aa6a32cdc1528a3c8e0714fc381877ca33319fc8cc857ea69f0afc647842aa69b1474860534b94162b8c1508acca6932bd457182a3159937ae6f58f4b2692376a6f5d34b269208146f5534b9c0e081c7cc53498422082c79353479c4e37941048dd49be7440c6f951e9a3d23ebc7bc82071c6547a68f48ddb041237aa8f4c21523d1468e8d191b8a68b468c16c534397260a9c59a534195ce2b441518b08a62707140dc8a66a347468c9894e2387d60f7c7114de79bce375c1048e2ca67f098414d533d9cae081c732533b809e441299ccda7041236ca99bce57041e3922791cf73041e3c8a34ac69503b54cb60fb82be9ec3282c57a82af15c53c7e7b0820f1e3d47a6793820f1ef13b6676b8ee107ca3b628a8cc7f23d23342702d151112207144424de989c6424a6ecd3351bd237646e3820d1b9937a67028213040a37a2702d32d1c094cd699a8217041608447925335a66a3c641078f48a66b08541038f96a667139c2708f78a663138c27484ef20a54cbe28590e2a65b08246f0500d89fe32c61048cb09b7b36f41f883e7201936f67ff83e91fe936ee9968dbb1b7a0f946e2532da65a0fc41f38e22a65b385c1f48e0ca6570f9c7b453299eae3c6c1078dce9bbf37dc1048ddea64f3d4475c83e91eb509c61388156a64b38047a282071f294c8e8ad8ae89f0b3e1410782151e293e1679882071f094c8627484dd1ed94c7e75e812f1e8941d6824908b07ca41d2979c5af25e54c7601b8dbaa617139c0af52dda6164b7298dc67f21d947ce0dc91f2a1831a0486091baa633497c9095317883e43ba970c16719114b7697092dc9dfb03b41eb4eeb9dfa0f94775531589de0c92989c6810afd45168a29197a32e15f28f8c67f23e14c460e2930f8d06127c8018e94a61b0bb4175832ca6174b840de81b713f54c26313816908ca10ca390d2650e4247e2983c19f034e023c84e530583864c12834c479139d) (ReplayFast.packedGroup 6 0xd541a9808d099e102c0d740dd81da10dc77e861f080e133c5f2406d86de036434e8fd901ba3f3c3a180d906de3ed41b780d90d3a3f640e880dd1f9e00a46718ce7010601b40d6939d1e6906b602582e9216a1a2c1e792b481bb03641b7851e80db012410784ff0a76020c0e982e90052137463d87d50f061b84351878d045e42a434d806d00de149465280dd017a06b25e8c04b09fa0ba401484dd03a6020c29d87830dc21c3434d83c725691a761b780d90d391d0e6058f34810f03641b780870de337ec1948fd4810f03641b780d106ba0dc47eb84a7010e0efc12480d906de0da47e883931f9e0e145e887010e8633247ec869d864e3f52043c36f01b2021c7e7851f862a3f52043c0d906de0da47da853b0106074c2c48fd909ba15d401481b119c60b9427e804b0a3e083c3788523045e08c43c690b50d16021c95a8cc90226490a28fc36f01b20dc47eb85891fb213741b48fd106ba13f403082ff065a15d4253869d0f1a148c28f82170bd63f3423e8151086e4d3a34ec78f216a1a746644c0ba7364e74664878f0d392f965f281ae8d3b0da41b780d926c21a725e8c0d906de08b434eccbb1f69100e7b383da8647022c1cb8354859710f49b140d986d20c747f0831d01b23b5418e83711fce0d748be831d063e460c2608bd71fd20c7419082cb05ca13f47f28fed1e7237f42c9939d18f63eda165c311063a3f7206cc35d01b2003c17e84f3097e00741658369063a2f447f440d998160b2c1b4837106460c7416580311e723f940e782e901b21a741888cc11fba012c0cd86e501261a2a191d12b1876100c6198c450c3e0c8c7f14c4586463fba61dcfe10c3e3f9a619d12b07ea30cc30f8c3b1e7530ce79b8c331fb530ee7ef8c33a7364ad2605c2cb06ba133c26082fd001a0da434e8bd186ba0c4418e8fdd1e723f841ab939b070a332234ec31f063a3fa2165c321059519862d1861f886e0f6a165c31d1bf90aa6054848b0e521cb436386bb03264a34098425f8bbe47420d6c10f0c3e0aa20cdc2150d3900160028cef2576066c6b98d6104d20f846c1419b800a33bc0d481ad0cc2066c0d182d50cd6097c13382611865097e0028cef181604b416a85a504be003c1c090a6800b35fc66d8c951876439437290a50f1e302c0968bd104a20b2c16a8083220633141188c451af24dec27f800504f24c0c1888d3c988b302c18f812c9867340c0ac86190f6d30ae139831a981735fc61d8c95179f00d41b784e718ed16a62d4825e831719cc5f740c9846e438a061c0c303160322597c6790e521cac3da87a526fe17ea565cf6b07de3dc252dc19b0352055a528c0a925492266054925317e510d68c09239086921c6105820f0bf520fe8cb917e83130624062482783ce029c2af87bf23ca031a39ac5df0c391c6633f90ed270d1b3e21c83d48bef36f476c4501904e209401244b5826e06f491f400785d6001a06fc0df22490b063338fab05310ad60de85f68567139c27084eb212509fe7fb900907ce3b6a13ec2ad219908ae52d82ab172d07be26384bf0a6107b626584c30a6107ae26684c50a61036e65c900f226901362ef8296800f12841b340058066076c37686e50f1e074465d82c1058608bc0038005049a09fc13e81eb0d3620fc274803303b61ba486c86ed0d5e22640268099036a437c0c986730f11013604e8371256219dc441400594c62b5c0028371159606dc3d786772171001601981db0dca1e3c65d822f0a7613a437490d90e16429437781d10306437c0da867301b607d4002804d14a21b8a06dc4b50a02095c3c480db0325001e01981db0dca1e3c65d853b09d21ba486c86ed03a21f1c2ca80070f0207bc0f684ff0a021a6c06b8a630066076c37490d9045618e495386cf22ca2b2a115c4e9167643042a840078066076c37490d90f8e1b9437686af0e16001c0d5827f096e08ac44c8639254e1b3c8b28882845721c404d88510c724a9c0e087250f5d04b616a82cb04a22f3c0e88c8319a630ac6958735006614ec87291030dca1bb4118878f0e1608ac0968d31056a0acc67c826d18b2035c0d5827f03d6079c34d84b7907e220c44c817905b218e495b42b38a764394372878f04561ba486c86eb0e321bb4357870b220608bc11884e90066081415942b5825a34c416a8ce5237a099c68b83e918b10ace29d82c10586165413c8257000e000c06d86a1056a12dc0db81b3056512de04d81c114f904b66698d2b0a7630ac39a8c8321ca1b943c7822b0dd2436437587190e160944881822f046213a401981d1179e0b2c16a826904e609bc6728c5919f20b0416180d7040a09e412b84b70b2e1a2c02682b502f204b49b742b583261cb43c482b5167646e42a842b58cee19c415a4a518b2e43da299c1bd038225ba249c53b0aa9124627f8279041a14943c690a50e1607d40018256864b074c041868a833b067464f426b83a24cea0cec19d181609ac1908d2284d709ac6c88d491ace0f9c62e426b87e20f946a78c6a833b311401981cf0922123c192826b1b2213b46788a511ab63374041819d03be1b942498d2305c61a2c1f280d307ae359a249c03303be1b940e7848f09260dec1a992310a66359c1748781063e32fc619419d833a2cbc18f8d22965f337404184ed00662cbc663836f1b1d331e92487a6965f124c10382150066)))) (q (q (q (ReplayFast.packedGroup 6 0xbac1968513071a0f1c42f91eb10a61c7448b485f8d021ffc3f0855d037a44fa429d1eb00d620aa1e3c88b23d61f9a1c6c2ed05d60cb43fb86810cbe0eec1d283af0a26448c2ae85810f521aec3ac885f0e3a214c3f381c1015203141c683c706d24122429c21110a5217e890888890a70bac1778f531ebe0d8c72947f78cbe0eec1d782ed05d60cb42c4892310121c746a682ed05d60cb42c4889305da0bac19685890cbe0ebc49183bb10121c7408681ed0b1e24fc0e087f69047046c15d91728fef0bac17790671a6a084410390d705b20aec3948d7d11911c7617582ef1c1e386c1b08e288cbf043417682eb065a162432f93111299197e17682eb065a144c2c4865f0e3a0ea41208931021a07b48b78891115202ac34090cb0f3e1eac879872f19b2231412f88330f1706f415592e88e3b1c74340810c8e3b197c086880505da0bac19685890a260bc412488911a0624c42ae80a9271a47ac8c98581053a084441987a90f56056c36b872f01e6219489b8cd722ca2d9a32fc67f0cbe4bdc086465f8cfe0bb4175832d0a2616243bc86b90f4a16042be85570abe157432f871d07520904453471d85d60bb417783bf1a060e6c45287ed014215342a781c3018a30841b790328cbf19fc17682eb065a144c3bc87a50b0215742af877f0e5e0e74453845310be335c49d447b8cfe4e1c2ae90ec876f140c98143a39f36412c78483e720ed0436489810d10a50e860e180c48407070c9369180821b043432f88fb040606d41db420391a2080c48586710fee04341d0845311460b4c442865f11f623943c5871d2526092c3e6816707460bbc17886dd0212208c4788115117223b4479847b0896198c8b7829a91db114c45182d30406242c44286710fee04341d0865f11f623943e688d102ce0e8c36e88ed1046119496a48ed8cbe23ec1cf810c91cb122c1cf88ec881f0474207482382120bb41788c8f081e22e408788228fef18a4468465f821a0e84101890b0ce2221424281b908e2460468b87728743114c451855f0aca240c1d088ec8747114c45180a701561fdc1d188ec8407239447d8471037219d4229801b05d6132c17888d102ce18a48c091890ee61dd438d86d12526160c32f824b104603cc1f483f122da0af47fa8203117209e476448e5875e04321dbc3b70fed04366b38d6b11ca04341d6890291cb23ec0dc867511ca11e422988a311da46043b987750ea61b443d6921311a246a41b492a09ad7359c47d81b90cea239423c87f723021dd43688d0711a104364728453114604341d487f69acf23946b383b91205359e22988a3021a0eec3fb44538482114a6b0c6790152157428e91909abb0a2c1004d5b83864662691c2ed05e21214244848b126220ac496841b1a45103e17682f10836103a6a7d337042a4cf26a6c83500d6224a6a4c2ed05e2043c08888c5191e24f269ec67b092d34c669889510cfe2562698c6790cf62532695c55d23e11dc623b846910c91d568e387550ee1348e08e840e9a0f02648d44cf9883a1774942488585da0bc42e785cd1172323c47844538486114c44243c781520d8c1b791c721ce49fa089c113078e0ff22c7c2ed05e2163608e841f081d114e68188ed0fee163448984531a0e23ec1d78903122619cc17582ef11ca153c70a8e1d24fe0d8c3d486bb0185114e48189130ce6163468188ed0aba0bac1768cf90b1e10941d7832d11ca144c0f6854f0b0245043d084530f5a4a84468458f8fee244c4818d0311da08b447d83bf05d60bbc1c188d10c52070c339855d09160b84229918123321a3442987730eea152c28b92710e424a9c3d687d50b1e444a2c6c7f7227a16344894657813232322c6c0611206340c476855d0152122c17686731a0e23ec46882cf0c52348c2c68657121617242e68d7111e1348e35c80c7036a214a2c6c67300c2340c476855d09160bc42c684111a4623c415d88b905a2175c32b4d038ae2340a691c67305e210444788489085201842ae8d0711f60ebc19588e50c3a153c2e4927f0f3e345e95388d09a0f02a40e180c70d721de493288528b1b0bbc17886590cba1a1c68188fb122623b40e180a9018e1ae43bc917f0b1a114c22588f29a070bb417780b5073533e63fb882300d62212678c2eb05e233aa677d07907ce3c2a675d073208a0f948424ce9816a42f2673c62719c219c42dd876925593396297841d2749338e2a79198997f32fc5784cdd9a6a3d8a66dc4771539334e8fc8b548bab175453346078c0e1a222e2c5c50c3532fe53491c915ed327e6c9836f188d32561b783631ab9320e56091e115c931de8e489768b6319642d84acb95963af2635c5c509ed31767a98f6507ce3af262cc6670cba1872622d33125f63d6426e8f5698773db42f78f70986735348434c0b85ae02b404681ae97cb3c1c1f8908a8e8714342ee830e8de300e417a46b1806a138427f8cea8d47264c15189908d3b2b9c1518ad08c133dc41398ebc8963395c0bd8ec0884300d4041809d0d561ac43c7873b045212c417a4411823a177421084108a3f141c1174491a1d63342205c1c324b50f3e2e681110aba02a41c6860907f908be08d90a281bb165424840d98bce4952043c43725e501b61b780d90de21a74043836f01b204b467483711fae0da47e8835d00c201b47e98437064603b406e832d0726) (ReplayFast.packedGroup 6 0x6c010801307620e9c38b850100d61fea3f0c81b00d61fc238bc40f10f2114c3f0806b100220143f681bf08ce079c24c8717250d1f8641587e11066205c0e18467272246bc24c4879881e21e49be883290f3103c035937d100921060f48007084621b42078813112621e4448810f037e0ec4444846724ae03f4420487d8d0a2f8a436c0070572113417682f1191e103c003886d021a21f441a893f0222108c4a68683213e21a243ec10d10da11341de840f000e108c1d8887d11224df4444487da27a001c297824322de3762439c2690c2d21b6086844d10da20d417682f1191e24fc08881e900c2103c0de81390d8e1ca43d7895c90db001c41dc5df2711113642d80068897175c225440f800e103c21181dc881f113420780070046006c010801310760774214881310661f840e183b1074e1404415846709321dcc3bc90f30d72103c05480c704163414442483b800e20ec42dc42903b920ee207881310661f8441a9387038619fc3bc91fb0f4a205c681882b05d61574927444d8776043422687df800e01ec21481e8889b103c9888832881f11341dd840e8ee309a4091444d825644f4226462599f2001a226c1e9000e108c207c10d055621f4448916910810bae054926885c3177c14c4285805e0a12003c007075e0baa003c2e1000e2352170c2e1081e0434156800710f9103e08692c1081d0bbe31286230f050bae175800711a50bae17084d509860bac17785c7081e16ec1e3440f800e23721e3cd2f1d3640ec1b48e88800f001c1e3847305c216ec26a84c30b8e008c175801305e21dc43ef8a2719e21134083819f029605348b9840e8fbf1f7c25081dc8fbf001c1ae84828ee30bc400383c708e60b842dd84d50986171c17582ef0ee241b482883631d391dc6003835d0901001e2078007075e216a207c00705c20f1c432810d0c52071481c43c790e6001e08682e1000e0f1c3b88955037219ec20791810efe1cbc84a82ad11351dc61d78006881f11ac1d78954878f001c1e383af0ee10f1e26a84c30b8e0b841e386710c5216ec31f87cb0e5e103c14e81870219103e2dd86710c5218fc3e1871b2526092c13a43c78c520b8433885bb0c7e1f2436b80f322ca0432003c4d50986171c170802305d6004c17888e5000e12041e386291076246c3ef936519ce041c207891890770f1c31480070902239426a84c30b8e0b8433882eb05de0bc42dd906d20fa414431f836307ce4bbc3e443c7800e120447289490c5e21b426a84c30b8e33c44a4802300260bc41e38107107603f4602841712890f1e26a84c30b8e10946784007878e18a4003892a878f0f1c47288d8800f001c1e348e588ea11dc49548d985c2001c49586710b7618fc3e5872f19ae04321e3c3c70c4221b23efc2e10fbe247a436c48305c20bac17788e506ce1f7e0dc903912551f760de92e88b7f1cbc9ba444b87864802170c10d11da2544170892708ce456a1e3c2ef05e2120c2254389a166326a170c2e1128e23b44a884550fb90b8643688ed12a2258423482f105de2364314842d076225641e38d3106ba1f7c17082eb05da06e48a981670ee61dd48c492411a261c6c3a986d10b7e16e42a391f922c6077404183e907e20e7419390412062409449b8389241123b61dc84d509860ebc47681e90942171c493895905d60bc44b084730a9e41ec82783e5212123b619481dc91cb0bac177838306ce247a468c1c3230922f685c8cd691730ab48e448b18eb21c8c198935d2385228e41581111259001e17582ef000e09923fbc0a9014e1fda0bfc16701e605fa445c16d231d2216121881690bf4bd43ba4853833e0562425c67725051ffe34085808fef24c468188a88fcf0d8c81647dda2b604323d5ccab26e91e5e1988fba8e3b189c33b863e8cbf462c94941a5834a19b2304c4ef224d16662ef82948b1f1e3c3cb43f780121d341a04265a0ce099481983691d0107761fb82f105d6317407983f703ba0bc47b283e50c110fde0ee8c7f0dda1ce466882eb05de419c132c3610cbd07761758f5303ba099437283f721c200cc74043f785d63d4c0f484e30656411a132c2eb1ea60994274904884cb0bac17790330f563d4c0e782f1207a0bb481382e107ee45bc7ce93570a063fdc3c085930b3a412c1328fd487ef1e3c11683878efa3efa0eec2eb05de40cc3d5810d039e0bc481e82ed204e346c68e81e900c20b8438e8d03048609044458893227a1f9c1c383890d02163c0e0938d018e223427e84e30d660fdc0ee87870dca16643c047ab8a72412238ec71d04920ee4448889b108211c4702471d819e07a232fc36f1d2514d629c83610aa50f1e2af855d126e340c458438d89ce154c86d87a6850b350403741ed8cc6196430c41e9821a1fdc32f83bb074a0ebc17682eb065a144c1c6858f03d20a748b9910d0212046c0f687e7038204ac6918681059a0bbc178888b111a21e42ae80a90bae160485d87a90c42064c420845115b907b608d84cb053e08bc45e87f10e3a212c10580991cc507a632f83a5071a163c3fb868107760ebc17682eb065a144c2c483c703da208c0f487ff0aba16043d5872f21a507a634082e1038247ac97489170fba24b445f87290e5604542eb87630e2a1e941ff83fd050e0a142c0857d192207a42ce85350a9a1b6a1c6c7f70cbe0eec1d283af05da)) (q (ReplayFast.packedGroup 6 0xa741dd8869118622dc46691c910912106175822d0492079c26284cd108214c41dd8869118622dc46691df10912106175822d10820922434c1d903ae0ae42cc486585d608b41dc824890074c44401485b85d60dc41b48c63242624ba42bd3111296253c869851d165d2116175809919ed21060eb8072906b091c0f58072898707640eb91590022006403e8dd9098a1664261483383b2075c15b915890573e146ef8dc8904b06f4995481b81b20afa40bc2511942083464048159cbe082473b41a583460692404c1b910111e5e2308796902719dc95047ff8abe1ffa3b5c363274d1b3e0e2876a8b5716ac367433b89c60cea03ac11900e914ce0e2853290231a0c99940b1800e08b417580b0901319d492041d5836645e2085c1d50215160e0d98582900b06cc56a4801853a07640eb82a5056222dc2cc89068ffb044492847fb845a09223fbd15910411fc64678167109d1f868ad884e8e07213c23888f68d4318a446742818e4a43cc39682d3014e07043df82810325166e33b937519ae1f8a112c2c5044a0b1a118c2310f0d13460ec81d705be0b6c74a81bd053a223c26888308b1f122492e456d8e5a1d64909447b806a4ae2112c2250d410bae2c782eb08f623da268c29f22b2230a23dc2cd0b1e13442b682eb125e122c120880301520704121894b0d0246e439687250e561aec3ac87a50b36223a175c4d104820bac3f281c3261e2202175c4d10ada076400c81d700220bac03e847b1bb20a746ab87f311d220840e1806b1d7e1adc3638139021e044445b80d911dd0bae175847b8a26162498884d10ada1fcc474847b11fd0bae3f0842903ae1fc46ec829d1aae1fcc0e184d10ada23a438188ff0cfe4e1c2ae82eb0ef20bc48d547f189a215b40eb806106524d646ab87f311d2070c17587030cfe23fa3f6c20b1e411f863f681d903ae1f8444088951aae359414e82a31022456443b47ed898a130e26684c28fc313442b681d70fc2376414e8d570fe623a4483867b08161de43d2919b048623fa3f4c51d0b011f862c784d10ada075c030832926b2355c3f988e9120e070c3818cb505d51f7e06c842a8f5f04749cb4703848613422cdc0c703b2075c2ae8bf324fe471c8e0858105ca144c26e8517041e3e1478b87030b2e166c3c3476181524a0a3aacf99203a08247a5458f875e163a398c1c125d11c5e15686258a3a004a2c7c4d10b1e0ee4312471383ae1b2e6a793391b4918961dd856d0c491b162ae91068c4b1894403893311fe219c054809923b619dc4ad46258c4a1ff440687e30fe615742a791d88c4b189442e886f109e153c361c1c126cd189604c81b50c4a15740548a510316243a312c9391a1e23a22c7c3bb0ff2163c42b892909a215b448a855d036a02a40eb88e1110e335c860872d0a26147435d89251d7e48d499a82bd104917d615592948b1f0ee4490456d816a15c49bc45038ec21f1226ac3310ea9134626888b2826f01ac09b44d1913e18a44228167114219dc26884d5036e15d466b872d0e4a1c9c36b871b0f5a0b1c23b84bb23ee1f5c280c58f19751356268824709aa228442287e9013222cc33b92e1113d135623a884489a322cc4508845036e13543d787290f6a13444558681113e14042818815056e0af443a889d115e14742e785bb0be9140e45081b70f5e1cb436b81670b05140645081b70f5e1cb436b81d904ea03cc9d944d5908a22cc26881d9053a09d444f816701e622840db8477195d134642288a1115622cc2d98681113e18a4265c477117904c60dd806b0261130e2c4853088a706cc3629162889b15b411f44158cfa4a0a207c57125b10eb60dd939285e3083c10a8f2085db0fb41f3900a84d719dc85c82da848b24a448e8857239223820f4c50304d5077622f847708d62f0a086c1b9036e06d44e14023836e06d43f94021837211bc04c91008037304416c40138d0244fa003c01b021a077400384290846004c20788331a9206f497487290d8e30fc07e886480374c4408640138042006c009886d0046043431281e9075a09143ef83bb05e2231445481e705d90bc620781c5212a1ca4363871505e223048e5881a85e3103c26a84c309a2132c178882d258a205a178c40f245507a6003844d227a07a4211931110090bb6207800705da0bc44988d050e0e1b1c38a9287127a10442ee8415106604240de813880e7033c6ec40238042202443688c90036004c20786250fbe0eec49f8835129a175c08a92770d861b1c389872900460a1a010c0b90042113489e402383ce22b439884528043006c00980210046008400381e90852108c312801b0026103c49f894d106a175c08a86cb24ee114c36188ad0e2601ca011c00703d210a42118625081e0ec41d380230fee24f4419811503764882011c40f03864c442298023114e228c41580a7243e49da011d31108a6070c75f86b30d7243cc3bc93910932119c4524021800e07a421484230c4a004c436840f11922304462881b0222070c93b86c9074e1ae475f88be8037001c42d8013003644f4420401b881e18943ef83bb111a204c448811124ee06fc363877723c6226a009c00700c207a4214806103d221b420780070c4a108c4208013077a20d44a68b49037e0ecc491846724ae03f4434401390da1f84009883500d62022009c06103d2001c21186250046) (ReplayFast.packedGroup 6 0x26486a44af818a191c90a86b2816702cc01143b7856e48f21d5c169037210d21c6c1c3230d0c1636d830485b711b467142c38dea0eda127c529095e149a126c5f907e61d743d942478a06112a003c0070c65091600393b0839b001c9c7411f800e4c1a080c0072501026e0038e9880fb001c2b34067800e047a012c0072139008e0038024803f001c26c401988c215742a786730c4e22c43e4863c80230064137801f04ee006414e802303b2075c03382bf04da04ac0088f291f1a399c7d98ccf1f0e3b4401b90e501ae13a429d86e50dda1ba43c786c121b23314080824f058605ec03e890704d6257a03ec2eb039a173c03e87db121e1e043388563256101f617582d30cfa0b6c135872526d21542008c2450032007c13b806704da0afc14e802307de00442e785bb10de243c8b381b71ca2254c28e83b912b5004617584c503ae0044483807d18c61ca4392894f0e2a43cc9438d05128224d420d809a848b0064033826d053a008c0eb8ecf1d6638e4762853b21ca1b94374878f21b233143e38245120e21ac94c807c848b439437490d909ca0bac2dd855110de243c2af934c80e74a6416d4067803e0064011807300cd08c62ee924a80e70a7417582bd00e608c4407886f021e06f48ba82d910c61ca4392871521e60a1c682865110ba0eac64987e2846303cc17584d7098a134c0eb84cd002206dc16c87290e4a1c5487992871a0a03f4416881d107220a4314847704d6318c418841901370e7c17e8eca80e7208407e884e80cf17ac00f8019053a008c0ec81cd03ae09b415e8ecf1da23acc7638e391d8a439427285950066163c04186e50dd61ba43c7879d21b233142e087c7049a18e403987db1042213c345810f00ce114a039c01f00320a7416d87290e5a1b1c36b9165101e026c0878130803f006400f82bd003e006401181d710d209b41378819109212cc118838d01fa3aca00fc019004601cc00f826f04da08c2039c023003209bc13684b2803f006414e801f120e01cc03ed0d305b2255c0e08247101501ce00c8907053a008c175822d0e5a1c943ac90f31a0a24d41d483a500e6092200fc019053a008c175822d003e0924136826f096608c4432807d09860ec412244c386e202643f08862846307640eb8e491cba38e41188e66896707640eb8f271f163b3c7d9823181ae1dbc2ca84b280e70e9c1d8885b00e501f640187f280e70bac3fc88e1122a1594649401f83ae091c0f580cf0e2647a41dd83a9048e006414e802305d632d400f84d10e5a1c943ac90f30766216c6828914803f008c17588ff11d23414382919a8033075c039883500e6008c0eb801f1e3217d400c82b1055a07640eb87f7116d006600c81d70022232c405883300fa20dc0358dc6803f008c0eb8073098608c42fa8f9909d2397c175822d21ca1ba486c824903ae3dfc00f84d30aea437c1ae83691f260e9c1ab45f5854e0a7c48344c380e6075c41a4231898601cc465802303ae22dc1568e5f071a3e62039c1d903ae166403982310bea22dc15586a110920eec8ef88c28beb0bac11688b704920aac35085f510310e36274803321ca1bb437488cd109222dc45a86af21b2335c392871b23f20e3405c8247060e153c463438d85d608b43f7838d049108c603981d703b2166401182eb045a3c647bf8e5f1f3213a411880b921ca1ba4424824921b20e3604c857521bd08c60eb8e5f1e323e643f7858f071901ce01181d7046201cc78c8f7f1cbe3e64019858f060e0dbc7c78321063e37622c7c6af0dda43921c6c1d71e3200cc7bf801f09a60c1c665835d1f260ea41ab407384620a7c3f9890f03ae01cc42782eb048e23fc2af851307761c0c90288f68463008c0ec81d70462163c3128f151e2e3c9c3ec832b06420c647928f1b071a3c723ecc1d701720bac11692af1bb11896118858f0046075c10886251bb237ac5fa831f1a2a378a312c2130b1e008c0eb832b1f5e0c845fa8d151f41163e01181d71c9208441098da706563992118c02303b2075c7c48f7f1cbe3e64118832b06320c847cb8f911f1e0e3627e82e51a2a1ccc3c78c7b049e3312118c02303ae3e647bf853b1cbe3c6401982eb014e37846ec8215063e3e3c1b787d1071a19cc9c140238c4a0ef417581e700461a8411882eb05a607640eb88cd11b621bc40692e3121e03640b380a705b2250c2c7872c8d43233441988388047189417581e7048e008c11885f51032208443482ad106d17d62ba81cd10660ee43ec8849116a1fbc90188c284630aac40040238c4a091c17581e7004621a445b88490fde166c39686bb108a0ec445d40238c4a091c17581e705a607640eb86a1046222dc42787f30fe2208406c8023014e01ac47784890ff908c617581e70c4a091c3508677046220dc40580a70be908c6312824705d6166c39487b50e4a079c350867703b2075c42080d90462203c4028860846319dc8d2871b05d60b4c26b84c509a61334416881d09121734314823123f1201608885cd1009210617581e71092469440c46a190660ee445b8849119622e4461462585d6079c116824910820a7443686a1106622dc42488c7119606dc2af86248d430bac0f3886d053a0afc1dd86a0900b21c483846a183ae076406c82eb05a6215c47f890f109e208448388ef11ee157c33c86a10912173488e880490db))) (q (q (ReplayFast.packedGroup 6 0x24b2298c4c90a6124de1ef9076926b2afc1508a029267283456782a115c91e663cc934a92630abc586492f973220245ab492d953e2dc45d691c9176524ae54f851d154124a60079138924f14744e949258a3a2a12491cacb22a223c2490c77d215e32da1d5c45b07550e7e237839e8dd7079437542a983760aa21fbc2e707ed1eae0da87aa923f00bc66344b9819e0bc20d6c4b90359247633c919a923711bc9024101a5660402294c4ff0a51246658a8ae303ce2cc248bcb730b762dd248ac47508e62ae2489c2b1138d243e00690ce921702dc0d749079da60fc47e448f1a08a412c1f78ee891030ef400888808f331e6447848ff972a11cc5b748af915e228a44bc89711fd22be457885c90830f8c4209042915f22b44578c6315b247cc53348af915a22ba481c2af14cd225e44b82ab05622e4a47fcae716120abc50748fb8cf62e6a47bce7f211523ce1b0900481d703ac0d748f194660a7c51048ef91de0dac1b68c4a91df362c1b78c4091db2a4c1538a7c91d337fc1b78e0691cb040c0ac48e195b22b241518ae0917b22f4520486190c2285246ece5306d23d7a46dd0811ed641740cd8e24910301f444048d988d22dd246bc8d71b5a0d846da48d786de0d8c70e483d944e20f48b087da91a7119c46948d581da100a469c46908d62a8a467c46d08de2a5242fc67510be4602466c08d06a9232e3f190e285e34d1c1788fa7040e3db2464c1050206008a463c251118e082c1028bde918f09445f58207190123167a29011042a3802461c211040a3792460c1e503fa1bae12886ea811f067c0478066915b11b445648bf87b20e8a3fdc2450ff522f657682a5167522ee7019017042a3d1a45cd0f31169094e12981e0916f283c57382a115a1041e07181068253014c09448b583ce3412459c46b08d229ca458c46b08ce29a2457cae716122b7c536867d25c10ad65888a1515da2c1415782b48b8f167c2e348ad88f229b2455c0391c6d22a67c78f3f04123fea453c20d04263c6a40ac8151c99229656782a315c9228e65f8ae2914329c453182a314cd227e22a8ab280bb017408e830e913b3c7c6e9489b85620aac54940dfa296037a0f4c2e503d1225e7918a3a912b09bc30a489396164c4457648919eda085c6ea488f95e24c44571488d95ae2bb41518b109113282c5788af51aca2b8a443cbbf24262caa442c3e9204922062a2801e90f72b7c3148b0a90f319e42fd487789d613bc9858f7c8cbb098413680f08c33199c32e861890df198c4374875839a1852438c47125f121be2a285e090db0164187486b8e0a44aa434cea10bde3a92433c7e303f50a6699f829890c7218c4b24865856e4772431c2a1132121861508ad690bb29cc5768a1516222c2c9678af690b71bac1004857851619b2427c1cb057e0a240d7484987e23b0214dd09b053645c2422c04b09fa4412420c3ed0fb520f63ed83f1144d00860c7802090730fc47524837997a01ba41ac1bf12d507662f781d890630df41df482d8e0a20a6076912a90433bbc77c481d9c7a39141b08e3e903320641f683ef1ffd20667fc83f12035205e1f58edc901f2af42348ab68bc317942f0801e889f0914227480d8a8619b2301cbe52091055630186110cd9051e0cc81a70fe6055209fc13f028e06ba06ec5ef09be037225ec4bd0401202e2878d5c8cb304bc76946178cc6196430b4129825206ba403c39b077d0fe60a78141035d06363bb87730ec61da41fc83fb0c9606342194307a2360c1a402c1a1034e03c21adc00706b5200e04681ae827b0234045813c90032c645bd935516690d6e2a1835a888f111c0d247fd9c9a3d1c0bd8eb68ff702341ac47f9a63249923fbc2d5023606ba3f9c103020a02c2138c27102b91fc656982ad21e91fbe0e4811d25f91f96058823e8fc7016c02b81ae8fc3456489a83d88fb71f6c3f08f0107d63b9a3f0c3df07c23bc23edceeb1e191f6631493bc8f8f0c641948412833b4c7c6ea4059833a01623d9c19d1815100e0ce8402828706740a145a9833a16a23aec19d27751c4e0ce8efc8e0b06747b3459f833a167a381c19d272904f60ce813c8b0b06742c240ed833a03b237ac19d244d014e0ce8052847b067411e46eb833a44ba36dc19d21fd1b060ce90c281c70674071466d833a19b20d7c19d035d1a8633892788c7b059c31491d48c730ab46314633839a186226cd27509b118963438419274512360f39360833b1234907819c8bf31b9c34887648a63130429845f5a39a090c8a7459b86de4c522c7c02d0092081c03745678e16037a2b1d22906b515463778608891f26344c28459130d1236246848f03ba154422a845d15711546247848d03ba2acc2348ab08a5300dc658452780ee008a281d2e7150d13661cf8aa308b22a6a1cfc45b08e22eaa1c4cc67102d0a6e13793b883b34ad410b8388802300443f2887b107a225c4408cd70e5a1b5c14d88870ef60764932839f111d135e236915a89a7177430c44d18cfe1602266c0a707190a6e0da84791a0d07660ec82eb0aea1fea140c10f02220b0a0ecc1d9262213320ecc1d90022223a0ecc3b91266256c43388d70c52059c47f880710ce06d4175856509160b4c0ec81d70cee166c396872519521e1c08485c905020a6c46344cd80222202262c02502ad016602e8058898714b4295801e8967) (ReplayFast.packedGroup 6 0x2c649b98b7a9567147486548d988ce23623efc7df057d2a8e55c845d15612a6e6ee8f7b041e3ca2542c3eb07be3da2540c0990185062e2ae818a944f0af40584a21856e02c250ec3e1207928366d282171cad280e1b1836f20dd25764f38099156d179e15689fe8aa7049c2f3890f191d135e26b8552926b442c70a83711b5523b610882171ee5125e75d915f1dfe0f9477642c3800e114206dc2c3092e10a406d48a18852056a24cc4991141227e533809913251f8623b8a6c893323b4156829f15010b0e1dc895d126a0ec42c480db0486125c0958483111e0c5424c82770fc2224c456889f058638bc7d6908d1eea163c65e8ca485870dbc7e08e11209a3e7c814903f05860f145e8489f988a3a0c7538db11d1e227c72a802f180d264657b847714d124d61d885891bb20ee449a4985939211c44bf497391a6336c5d84499877a0ee41d883a70931258633d85f292bf0df42414951828e08fa489c5dd2261227e2398ea890e7131c61745ad8ce216b224bc3b9092d1756489889e892f162424b86850baa16642ef88728bab25444ae88b726220ec45718861116e4c44441887f077a218c0e1846d0ba925762c48dd892a316246ec83b1126b228c474c48306c90a9647482ab054a2cb2474ca2b053e2872431c863132517561de857522b647f42ea8992915f14ec4ad488986de384240cc993133231dc4cf481790323b5c40b8ee090bb23a46d444d7a1b60bd224bc5891bb20ef42ba888906ba217496e88ad092e225c44f84d723fa21fc49a449786ba217445683bd092e22bc04c8a6d1aae299a444c5891bb20ec444448f395e22bdc534880915b5023e0d3808e86cb25741b2836d06de40621b2ce7906d639d21afc35f06ca0dac479435f9ffa40641af9006926b220c2eac5d515b122467fd8dff042a3cfa06dc0db0b121c0e19686b18486403a24bc99318c6266206dc0db092e16244a844978d62036c342858918b2445438183b910c2090c44888b70cea11a424b87730ea60cb41d382ff1266320c8f0893481b70ee4358858901b622440ad8243077a0e9c1d8849904ce456224cd3492682228435188b12626026424c90a112bd036e35882430b120ef444b87b701b6224444f81c3065a0e9c1d882ff1112119c24c87770ee61d8c3a98265065e326457c8aff22d628324afc3a12516029c56246b18b1215d435843659ff20d947f9495d9ffa3fe41b88e6e92b713a45ea90e0928b1c141ea4913928a0aac489494592d60ab44b94831997220c245ecff7262a3d12430c8bd128a21824acc6eb119516ae2d583a280bb0174196495192a2186a4abc55d05b525560cc918c8d471a8c4ce4943928636a24a9d18302b52546139815a928739dc10a8e4c92473d248a88ffa92373d148a88ff6921f111c0d744a389464c9245fc8bf04e9241e70788f19b7e0fc471548c589e6453a448c8c511223792461c57111852316106820b1c4d224610b820b1f4d1ac686b8e011f2a40447398ff7041e1ac241cc8391c811d76462889104261d72461c0b5047d227e4b2899d055e264a44ac06b139d21f60058cfc8bc3178414a4875929a01c241ec06b03763582418d0a308251fb6139861a8ebb084471344a39186128a2fec55f123501c684d90a300e1119623289e08bc71a14381412581b607ec80781fd024a178a251c7ed1ba9114e97482dd196a2f12094c1dd08d2227a058c26f01620b5415f80cf0cd60b5c124832910f902c609485fd074a0ee413780cf049208b4251832906320afc65c83211252243c05883a32256133c1ab826508a517f61378129019e0ca42518321227620c2058c0cf0161128e13780cf07620924116832906320afc65c835d064224a405884538746248c30183d70eba10b4251883d1ea504a6194832b0252177422986871129114e22980cf065204a42ee83190022243c2fe803d064209bc418c4830a51114e03080cf06560ca409485dd0632104c08483af073a0a7413786150cde20c443a8453147521d68d8896b1b3628d2418c5331aae0b64412872d149a25bc410c6bb1d7d14a64788be51286248a094c26d0572033c1948321125214a4137812910fa176449f41298656033c1948319064224a4124801102521a1c43a84cf127d04a61df81cb016a33a409483a28a530ae41ae83b1075e0e7413783290642248c19580cf0652092411685eb064224a4418847f085a0e8c89584c92266128c7ce8f53208e14a477444a3a2a2241c4908f5e84c73abc99341758946208424040b184920afc494890f002200f48a6826300ce02c48ff412981da05d4094494f848a23324a6c41d1971252e7b28ebd07d23dc246ac41d00e121be26391330899210649d90e08a1308fc2b88508907b3a048818fbe81d7199c43740e781ce03aa410c0070cd91f6e41e87db07de210239ac6870e69207640e882106d20dbc77243538a820d4a223c44711a9203675f90dd24fd15062a0880c8ebb10dc1eb423d8eba361411e49498e06216a49dc03b127521d66358874928f19348fb494585560a7c514494386d6425a4a0c687077d24fe89583a290c3218445e49318e422b62080c5df020117962f291ce845708ac508893115d108ae13e822a88a746c45ca8a8f16aa03f423b8452927b411c78283f1211122ae01a88aa927700cc01b8e3c927314ec0f4492d8a3a)) (q (ReplayFast.packedGroup 6 0xac45ac46eb94620ab451545b18cc6196c37585b0995f439c48e4c9b8d020b3415185cf25461cc219fd11518b225220ccd0e50dca42dc29c8085067e10b423f41598332069c0ac4c7386de3512620c215262930be276802d0422077a1e7cc9b0eca332495a83cf06652f4601e814b25c902063b3819301020ff25b3c4e3042a17e62fc8cc095bb138c10a804b0bf9013615c804c94b71f8c2d0493187260cb2497c0db049124b675b8f3f07ce3d0a299c0c5074214ca491c12117a123fe02482070bf917168958936839b108c64985c5039923960b4919c91af153c5624331866246b2463c1bd0b9a0abc63948bb8ce6153c93f48b1862e4962456c67f234224722d2d2b3052a169400f48ab9ff245447a345058c321412442c93b115520d65858adf14da197e32f8cd68fb724bc548436b86d6425a320c6770c8119861b783611d150dae1b5926720910dae1b6836b1d4503b6076866081d344ac89680e902b117f6016929a816f054c058405180a202da2f2cc2f188116c614581fc82fb06d404c817c8ae71f8c405452594ce24c4576450d9126085466e44b98cb616c2204c5cf16cd101e73e902306d240b20e3c7db09420e8a0d4c4090a1a169c2f4415d9aa614920a6c3f11109033656e8f5280f7045c4724075852617948ee405d819e071c02e81a9029a05741368a5a80bb033c03d83bb076601740a681c702ba046c03a85a10a26053412083bd094617f4458883480bb0ea41d983bb00f6053403a81c702ba046c203814d02b625540e390ef00ba13244148273090624da03dc07b063e033c0a680cd04da443a066c1c7029a01ec06681af02320adc203c24103f60eec1d983110972101a03dc3a9077601ec1de814d038e090406682bd04da09bc94f81570d12045c2b983a2829b0534212807b07660c7467388ad025a231c477888e915b339c0a6831d025a0ecc212829d04a20b5416b88ef114624646ab8caf1641224e46b8cb0829b0ecc18e814d0852109403d83bd064e0c542418407089223fc55e82ad06ca24b4491440789060ef405c888f112622b466c8cc70a9e22ea0a6c31d04de339c066814304820ea41de814d083e10a40e3840719b61f6a673c3b3084a120a1cad15510f10d6610982111c2506961ca808d06b20692671c085273d336e0d181a119b521de1ec827482bf21dc0af4cdb81da15ca66cce2f1eea41840cd908c91774c4457448579ff20bb476e4805811a0d5a224c80511750d6622483588ae720a42b9886a89cb08e442b42b38566336482a84e520a5336626e84df20ad17f641a915b14ce2b0457485fd15c533461028fa0919b10fc4664a0394060da481b486590ca3a14756836b1d4d2196432905306da4232432c37106de4132075c0eb10c9333e6678f7909ca3dea667c4e309be13747be4ccb975e24745d0483594da2b1c5738835160d12365bd8b35091a2c6257ccba1091a2c8241ac55f2181140e24a850308de2be231bc5770c6d14ce29988350376270a663cb0715e2153c5854cbf932a266c2a7899e93db27b44f348358a6620d451d40ad85aa0d4c1aa828b01590aa603582a890e321c496f4cbd888a0d5265bcde70d960dc48f44cb59e1e0dbc7214cb19c2a382c1b48daa91ff236447f4835838620d2657c1e716812276490889c976f30444fa4bb587c63fd2459c4850912122c5db402180424c123f0c8b30fc22c2a55ed263157a2ed2655c07709893266238846f13a911b64c3898108da263226cc5df143d11862e184c2873f0e7c26c8a9d1572118455842c982ce0b2255ed263157a11bc5e447f38332069c3f9815899271a1c211861c91db4d6c9a9480591da38b41098dd68fcb08fc40287e497870cac0ad4b4b88464a5a57cca8f08ae2a321cfc39f1785040615c8100959f125457c49138d0e244a056c0ad047d08963258224860b0b941824aa396964d02094c129154504de15881368453020c95c911704512a16868842a90db296c4364a1f811e0a5a50eca85143e2874567486da21e0cb494f886c87b7125c13182151b75036697983d507b6036411b80ec9923107c8884c83861633a2293c0790a4d31de18b839a8caf11bc32b4c6b8ae20efa633c1c324d5017602e815c8af719e42bd4c4b855a0a9c4d649538642254a5e1d2db178531069658a86985f31046178a949883118c23c8b8e985f11845464c21839210940ab4c0b9e0642141f49072900f0c44403490f963e484c5c0440789561a22202c407080a243a603c24505852f0e5d884631785301671583e51c3d2fd60358d6097c719348cc4bd596222c242388a70901f203c235847717912986530809915852f461ea83a2975700bc01c8db692171f8c144890a96cf34ec43c4b49813229ca597c2ff17e52cb671a82071f612c1610a82091bd92bfe52f847113fd27b623889ec95f332d433a867f179502ce05780b295c3039c2d4411f823e055a56ecf6507ca3dc2568cf3d1e2e083c6e54acb840e37ba542cacb150a2b4250ec2151439287e7108acb042a287a56ac70522592b4e966916a959f41fc567447595a611dc23a8af695a729cc2398a68926f24dc6754ad19ea23d6a567d04107c24152565cf771d563d5250fd08f209a0f9483c4a1d9c4638341f08e16926f24dc1f58a1c926f24dc8254247943e28ac51c8247146d2b1628e857c957f) (ReplayFast.packedGroup 6 0x219c1b084eb0ed60c541b0848b090e4ea46c08d55086e0df41b78393173d219e1b0803507ca35bc2488733216a219c69c83151ac5219e180816b1ad20cac5ff485b87ca30e2269d0eb0601106620c868709a50d861b08d9e909f4e6c180436186c2329a248c4e7258d0d86427885b1a6631441b783611aa212440b5436198a2216c699884f0b36085418b8d9882d7122c244816a86730d8419c485b90b60c7c6cc485b909e122c66086e5216a33241888d50909f305c6288321179e34ca184c4fd09161224104804f03be308c184483b89162da424283a516dd20b614e8f6110761e62414c2e51a3d205602e83bd26a201741de82ab053e28921eacf3f06de3d2a19bc33707a91fa6190815a8017002c00a8caa8fc738c47bb8add20c51afe01b86bf21c11b6e0e093708aa7154c36d47c7823a1f1c87747c3874a0c5c18c886c8f2719cc8eb45a98b0a16a23c8ccc11e551cfe6e189251b691c4e0b382c487c31fa46058c4107c23bea382c11116051b6e45488a719a10816389820504263eba2a9c6db0aa61c141b787139ef2083479347059cae083472446db8eaa0dbc40a4553840a084c732836f1f5d10ae71c8e370412390a144c5530855000e001828887f3000c1fc41078006041a073c00301cd04f6001813c867f000c19f46d98006296a076c00301d9139600184e48dab000c465440580061012369c00315a9154e00185528d83000c57046a58006251234ec00312b11a5e001886a82eb000c0ba4693800620a22a0c0030a810d4e00183528cdb000c4a445c78006171a304c003109d04fe001813e8b53000c42d4155800605522cfc00310cd161600187e280b3000c02c44038006100a0a1c003028515ae00185a88a43000c38944d580061c1223dc0030b3d118e0018a52876b000c39f438980061612029c00300a50c6e00186da85af000c36040e38006038a16ac0030cd906be00181ae850b000c41641dd8ec22bba094c1dd025106e623881b924ca43c48d441f187da07c213dca3300d62b8a13cc1b5036e28cc02e89ba80e706dc16686290e3e11dc039916504f61b6212cc8d916dd095e1f88dc084ab225457842518c7631020f8c3eb188104ee11c91cc818306d409d86d30daa1b1c35c80c10265060e23184d4825b30ec7a240dd89fe2faa05bc56b18d5027e048868a800b0b9c04286928007000c18e800480c733649718bb68007249c0018c47124e018c0018c0d0d2e32840968035013e31b450183890c121b9437686e90f1e1abc86c8c9f1b26337c0c189d12571027e09680350006249c6508bd304a2327c6c9879307e2365c1348cf301ae31fc4ad83ed237e1b94339870b04de09641c48d09222609e43e181f104ae09542af8597254d000e001809f016e001204fc09f0006018c0968bdb04de0fc460a409f84da000e0018c27000632044938389025a166c6854003924e0e24001805d05ae017409684e117ce15d404f87950f221bbc86c8609183a328c63e836f21bd027e2ba805d04a213fc09684e105aa148400285eb0bde052c35188e10636126444680990fb24d241da869c8007249c1c48251025a0b545028003006a4034031809f17bd000e12884ff025a2fa46158c1d007607843728c4f184a429413c8002813f0ca40024063924e09440318be918560c6c6238c4f184a03741368c2680c70a1402e80b9025a249c34b809f00c61a92142c12d124e1a5c04f806105ae018e128820f009200bc17181d108f6328c63e836f18e6020c661828518e21cec03180f518a511ee128820f0b364c54136826f11de32545f283258942257a04fc251009200bc1718ca1040e24bc05e8cff19be327c6c986e50dda1ba4041878f064a1abc86c809f01f211ea497c251040e337c64f81828d4b01841288389025a0b540ae8a050d490b5e12881e505ae24ba0aec049005e138427f815c9407052405849d1836a11ee1b790df1976331423d849308ee19cc8b1927d2195249e1938004924b05ec717491f864e3472031c09100c600223f4cc0b07de0f8c83b47d1959e4602379c9d1124e26522c3ca65124a2a0a26bc5870c1e14c2144c28910cd0b862af823483eb19e43f4417985720b820bbc4c904ba0802001c6f3000607d206ac08309ce0b8c29d817902ee00a43e884d70f4e247c339873301761e3c65d855f0b021ea40c980d5008e0c92223c44706c20da474288e5863a3a82335c4e921c1111e74b8a03063a41920d1c1a3088d14d627385348ae7117c47244698cd615ca064c46919b5015e02b80c8910b0bcc44240af815e4e1265ec08d1979319e0e2849525ba0174633417582ea120a485c2d51215114e84a845281b30b5406c4a1fa566287a4a9c31d12a5135e27384d6888f065422344598c4e11642174ceb8ee643cc3bf82d30dba08d4084922499cf063c9824cdb837e47f266cc1b3036a06dc4b545338386479c2994cd199a23d5a5d9ccd90d0219dc5d94cd996e219cc5ba4c419e1233647788f1318820dbc7234c419d860ca46e28cd91de20c9c6208f1099b30c74784468f80961a3c95a4ca586d23bda258c4b11ee5119623884648bc3453c0f785e09207240c53847938f26364a5f5c20f21623292565c4dd2251229e45388a88d4b09446408beb0d2e1a92401cacb1f01039e0eb80e7051a200c0114cb183664afa375c6eb0556))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1744c081c114d215742138a7f053e4ba400987610e52083c6be4427884e0aec411832b0e691a7e55082b10aea24ac32888788c8f107c5438647154217742df938907720a7434f4647950e1954323469f9aae2a72323c67d00ba26040e082dd0e5a1dec32392891539191e1dc86470cab0ab453446478caa3354030805d1302191c336c3a5152d19561d2805d13022a7c14e87310e561e9454b891d14d116fe54f811d00ba26043d782ff0b7e432454b45bf8d022fcc2df875a8c8f070405487611d7e105432386b315421d4c90d87ae8c9f19f405486da832b06544294649813227d2163c7730ef21c6c35c929d058d0a8650382a1159118de96b84d08c2f1a4c1d1460b8e5e0c8a090c40d0b4604822b5c5df1181143e648917a870f0e1c81944eb84c2206a272cebd07e23dc2270d2ed0bf5123e46e8f6e88cb00b498e445b891e11944f1845b13d111b62368397993241a44f44051872e0142269c1c90fed0a3e147850f0402005c2b544cba1424e1a04dc0a70a6501f61de801100f9016602c874280e708b4175809a806700cc03944b7806633aa06ac03301a912460198c9a810300cc040448b806618da244c03321ed121e0199222890b00cc25b43eb80664a9a1b0c0330dbd064e0198192868700cc34f433980661b72191c0330f990c260198788860700cc3c343018b0a08020ecc4e5057d05ae30b866c81db13c423d801e806700cc1b0816b0602128418481d906060c040b584a701da12846b1430987ce3192076c37d086e0c8c076430180660c241f68d75062a350c19c8d8706021d1437783431812330464e434380660c241f683291ae90ce6019830907da0c9c6ba430986c200cc19c8c6918ca0db418a8c5f06860c2463743438066138419c803509a60bd2184c361064e3192181c30906c200cc1818d5907da3182181c30907d60ce4184860b060642dc399836100660d0c193876b18dd0d0e184803307da0d0c1938d8686870c24305834287d70d840198d7507da3192184c16b094235540b584a106110d0e01984e10de10c2619c803306c60c0c85b8733006a12446c0416b890e12141848ab109162ee419c839d075205ac5d4430986860d741b08033073a0c248a88c97090a122c459841f149a03f462a434389060ce41f583bd06860e9c2458485154e2e8404c89d887d70fac02e848907520d840198339091612145538ba1149a0db407e8c6889130ecc1f5c3610caa12242428343077e13ac5d28a9d175a20ec18584cb0c920fac62f4649867219540bd8d4307d70fac86044cb86c2193c19c4343891612143e5834316f6132c324464f98ea05ec6c64649891612145df44cb8916121455381d90b66193c32484ca8f9700cc17983828ed713843b5460b80660ce41b1836d1ab113ae019833906de0db46c643eb867200cc01a84ea82d702644f04033867200cc0b5860b18b6076424587cb074a0ebc1dd83b90fde2a5c07e83eb14851fbe24587ef155234b42a78aac8fdf122c04c89db275a27723e5c48b090a1fbc55381d90b66193c324817b091612145df863f0f961cbc66b8b7a8fdf12141ce87ef153a05ec2418d208fdf0e9c24287ef156a34b42a78ab88fdf0e9c1d48485013227949d689e88c170ce424484850c162abc459839d07522e9404c89de8c17122c24483af07760e945528b9d0132275a1f5c26f0fdd05ae019816a8677431495e4309891612141d7839d154d05ae18f8311064205ac5ee8c5f18de213c62a416b86120c7464b831d06220cec3a2816b1a7d0cee18e831f273235ea184c31f062207641908c0f17c22fdc18087450dde0cec1378bec80670ce4019831110cd00ce0ec80331a2245f41ae837b063e0c8469b8d4717ee0c0c3a686ef1982322a019c3eb0066182c3a286ef061234b2305c16b11290c261f5889507d607642c48c8509d233fc108820719f632cc283860a80670fac69383010e8a1bbc6968033114e2fc2019cd2706021d1437784dd190a00cc1848cff1966084c6ce8cfa87d7076418e917d06ba0dec18f832107d61d043a483031aa90fae180816b181d0d8613981d88673076419c827318350ce661e833918860c741f68c2c86730ce41f58c2c86730f9c01c8c39187a21ac270836106ba0df46268c351a520ce21b0c4a1062a30c418087410e92313419c92d3186907660ec836107d70c7461e436190b6076461681d906c20fac621489586562fc242dc89503b20d84616885b07e2306a435c3271891216e0ec8c4d183e216c61c8c3d09424b4c61a83390e9a1bbc435485b83b20d841e0885a912b07641b0837d189a30b461a83390e9a1bbc1f88c1b03b20d841f28c39187a307c435c1d906c209b46148bd1185e2f620ecc86b112a34b46c0832703b2365244ac31d1b0121ae4358311063e0c741908d3f1af6300c18087450dde330464b486b90d6247c4358317064e34fc01a84910e6642d4435832b064e05ac601486b912a349c01a886b0922351c39990b502d6303c1948d7a912b225401a886b092207649d08732912b22545f883291a39225644a88a79982321244ac6e5216a0c046888867862a3472275c4d309210766435886706c213ac2448329112a352c60981d907e234341368c74912b13ac3b5803506de124439990b5060234dc44a83eb1a8522562438485086e12841be8ba890d7) (ReplayFast.packedGroup 6 0x2f0a3dfc31f008107be2c481ee80b7016c32a478d838206dc4c4478381521d962ae90e9238d190e0158eb88b8b02a429945b5864e020214bc5c5126e0394294401f803e0a5a2b0c597241111be237820285df1e0c8e5804b05dd137e0358ebe8647190c326858085df19dc166938b22d6231c2e684df0eca13f42da878d0d2242d43c082ef0e22158419147bd966a175c5c147b18392106c94f478998c629b2180c2370fee0c022f3c9f50bce27ba3c3ca6f0f0e1e2458347878f0e266c1d283af15fa02a4587878713362bcc04c8c3715d11eae15e80808f27177415e87c68f1311ac991478795d20eec583916714dd0a960b382a48f0706f45698c568ed7456c41a47618eae21da244c1670c5212223adc213069d1d56102861b069d13a62748de88e9336dc1f88ddc8e87107430d4741883e0f62398ca0d042608446d9471d8d722a02386c1670b051bc623c84b28dbf234c48a89728dbb2cb454d4345836a02641a2469d855a147438b82dd0ca231e2347c35d08e9134e886895509a5188e3df9247046517d633a8ce724dd17860ea81910719172e0c881d48b23397473682091c9506263b386bb07fa06440c444698f6e0afc040445d926a11a2123ca3908ba091a24bcc051c1d11a66d888891c5d119627e84ff1f49002e02e801100150a3e3f1908e838b07140e189c6840b30cc04040cb88d20812028c0cb00a1068e32d828e82bb083c0ae4003833e000a0d0c1a103450a36442828c84f31a0436e403b807611920d9c1b304f106661b48198847b0b9434741eb83d61782075c83301d502b69a180ac840b08f434e41a5840a1d5208dc541034901d608d8074880b0e044a943ed880a0a12131c5f7092e084c13143df87da3c2c77683df1dfd0fb69b683ed19dd15e602e82be8acf2394432447d884a056a1a7c34f08f9147e2a784730917251c8d1434f869e0ee4584434f95d612541a7447d88fa2c44538848b077611f2245cb0d15d6267468783af15e911f6575834f96122f548ad42a599ae48bc2c1426b88fa28cc135915b148909ae52582af1466335c39387ad08fa09ac14e834f148e19cc15285b30a3e18fa23eca4b08ee0aba135ca4b055e11dc5198cd70e4e1eb439282cd0ace0eec4b684230d0e0d3c5238a2d0c52204c135848b23d611f2245c5b30ce6122a2b3c2af149629242dd8477146609ac28fc6291459122e289851f0915158e14e82a48a3f172430a44f38cf22aca23ec3a514850d3e1dc8a45146645d4525434b8772223c18f8321063a1d721a4c4c70a820b0a1a3d293169d0d162a78792861f0b7c8dc86dc8613059c3d542a59ec21e642ef8b4a85430a941508ad886073cb44908f4e85db1a144a0402f805e30646e780291c9d0a4609e88c8851b24ec72780311d7108be20e830e84032bc452282ab16dd078e33b93b50e39075e328857a8353199c0d4839a827717bc84c40ed98ce043454740e1845e45ca05ec687067d02060408e01064202f2040c08120220c7c05ed0d712350206680901301c215e42bb80ed062240047398f45005213f402582e509ba073c660819b241a2b7437280bb017a42d495a85cd022202043dd830920d614dc2c840e181c203b686b851300c21d7445e40e1862240045b38f44811f172c31185b50ce20c0c3d8405b90ae0bb45da401f811e007c02d90bf0a0e08041468274811f0c7c02d85a100b604ec278805b011e18142fa408f8522141c0eb80ed0a82023c00f832b0081007e1398327032e069c28f801f01bf00fc083401fa17e141c02d820105224734121801f0a622d2c06f835d11d1037e85f891a803f016c28390bf0a3e0804146812704ee3624279815f003e0384738912d01bd007e00f90bf03c503860178c191e7d007e02d8507239a090412184f302be08041468291024e09dc07090bf03ae178400f8b4b06960d741a48347068a008c2b1802701bd0d2e1df834f0696008c1ee802708fa0d9406f44f38a0e016c8e682430472038485f81d709e600fc462801f004607b42a283492305037e2b38f3f1e863ccc06f82f48acf43848a886e51f9a159c7fa44af86f60cb201cc099038202a425791da806f00ec5d5402b807200dc01546dd8cfa19dc5e540f98b2a035c49c409f806203e404f46a38c221a22336c6a3189619b236dca151422153c505469f814e031c8ca92128cdb26744e3829f1365195632a8eb71dae38ec5e78ede8cab0c7476d46478b920c0a2dfc5ff0a8203b2017c035005e00ec6d245198d0619d447d449191da22da098c06b03661ca439686c70d76064c946813087eb47b48e542af950e0abc54e83f51aad0abe1dc8a9f07ea16fc1578a990b9a17ac534892b10f21ef43978a8707ea1cc43ee86dd13010fd654386550b7d0abe2df82af153a2a1c3238d6513ed0abe1dc8a870d3e191c60885bf0cfa27dc15782dd0e561e94396875913020e9454b80a907ea215442c8a9f0cda157493f91c723d62fcc36d85390a2a146417f92b5010a467c3a0870d14fe1d243c18d5f09211a7e2df83bd153e01744fb85eb0dbe0eec54e873d0eee1ed4534869f03e91b7e02e89f70b7e1ea43bd873d07762a7236ec05d13ed16fe2df9311150d16fe54e83b915422a742df89f7150e29a415583bb130201ac1d2866d93022a7c3408761152d16fe543866d077216fc54c8a9f0d02)) (q (ReplayFast.packedGroup 6 0x149453388830abe088c2389265101206e450992050ee6027438d83eb0d564a4c2cb84fb18f50176015801307761f848ad403588c200ae1208013077601741de802b0cfe00d404492dd01a2114c631872b0f4a03746b2869d158a13cc31d8a1a81bb0eec1d98abc81a319fc1dd805d25ba03748c087770ef21ed43d280d10776057458e855f05b60ecc5b9415d8a3a1384091c65103e903465cd84f3163d022601a801300ba034404480dd87662362044c05d002600ac01a80d107764b7433f91810ef21e9406e889b05622e6c04486ea81bb285c2798a3e81a30ab41558aff22b500d601a80d105560174398801281a300d402e83bb25ba00ac00980d10abe037416d83b3169e0abc044826a81bb157c14e805d07764b7433f8861152a2d6c2ef816707520ecc5c088d9015612dc8c040d180ba004c53a8b1f142e2c4c044d2650eea1b443864035802600ac01a8c6307660ea402e83bb25ba022458f8b1712ae2c52044c013005600d4631867f00ba0eec96e91810ef21e943b9875321e60ecc1d485eb0bfe033c865851b01a2022413540d18a36157c16d890f17020cbc45a8d0501ba224a044c5eb055e2da445a8d0501ba487201ac3b307761b7a015c0130766234c091808907660ea402e83bb00564b7400983bd01a2205401a859881a317fc1de8c6316e203441978e7082470ecc1d48013077a00ac408805d07764b7414e82b911a646046318773166e2c6c45c8b7c81a32e6458d8a910ff22df2047c4830b7d02261d980d1005617fc1dd80cf2756022419684830dbe023c15c85b10c1a18442cf850b03422872047c0cf0891022602e83bb25ba004c1de852b223e321c2ef8123006b092c408849f26221dcc5cc8a9116ae1c6c949402b8752004c1de85ff07760174115803502ba059458d8a9116fa1fe4197802b07662dc4241835e8057004c02e83bd045600d40b28b970e7a1dcc8798b7d159e0eec96e8b1b0aca2a4423880ab195a0b4c04787f90bfe033c58d80ab0aca2a4490882350a7e022413790f90fb64c2c01580f503d105968e48d65157505765cc8d65179500d602e83bd13fa29748e48a3c80270ea41dd801309762e54339805d14762a3c573857b0bfe033c05c824102ba12440f38b7b163202ac2ae857f157e1ea43cf81e50416083487981791c2a36d43b29211021200d429f836319620c1a0aec3bb16f62c6405586730bd617fc06780b902ca0a0c7038ffd1cf22afc0ae876507660d8c5b742838776079e2a783b316dd05961dd8b7b163202ac2ae867311f2017451d88f5151e4b742ff82b90b6a2cd4400848d021e48b40f387070e1243cc29c8ca90a9e1c543ac879f02ca05a414182870ac21602009c2410776004c58584bb00ba29643c5872b0f4a1c94879872d0eb217fc0678b2b0ffe0ea41d98bbf110e2ec4682832f041e224a009c05d0776004c25d92dd077a18141d98cc68c0b0eec3f0848a802712ec02e83bb25ba004c38b82ab13f60f74302471787764d142ae855f04820ea45914013875212ec2a786050f161c9487982ab0af601741dd92dd019e0ecc5d0855d0026144c1208b21116a34145a081e505723762302c05d076609aa2bdc4bb0c0a19cc1dd871715ce2a3c5c9851d07520ecc5bd8b6f0aba153c23c857b0f421eb49508b548e2f12ec302805d0776225c96e83bd25d21cac3d28717268a153c1d483b31996331a38bc05d07764b7444b92e90aba157c38b824116511c5e39587a50c0a0eec1d483b315f6235c5d0460580ba0eec96e8b0b172a2f2438b855d07522efa25dc3bb077a2e441de83bb00ba29543c382ab07760ef455a8bc707520ecc5d68b6308f2061c39387ad0e5a1b5c25d881306d209043024731a2b60ecc939468b9eea39541b78f548bff0ecc2ff465994b24c445204605877601741de8c6314aa2c9c5dd8bc7037a4b0c90941218bba04822ffc3bb06220c7418f80cf01721b7c24188da8b7f1b7c6f3436d9eea39641b68f588b6b057c0388c448b4b1cd42ef8071252d14362868521888e43ea278c54f091506b629c84fd05ca13743c0804b05ca42dc34581ad11164e7a230c3bd0f0d0f8e041924519750a568d6925f22fd007e00f829487bb11e424543d5879e066a175c73112850b5e01e887d1ad90a8601d90e0848f14841f041eb87aa3932038c273063e09a40f5807104de0c9c278824683d7162403887cb04de13c40f587b684ff00540068d6c848f4b2413f40718b1201c20ceca5900d627a2038c07104920eec3e592dd033a16cc16b82a110c218a412342d784de16d2123c861206a12420cec26f0bfe01c4295877080e301c4295819d04de17fc195831f04d2287c1398040833b08b417585ff0c0a09bc27885bf0a8208e42d24071865613c411682eb0a560904302846100ae08e416b847b0b7e001c63b85a1002e14ac193807107ba010c13787cb0b66144c1398da30fba018c43087bf0cb2067475e8f6f1eca23747978f5f048e0f8c0f189208cb308443c3893310c6076c33980a90dca1bb43b2878f0d4e1df432c806e8f7f37547148df31b5d118611682eb0f7e113423047bf89e209a419385ff045a0bac295823b05ae001c13987e3045a0bac29584f105ae001c9b587bf0fc91f8e18b81208fbb09bc193831f04fd1f365a3829f16fd1a5601686950b1d1f2e139826f064e) (ReplayFast.packedGroup 6 0x13343178095012202945fd82c6811b023403c8b7116de00440ac83f901660e8a0acc061070e05cc281838d099a02a458a867516d10236197813d0022023404583f8827b0abc0a0814f16de2dc433f8061028a118c09e4145855e2dbc1ca8386815f038c0ac8ae316e201841c38b6f03860e8c18c80af032e0514674839b162a0b044138b30828b0abc33f832f069a04f65b683ab0c4e2dd2057c3190746038c0ac819515c62dc4030838716de070c3fb8b31104e2c542b88ce9015e0cbc5b68387038645243b98769055e47145ba40e380c20e1c5b781c3028a179c5b8867f01c60044571813d1b3645245b491fb162a19d618c8ce88bcf0abc030838716de070c1d38b691d7e1ae43bc920a81c70abc0718395814211ac1c643398e3245243288394830702a40c1418b8152062a167c5cd247606441d0410b88e245fc3ba87ad0da21dcc38d877f0cea0b3c950929302ce46a43148721012218fc2ca810b06720d0c05283e28a831dc4177407da4661e1a039c07d00e5125653085e6832706d40c940898a820222028c08b00a1068e33381a28007065c001409b892a026a299c4950a6500ce33b80328277084c09d477d883e1f1a13dc27b070d0d2625f834889974c04425442f865e10ba1d0c4cb074103b67aa904d213240a201dc10d18ce00ec076477187860efa0fcc1f9002d1dae46893868ecb21a4739407380e6005a17cc2f90081190e08d832c82cb1e1c0b285b514da29ac5338811236905963218aed09522c040b291ba8c87190c2d58ae515ce02a4238838c8c8746ec8ef872d15f62084274433985a6029c19c4527922e318c5d785bb1761111e2dd8b0a882b15d47178dd7115e37d201dc1c1082900de01b803b0c8507fe2239086802300442934013802607fa0f4c01303d11d26009878c8b8b004c2e2419d802606720e2c01303890d2600883488523004414842ed80260bb2076c01301d918ce0088632872f004c1cb445b8026116a12ac01304a9026e009809a80c7004c03140b7802602da379c0130de514ce0098532839b00440e6473d802627b239ac013197d11b6009846c889f004422744d980221362398c013100d1c5e0088c0681670044059470d8026257208fc011023d1aae009890a8d3b004c40c466d8026227a335c0130cd9198e0098984858700441614175802205d22eac0130ba9196e008894e8c77004c494435b80220d6a30bc0110ff5182600986088987004426144c580221312086c0130219006e009801a800f0044003424580220912308c0132285019e0088066804b004401241cb8026072a307c01312e1181600989a08bff004c3fa45e980261faa011c0110045179e009898e8b7f004c4ca45b5802625da2d5c0131325169e00989b68b3f004c4b44599802625e22cbc013135515ee00989a48af3004c4d1456b8026265a2b0c013137914fe00989748a53004c4f3452580262792288c0131389142e00989ca89f7004c4d744f38026273a276c01313a513a6009899889cb004c4b244e1802626c226bc0131399135600989a68993004c4b344bb802626a225bc01312dd12a6009899e891b004c4da4465802626b2230c01312fd114e009897c8877004c4b14439802625ea20cc013131510560098986880b004c4f54403802625aa1dfc013137d0ef600989c28777004c4e343b38026260a1d4c01313190e8e00983be8713004c4dc4387802626ea1b1c01313d10d7e00989c8860f004c4ea42ef80262702008c01300210b8e7a68215203d0a0e3f0876a80af0b3c02b42418482106212bc2e322ee3452129c68519ea4454121856a849316ec97f424180e2244a11ac1bd18ae1ca43da87630d8e1cbc8e5806b05dd08be094847f1bcd06b60d686aa80bf017c288822e81ab020c1b784e701aa31c20ffcbaf03fe273a111c1c3246e3afa105c329010108263e682a7055a2cca02ac0550a5e1a1419f41ffa60210520aec46502b907a64c9915b1331079e2f3889b1205064e04c920682f32fcc86080950a9644a20b2d1b31d7d0576271825282370af421487e9063e10a43f640cf857a033a06cc4ed09d1033e18f84290c3613d4202405782ce064a00bc0130491003e06e80cf0a520e8c0688fa9120e085449e800f0a0e015c88f85a1045a08e400b80d90cb6198c2d386010bd2187c0ec857919d21ec42c4803b0c060efc335835d0dca45443c7838681b3141c1d188310236135c89540578a0e015c1d18529051632e415b82b90b560e2429889230c2e004c253843b0c11003e0688907042a24f42c485111b0a426c80780d1120e085449e83a30a52015c007860f0a621a2425481af08760362007c1ff00be202c84d80d1120e085449e83a30a520b5421c8403001e007416a81012212453a06ec319019e0ca406e8fa882370e8c29484d505aa10e449140dd80aa202c19483a30a5228849559133046e1324491843b07f202c2067c0cf01ba081c08d8e0f04120cac49e411b8412081c19483271c2503760678209040e079406e893d0652095c36e40dd864e0cac47840cf83ca034419480cf041e037419388490db903760688329019e083c1938f5681a313947a940cf8e92373a05ccbe310bd022608d880480bb09ac07e82ae806b34543d38da8805717bc1a7401380ba004c01a867f005617fc06780b9048200bc5608aed15b2))) (q (q (ReplayFast.packedGroup 6 0xaa427685cd09ad0576055832f00aa01d41218221030e05741d985cd0bae106415c8438830f0efc2e685d707760ae4232415d8c96191414e801b0e4a1c9c38d87ad0ada135430285970bd2174c2e8816723f211e432087d70faa3222055c32f00aa01d406d8243053a057411082350156132429f859f08060b4c2b28677030e18a430540ab853a08d403181fd0af2169c1df82d30aca02ac0b38111248507f614e823500c6006c39687250e4e1d6438d87ad242618142cb81fd0c52059c8fc84790cee19042978c8922063dca11ac59908a60ea423082d30aca18a433b860b00350886197805500ea096c06d80b104860a742ba8589196e159c0f281fb01324d8415c884714ea29ec53b89f114f2210c11a415d865e015403a825b01b609b40588da300c60a742ba8005055e09ac00d87290e5a1be435d825d02ba02a403580bf082a1cfc110817b115e36e210fcd05043e01ac2bd425d855e036c02a826d00ea02c46d182430aea0ae429781fb23d220ac45784b084b70a741dc8039114507f62bc8e510975057672884ec82731d6456d8ac315de32c468282810721036e1dc895e80eb015415b8243065e0ee403a800501362d0457c8af081371b7c8ad40758486015403a805180f201dc32d805080eb162419783b90072090c02a82b703f6023a028c05107f101562c480750772015419080d280eb01541a5832f077200e634781e9068e29b4573803915f501562c4832f0aea0ee402a80db03ca090c358832d064a1b7c069888f03fa219409c868a80ab026c160807705220a3403083b90b1215d418c8329024e01d42f580550dbe257c2a9868b02ba219203ac09b07720ca418c824300ee0a44030827b04ba01d465c826904b624fa160c06107720cbc157824300760014129c2530e5a1aec160915b23be0e5c75f8ba285832e84279869f1641094e66b8e951761026e04d827f06ae150c26392d9077201842c4832f04864b748e782530aa61a3c0f4834715f61a7c5634253824e3d842f1879881370ee404d803504a609ac12a8d570009094e04d80350b12036c1dc802f188a15d41b292eb03d6233410a81df0dce1a4429184f90486072c36a409b8772094c7b082430baa079c04c809a84a7162406d83b90bd6094c02f834d0582034c447434d8772120a160c02f0aea2194160824f0d1e1e5407685510d150d1e8ad8a670bea2bb2163c68f04be19b404c87888117022c0d742c181c6219215dcaa7151218e455541fd892a4d8453580990ad507ee0fe887303f509ee55193490cd6126428c802084bf16ac63184e884b32ebc1568af084930294063413d96062b9c1a782491615026e2ea88970a3214cc2e2809b027a2c5a0eacd5704a906ee8ef82ae828711140a141638aea3a2c73e85351d2105667208ca51e0d051623d93b6827b02a40538b252602359450c413989c636c42fc8e8e824f082c01a410f864200d601a810f1bfd048e1b48ce2821f0c7404040359c0e0bcc6ff84e710ba00d439d86ef18fe3732078ccbb0e021ce401a40e388ba085c1b240d38dbe120c22440b3824617ea057c7e720b100c670d8daf06d238a2002c005074a00c45b580af16e6173448b8ae3000a0ee45b8851d176617cc3dc87a5123a2da2057cb75009a09ac002842716620b441c383a516d202a40188b6b022a0abc0d983b916e215742eb8bb309122d3a026c0af070e01345b480a915c601ac0dd803116d60fd491a40af8256001414e87991ec2108c2d2404d874a0012018c031000a0e1c1d2919f16d20bfc0268b7307722dc45718caf17e501360188005084e09ac15781b3024e03f40268b4f04961c7c5ba4031966200141c3803104d609ec3cc81bb021e04e436486b91d7e0e945b4408d8696036a018cb31000a106c0e480310f262dca018cae30062001415781b3070e0ee41d28b711ac22da2018c00500c2335414e82bd07720e945b98b7116d2247428e8408800b0e1c5b781c3000a0e9c5b48031015e2dcc33d8d9b00c202345b580b316624d246d08b748167107c15b90d104ce056a046c0af16e602343bb87b516de00141d38b69070e19ec6cd8ae3038617345ba89171402085c2f940af800a090c002852f006210a41d38b69070e2dbc0e18b15015e341438387090e2a1aec3ac8ebf23c2018417f832d0f5e0d2c5b5829d05764a1c59840af8062079412f8918800b00140188429015e2dca002c03101662dcc15e82af16de0e1c5b8867f0386127c3ba86d1006200140ad80f304b2458c5a740b38bd602be5b8838716de2b8c28e8917270100c613d838716de070c0188b691d7e1ae43bc808d870e2dbc0e191e316e900c65b7838704d60e9c5b8827b038645243b587770ef2064405280a30d8e1ae409980c300622dbc46f88e301ee07543564025814e059c0b18622800b0ca4571807916de2dc433f832b01c601841c381c311be238c0468195015e004401280d3055e09648c08c8d071a1ddc3b980950122064405280a90ec61c6c34d80090f361d143a6800501e22db424180b281e3070c33f91810ef21e943b9876907564714326862d0646356c28d8554800b00145e685591ab502ce05980f104960d1c5ba40b387820f4c5b583fb0e224202046c141029e2dbc5b8867f00c20e1c0e188df11c60abc04680d3028a04f42318b6d0a062d3c4178c8d071a) (ReplayFast.packedGroup 6 0x3d2a048c7911f7900961dd8909120a058c21682b31726071433f8b9b1526499423887730eea1c6c36887ad004a08b45ac8721101218a41a281b90e26458c29d89211976152c31f809501ae0a5437f86fd0b720f8c5bf86990f0a010c46181ab09f219a2012c163163a157c5cd83bb05662e4c54992650ee643cc23884cd120a2424600802901221de43d2867f2552029c119853b004a152c170804924321c6c5ac822507d50ace54983af16e62d640b183bb068a2e6a154c329040a0a6619080d0840b082c1948299040a0c8449e82130bde412c2cd88388533082c194861b06421d6c49e429382f232ea12bc5eb04ad09c665d86fb1a29095e10488a480b715a41ef821300b5073627e82568377164c1e74195a526458c12592f082f308b400b403382f21f840198aed02f2456c585417980660ebc1d284a916022bdc0548a7304f62bb434084a90132476a03ec23f002d00ce019807d01d3299c9888a6c80fb00cc01d827b0bd604ac03e91df0b5603a4572839d0bea0012074d2650ef21e9435c84710ce6157405492710d1a32b475f927f012a2b2a03ec033007617ac13d812b09d22b9c03e91bb01d21cb41c2855d14a21b0c3ac817902c903a637b91df073a2bea03ec03300fa06ec578407d806600ec03dc27b0d1e13c2019c27b075e0e940198aef14d615ac6878ae480671a1c01984cf0982170c319403380fa0ebc8a084810d0e0724074807b0066187494b83490656067c138407b89860732019c5db039201ec1d7829304f615748a08481084e12fc01980f3275e0654008835105850a4e13d855d0ce616ac5338005015206d404c8bee806709ec149854f055e2b340198ada852709ec9bb91d90b6901f60e485dd0ef9000e001807c82cb000c0b241f9800607e2146c0030c0d0a06001874884fb000c351427b80061e1a13cc003061d09de001827884bf000c36d425d8006161a12dc0030fa1096600186f284a7000c28242518006331a127c0030e69090e0018730846b000c298422b800609f2111c0031021088600187f0843f000c34441ff8006183a0fec00316f907ee0018ab483c7000c52a41e1800614920eac0030a21073e0018a90830f000c59b416380062e5a0aec003172105660018b568273000c5c5413180061012097c00316c5036e0018bc4817f000c5a640af800623f2055c003120102360018a3c8117000c5c2408980062eb203ac00316bd01b60018b9880cf000c5e34055839e13f426e8cc116ce2ff437240178006005a01cc003074500c6001826b14b2153c52a402f80ce0a4a016c003045500ae513861a80070ec4001401b95362c1436e401384be004c57d864f15cd004e33d8c63040602a457240038036000c0098265062a0ca444985890a4215d42868cdd005e07845b386e9080e436433080af02c5004e18e802b0256004c00d8589053a000c0ff848f039e138c1908031042a0adc137826119822b7447b86e5005a0ee4163402d9d463a4c7358e8d05ce14e42ca909b0f0213fc731402b802600ac00d858900060afc058826d04de098413b831d03fe123c018815911ee3304372870b1a3239ac0368fea805700b418e802d002618342f5801b0652162415980030a4215d42868cdd005e00aa016c01b0b12000c0ff8265091e138c2f58575064200c401682150057093c66687948037004c00d82bd000a00ac341867d07722eba015c3b90486004c00d8005053a00ec16e872521e60adc6ab84f315e22c845a09391074e2e8200dc3b904d6004c14e800503aa001496e826b00260a7400d40138772004c015808d069600142c48703007210a4135805503aa00d202ac0390b1200ac009834b011a1c0c214800507724c441004039805600141dc803904b24c440024039805600146ab8013005600141d383b9011a07945d084f3175e070462b872521e6090c6828b208057000c0158e71063a0204015c00300560d341b3402b80aa144c001831d00561a1430e8c590c3644542ed847b09ea2202015c31d0072015410b868f0a260ee40098003069e17c4015917d02b605640978a0f09ca34f43bf872f26ea282202ac00300aa0c7c18e81fe80ab1624290402b91ee186c01540398006004c449831d0061004e1dc803b074e0ca419580610006090c03a80050026186c88a85b3007220b403c80770906113c1cf915b1762078c5d44039807213cc2658bb080730abc63191c908da088c5d1401380ea001412183a70772018401c801300aa0ab4447401380ea01841dc83a7048600e4157800508d6004a01cc0050072318c0094039800a223c8ad803880eb0ca4190800304c901568a382ae80730ab45d74003874e000a00dc2d90e5a1aec6ab882521fa13ca001c5890006006c03a806304860cbc1dc8039000a0abc1358aef04a601ac285400380ea0154137824319ca13ac15f80030d62323c8cf8cbd0396022a00dc0db00ea0154058826d04de090c14e832f0156144c00d803981b6015403a80b104860cbc2c583b9039600e465b800303f616c4044808b81161aaa00dcda300c60014157826b059a006c39687250d7643cc09c815d015204c403580bf0222105439f8ba702f609420aec57b0712135c0888cb0815701d402a8243053a0cbc12d80ab0b92194c0ae8005055e09ac12e801b057e1ca439286f921e6087c0f282990212)) (q (ReplayFast.packedGroup 6 0x3ee07a80730a3a070c19c807301ea03dc005851d27020a9c33f80fb0a3a44642ad868d03860aec4268a7d0b6e0b0c18282cf151503ee101818f030103de03980f5147e07b428e93810b762902060c3bd147620f45bd40a1804a2e345c9867f07761d1c22b877323f60e343b48b1d0142063c0548b7f01160cbc8e18b9a811715c41ae8ce904860c6444940818afa153c1af8657152901ce0e780f5001605740b192ed010201cc04581d508161de435c81c303aa3afc540830f03f9022e060808b0b9a11ac0ea81c3042e455c2dd806c8183022c0ea840b0eee1ed407d806c81030754115924d011901ce005815d02c64bb423581d508161dcc3b487530e36107c039829d044244d409290d1058632e48638159045a092c0fe82ff078205bc054838b071e193416482c1124101ce20f8163001605740ea81c301020adc0c38da100d9016600b822d00a7440c7e140518aba42aa01fc0ff01ed002e00582e0803315745f990e72155002e00c800b06ba03d42f283a5007e00740288b9b171a0eec0c18b7e80a30dbc2a78ac50f521b5c35d87230ea2014404c82e7036a03141bc8b79031e4c241f3817c80a315843cb82ee807f07540e7806d03fa04e43cb876d0d72064a00ec1cf152a2a243628a8c8033002c1ae85e500a2108c34380f5090245041d28019003a0f8449b82d710fa00fc18f92d12306040425e8de6803b0d741eb83370d4a00743e9836680330d7424085e50b664dac00c805301323a7a029c1d506be15042a7907a8033073c54a8a8900322a32028c00b01ea0d742ee8687074a0d4c21180510c4a048418883190a1901461ae831708461a1c46a8197090212b2005c34d00a60e9400580510bba01640ff8c9280b3014c1a683a5001601442ee86870a5a14ac00382d5062e10341e8807280a3018c07a802500b2431c1e08051056204540b880fd018105c6036835f107a2e0208ac461039e2fd454440c188e616ec12683f30a3a1d7c0ea81cf0d7a1b340358099075901662f5846880a307b404689f505ce28d2005c053023a002c11d402390ca085422e400b869a014c011835d0292002c19082648047072498b807900ee09141da87f3002d002e08e830d03920e943d8800b00a201e43d98357004612fc1e982fd0f861632029c0c103160e1c1598427074a014c1af83bf0ac21194339854f0aba0b442eb84870c52169a029c0c1070e0acc1d284270316014c2a78a9517122e0459d81b5013202a4168811506c2059c5ad405381820e1c15981c90d0e0d3407a805902e206bc0b9832b00a60af419f81a482e705c400b84270392046c343823b034e046414287cf08a2113431884c30a1905c60cf817102e6004411dcc2104da45ca0d7c387002e08ec332866701820acc0e4811b069a11440d7869302320e2426085a30732094c136860280b30d741c3801701820acc34383a52282109c0e4811b069a10fc21b843d0b520164333823b081e06bc00a8389073201c483a4389865605046494059823603d416a823f00b20e2419582bd0aa50e26196860112a90e1e0c583a50cf203d428e838706de153c23c857d0f421eb495085a705ce2d421c3c6790a3a2a545458a890b9a24742dd930c86df0d7c1738b80831701b40e7847903aa02640da808b0182062c01286710b7618f40ac418b83aa073c04c81b5084e0e940c381fd05a20454054836102ce0562060c0f50316075404681cf00da01ac04c847901fa03020c5c06301ea062c1b7835f152a2e240358a8102231adc363811101fa04ca1b7c18b00c603d41b78387074a15821c3c46108f2153c339855d0afe1e843d692a10b4d0dbe2a7867300d60dbc40683a515110dbe2a7867308f22a0435a86bb0f5a1ea48db418b80c607b452089f50132062c1d28a34869b108c01280f5084a105c1a6851d064e0c742508864869b018c016808d039e01b42d6808a868b1b2c415836f22064ca207acaed04f616ac53380f515c60d1456c41838c4e060a07ac0f5070d0b861d7800481eb09ec2d5834d0cf221fc4418ad915da299c07a862910120d14238926502ce152c00287730eea0e7438d87ad15ca4a4431f82950b2a0b821a6c27b15da16ac56c834d15c60d14533434d84f616ac441887f069a282456c8aed14ce03d41c3c3af15cd03d60b3867308e203d21a8c38106590d361a78429057a00ca1a5c5b3057a186a0a6c14d20b60f9c817434984de333a1a3c21f0b8d0d0652c842917910cf61ce8a4e861f0e740024307863a0e0a026c04d055e04d418342f588f21bc43d487c9236d07fe137862483db14fc21d81ff03da153c23c840300c6122a0f6c2f503da12da17ac43b23be100a173c19321ba24720f6c3af04d503ee2e6928e81eb03ec07a915c8217445403881ec81f745fc3ba86d10386042c07d916285c3153c2a382e10cfe1b8c37086a90e960b9c938820301460cf2173d17f0ef21e9435c87730ea6070c04a8bcd17e624741998ebe81ef03dc356424980ca0922170c5150ab6481216ec5cf054e147443c42d38a6e189c31587c0858f0c2c2c642c3883e4cba160c09908dd06361e1818c84670b9c119834107ee1d2c1e686e084670f2c1e4910483e7230c00b404983e6012441b422581220bd479f8add1fe106ae18283fe814f1a2c1b88eb081231cec39b86ef21b20244249901d1982) (ReplayFast.packedGroup 6 0x6341858a8a807f0064111800b0076008443891810eea1b443b9876900124c241e0803f082233845a987d907d2458a01fc0190446002c01d802110e246043b98769238a0cbc98480290ef21ae43a980f519c20f2c001808d103e47ec01f8a37146a320c50b403fa516366c3468bf3066a025411e400380d617842e5800280530064111800b0076008443891810eea1b443b9876900120d7c1778461261205a41e085410822160c0f64025835a4af2010c02908c2008407a806b005227d401080f500ca01a400c81c3007e00a40128009039e21349c383a10eee1dd40c880a301521d8c3a78a89073a08c400288d91516153c16d914501720ddc32885590ab6146c0498233080100fe54a8029804a0064111802900da0d7c1d0818f01522e041ce9305000900a600c8025005211c41118203031e469a014c073000a005c1ce8080804b005c010802900c210b400c82230012002c01d808b0852009424f87790f4a02944678099039e2a5401f854f151245148418513019e24c413240a58032088c005803b0042009424f87790f4a00a42168005073a02940e78a89007e2a52052c019004a029405780ab00da480c0ac40a581160094002839d001600ec2168019044603d40528b810aba498469587190a72048c28d90ac814b0e7400c8223001600ec24f87750da2008401280090852018423880a10d1a4ebc0bf8b508143002421480f5042e1eaa012c00b0076006407a81d508c2198c0398005073a0092045c02101ea022c1ce8005014201cc23040a180d61922045c00b007608b4010842d0032088c07a849f0ee61d4c040806b017627d4520808d146a0b048e389210e4228aa040c00b0076006407a81d508c2198c012c5610aba34ac0129204807f070c2ae92611a5622ec19d81228043006401f80f50016008400b82231b36070c0e78a89152a21349c3876b073a02d43bc80a5000a23643d280810a9e0b6c05c851b0a2e1564045839301263864194905e812716e4182403f88c200860108073007e0012039c35f03aa284c00c403f803200841af92650ef21e940ea800b021a03d400b839d0ac2157469584d1004b075428b835f0a9608b42ff85a70e421f6401281b8804300641118d9b0042001401f839d170100fe005810d0012006407a8223004200146cd809308e2127c3bc86b90186025406380a30322063c12487a50eee1d8c1ce81fd11ce4574039931b107e0c8c32885590ab6152c9de91f507fa2ddc20e83f1007e0cac18f8e0e80e700840028513007f366c1ce81fd08e2178451a842906961f645a840258b721f5200cc00b172a002c0398025001203d401f82bd02ba19cc1de8b7b0aba02cc00c90ab05fe1e7c3d780a10f7a0fac5aa40b3857a0ef405480b3021a0574289861b01820bfc44c806104e64eba060c513057a057433983bd015202cc08687af0c862e0c030820b1d7e203410686b30a9e43cc38d87530ed234148d68ce11242334a01fc00b01ea009403983bd16f602a40868a3b246a1ad4368847701fa00fa059c10d077a10a420e8a3b170601ac08892348143177c8ee824b02ba1574855879f0e364a4c5aa40978ce6153c17a4073804a002c0ae83bd172a11dc1ce8005090602642a78ea8807f458c5aa402580162a3a004c00b00120ef401281b5151d00960058009151e0024005807301ea2e4c47a83bd004a2e0c2e680a1070a025c0fa8ac50ab2156c01f87bb0ece1aec124839d000a153404c8189018a0f140c881aa807f002c00480f500e62e4c0128b830b9a4bb428e803e812f1734976851d012d02862e692ed0a3a2dec48e80978f461ed401fc5f30b762e52012c0090016009451d8b93077a01cc07a841f007e1e8c3d487b50eb20b7459a932f19722cbc5bd403f8012002c5c980f500e624745628b7b073a00142a78b94804b002c0048b93077a03d4039812b00d603f40608137073a1b2438e8004801301cc07a867f001206fc8a487770ef21ed43d280250a3a0ac4059402580e600240df800b22921de435c87770d8e03d4012890512120eec1248b8d00d648d422a80a10186064405185e1007e04ca004c07301ee002401283bb171a11548bf87730ea61da407d80ff012d02161e1845522fe1de435c82490f4a1dcc3b487530cfe3afc9458295066249fc034808505a615cc219816d0d5903fe1dd841f058632e45978b7e81f703d403980f70012071433f83bb004a2e3422a917f23f62c7407d85170a361de43d287730ed21d4c3bb87631212241459c82d108962e1c08e841f01fe2dfc2ae8bf306620bfc209927f05a6191a07fc025171a02d407f8627173503ee1dd8025171a11548bf87790f4a1dcc3b487770ec61a341918b7f016a03ec59c80ff08962e1a07fd24b058e06a41e0842e81f700945c682c3012f2e1c3e28b58801301cc07a851d0012198c69e80970eee1de43da87a506be16ec2a781d712c1025e0398005073a15842ae80f50a3a18da004c07301ea002400281c30a3a4e1c456871927021de42ac855b0b7616f42db87a5158a024c3e0839d11cd024e1ce88ea8013119c1ae81c300e603d428e80f70016127441f91190eee1dd43bc854d0a9219442ad87630da21ae412480fb012e0264049803901fe0a9c9c0884d10a229f42db82c30dc62a2c089800882030cac15440ff838601cc07a851d0671)))) (q (q (q (ReplayFast.packedGroup 6 0xd2051c6d70e361eb402840a1802238a204cc0111b5d024e65d80111bf236e41f48df08117004410982111bee440c71940218042099c130831f0022005c1168093021e0254033808b02b5025600882eb042a40748818fbc81270084001826904ce098418f824b0022022c30d815b00ce017615582ad00b9022e18e8020810f0044241847f05f20bdc1bf871680a70044048821500a501b6141800280ab007c11a402184ce09a41308055004200448a8808b03e208440368095010e17da010c059064e4c540088095062a024c32a83f10041025640e83f1078d024e0089315011600dc27781df0dda1a9c0f8809317f20fc40a6808720c5024e0f88c41196a0f9409d8ef3010e3bd2045c45d1126021c6dd405580aa057c42080818dca1e3c03c405580220204193815f002200dc0ef86ed0d4e024c04c831500aa022c04a405582be077c37386910dda1a9c37290b51ffa3ffc7378ff125d60da417280550376066a04cc01100ce11f404c888e8117105c0454099802200dc049815f03be1b9c34886ed0d4e1b9485a8315075e025432a8ffd1ffe39bc7f888171ff60fa40cc83d4812b004401b809501323104776813b1dc502665fc814d205640b481783ef01de16bc2f780ed0c3e066481140959c7a2fe473e4093802200d470b8e1302760c5470440919b56385465d8dee8103056c033407980f208447378ffd05263ee203cc0111b5638541498dee8033004400c40599072166c301401186420044040814b0292016404a832b00ee082c0198003069e0a4413382730546099427b80eb15990046048808100b2289c00b807700f2000c1a7867d14420a7403083210632025404c809300ee01e40a0814f02a609941b587b30cb60d5400884370cb9026605a8ce907f221bc30b409580b201841ce83af0119024e0ee85be8123024403081270652016404081c9076e09ec0198003093219ac4468d0f075e4d22048c32b040a02440408079214e0164048832909060dac447409180b201841ce808d80760592045c27507b2071a040c06700b3005c02c832100c20ca4093821306560204116805280b301640a4832104de0372029d05300a63a12042c0030a76440c2158e5b0b221dbc06b86e50d7e1e3c11383ef25c1016619082d706520184058812700b204041098071010306148a8405980c202c40938213020201c482980591d0901ce16c90d30501019e03983af0102019c00181bd04f646e4396808b14e6021457b408b8006019c0de807b055e09ec8dc872d0dae022c07e916315b5022e0018067037a01ec4c840858d1e12ca040c4a900e6019c00181bd04f60ebc28f85be80e7019c0398b0b000629b41528ade80e7000c0de827b010201cc80191b88103000c3f08cec80e7032425440678006019c9888a0e80cf000c1d781ed0382285413d825f04d61a3c24540518c520142032c54f036e0f72028c1950b66444a00fc32700e214ac30c8317002e007c46a8875034e08fa00fc31f0a5a01c4032810b00e6005c116803b000618640798513003e0d741ce8081098618cc33782df0e5a1cac36b87a500ce0e0c13384b91a4a10b40288921010a4544797408592420c0c73481991f89019e03886330cde000c0798513065e01469888067010a01440fd93b3025d021655393b316c1019e5df83630f06019a040c4cf0a8a0df414b4073802e09041d7801e80d3000c248886123be3b34074401f8656007c01c80710c3214ac03480e112a101a6038831f003e00e494b85d900c60a5c0388619021614b418f832b05da18cc2a28039252e17642d28065094e23345eb86d9202a000c2b188610a3e128c13d401f80d20c7c46183a500e6177c8ee801f0906000c36f915b06d60802039c065063e168443e80030066120c36f915b00da0a7c1b58b4080db0d94455406984ce0196038831f04ea0c9c18b88bf081a25348de405d947e27fc52f865f146101365148a2323be27ca01fc00304f607a4340915b14da00a61848ade804b00d401280290f4e30fc6ab88910e0900a66228035004a08943d38ffa804b024401a4021806a39ec8108fff1e9a0b8c2cd401d82621064294873d093900661ac8890801700641d2831d09420c9c25583af0846105c212832900163d84135800304ee0abc02e804d026a12d403582b48017002c1368367045a018c00582bf015a071c22181d9003a0d148f4401d800601ec15a401984e6108c18e84a1064e0ebc20b8425065209bc005805d1ec21952005c86506ca038c00584750d15002e00181e71ec2175401682131a1e0ad2004c5bb20ad001618e831f210e005c7b6822d1d42440c7e3400380520064111800b0076008443891810ef21ae43b98769001203d4002806d1222243454a8b8f0006290400e8b8908220f040b78b5a803b1de435c82490f4a1dcc3b4857308620634191862b0a7a146c28b808506090016010800b08fe0064111803b10e246043bc86b901ea0024014801d02722a340018a39004a10a41ce90830a9e0012012c021027200a400c822310e22de46cd80a10d19007601480190446002c01d802110e246043bc87a50d721dcc3b48753001203d401f81cf109a01cc1978065003a2a249458d9b24fe1a345f9833500d20092039c627086a11640c783c1078648d4545841113e9019601d9181039e47ec53a8ce905fe) (ReplayFast.packedGroup 6 0x9bc136826104d6368c14e8311002600440358005041e096415c8036801309b4004803f0022008c1b88483002900fe88781c90022008c1b48039074a008201cc0011ebd008e0008f6e80430dc400a84a50596032c178401580023daa002c001199e3de479880830009002615e826d053a000c03987290df21cb400b826f04c20abc0d980090002000c03987290df200e446181e50436026c006c0890a3a2eba004c2bd23a60adc116829d0f6207240ab8119001a0024009c0011b46369410c8ddb1b9636dc6e48dd103a2013c06b82e507c5003684d8508801300040e481570232045c3d883a5001200344a5912b07ae133c0bb842d06ae22744154009802207240ab81091b46131408f807f065e0022008c0011ca500260008ccf06220e940048259000a3de2004c7590176015c03a91ad16b90016000821b1ef63cf47608f3101f23d72000c009064e00040108005001201c413a80f30006004c00a8011063e057c00b822d0f7e09ec3408067025617f47438045038201ec5a491da802b09ec34085bf055e2b6c23a8308802700241938009000a01c4009802104ea015418f8015004621f4072912b21a21682011c011202a084424b4013802200148868009002e000418f8013002a141c18081c9090611741088364802b004425140138022002418f800500e230640094009801209cc0028017045a022c00280030022019c0ad827b0002008c00a868f22b611f4585806514d90056002801100ce000423e88f28013001400b822d0116005401980010042001413a831d0006019c079834f004600243478425007d0026000931500122bda011c067262210941284015800a000400b822d011609ec00186810c361d541a7824f0eca4dd488187250e3647bc2a78b48801f4cb400b4005800a0c9c136826f000a0c7c0078014800b005c116826d0022368c13780150002036487086e50f1e021411c8005008e014c007805902aa45442868023087a120202cc26d04de00446d180d921c21b943c78017045a014c00784f7010a08e400082bf22a207e414581750045011e18e8017002a08b4052404384aa01ac236915a806f189434383a5167e18542e4828709f6137c59e4005802e0054116826d0022368c13780d921c21b943c78085046e0004002805322a21434011800f07b6050c2404005863a00dc1798015002e08b413680111b4609bc06c90e10dca1e3c0428239046e0a7400180730e5a1d44000800504860cbc36f848306e60dd40218cbb1f9500161368011002a005c1168da304de036487086e50f1e021411b801504da00446d1826f01b24384372878f010a443c0e4858502ee1ec400240438022085404c80a119760dc46fa4037802a005c116826d0022368c13780d921c21b943c78085056e426c11c8237006e07243d8831d221e16140bb80058d26001410a80990126028201bc001057a04ac14e826f0022090c36f895f0a4e0a3a011c011004500561368067025609ec14e8011002a0c7c137803702be077c15b82bd0dca000c00b80190f1e434c11680590e521c940238090802b019c0008011002a0adc00b8019065a426c02140478e2a011a021c01123a608fc461856f016e0724436401980ce0af404a401584de0c740088067002e08b413d82bd00060adc095829d01b2434c39487250e2a011c3df401382be4384372878f22a201e2000c01306ba0054000801f0066454400c403380ce10a401940018022005460c801306ba00048a8801900e2057c04090e08003004400a8c1900260d74033827b262a0d3c0958679002e08b400181db0dca1bb43c786a70122163c199800100de4dd4021872d0eb22fcc04380a30016134c3e740a3873a1f848ad8afa810f00848ac88c304ae3e3a00ac013063e005408d808700cd005618f8013002a021e0bc808a802b09ec1a78679002900a600187e101d207a48ad8028802b000c13d83af00761f8407482df22b61cb439287271616028c56f40138026005c11682bd00ce0ae41ae9151002209b413780a902be0a84372878f0122014c10386130a5a14ac04387cf0472005418d839d06b6001c1d7847f070502a60098017057a019c116831d014b0044054408580220212009c35d22a20044136826f002e368c17c822d0026057c87086e50f1e02440528067057e014c103808703ee08d40f783af046e087c30481d9048a18d2052c01100260d748a88017045a09b46d1826f02be4384372878f0122000c14e80730e521c54392812b056e011c0298327001d021e00888031f4632ec730404791fe0b341a785fd1d0e011402381c124f60d0c564816714c5004e008826d05f2005c1378013046e08e405282bf03ee02ac1d782bf051607e40e5821f0c120684122850f010e091a055c313001609f40e58288814b004c15b909b00220a7400b800304da09bc17c80730e5a1dec052831d045a02a600282150f7d0296095831f00220d3c04a84af06a2047c1d781b10fc2096c223828e812b09ec001829d0016107c34e86cf007604f2009c01104da368c137831f01b24384372878f002e08b414e81f30026019c042c82b23d232ec365401380220c7c06c822d000609dc010812b002620ac04291e8802704ac1168003002209ec1a7831d23a608fc2ab83af00761f84046934500261a548818f8281170044175808b012a)) (q (ReplayFast.packedGroup 5 0xd47a48f4b1e563ccc32a8f431e8213740e9853b0106035c174859d108900460018277002e002c01d82df0e4e1eb4392871b0e5a1b5c3bd828d04e608b4095800f1bb20bac069823906ba0e741a381450536136c9888011055a203c1a08ab701b601445b24011800200d479586551e823cfc3d381d301061084172804b18e2027c399400f80220d3a004c00502b61d740334007800609dc00b80050012002c01d82df0e4a1c6c00780671bb20bac11c82370026099c5428006802700040338dd90396087c001827504961b040d186f505aa058431082c50dd600d47a4801504ba11043fe400f802e0024005800304ee00140a3800f01e60414081813f0032004c0fb8245025211fc22480288027107c00b800b043e0c7400940199bb200a2009c001002e000c11c869726222a8c7a68f4307ca3cfa007c005002e002c13a824b00da09d43a0831d04c500260008005025a1d741a740078002333c11687b721363d247a58f2b1e9a3ccc7a08595105100160028329000e001400c8016800f0004009829d000601cc396875904da368c002834904de098400b822d0016001c2f5800923d21b2c41588c315a2006c117808f010614ec65d8595085a0d7438086ff1242140411486af0f3a02742e091ad262204d45264009883a005c00581cb04fa08dc11c831d0011001e0028017001609f4009826d04c21f7c00082bf053a000c03987290df2005c0f28237001e18240ec81f90432086c00a8245000e0bec0204015802a01ac22d8c630c2214740f0401593f2318c0f1851d14ad004e000800502a209bc1368017045a107c212831d04fa004c8f493290d9609c44154013802e08dc11c8009850a0f6a002c001000a00245138a03069e3dbc75e80011eda09ec2bb85152642005c116829d04c209bc79c8e531ee23cbc06b85950bda1c3c24287d4801309b400280671b46005c1168005057a0d3c00182b7053a01cc3df872d0e4e1dec3d68009002300ec3f0849b161621ec3504009853a000c039872b0f4a1ca438a8017045a09ec34091d30256308408483af001249ec0f28049047e155c2c0400984f62b3456b806514c50016000800504da09bc14c4005800209b413780d1000a005c116826d1b4600441ae8023002614ec114838106f60022009c0011e5d002600a845f0002005401c817b12423ad2002c00104de09b4068829d000601cc39486f9002e08b4136826100120014010831100260044011837118c600c40ce806b0a9e0782010c0730e521be413580430622004a002c005074a0044011836906e200e400a88cd094e0082002c063053a000c039872d0d761ca438a86f9045a) (ReplayFast.packedGroup 4 0x1dc1488003064213dc66e83af01d62d0a004c005000e0ca400b87f3000601dc1058061055209a40058c59006645b403e829f067e02f4337803b05be1cb435d832100263afc008839d09061b7c004915b1681004e24684e123be10e2008d3111689002e1548269000609dc005800d8416000c01d82790e5a1aec030800d11864564046866b1d7e0822006c003007609e439387ad0e5a1dec0f2800f000209e439686bb0ef61ca437c82ad043a00740618ebf00220e7455e915b0e1a0032008caab177a477c5e0400b8652000c105806103920edc335849926ea1cb435d83af15024d22004c001014e0db2003c001000a005c00380331bb208e411b800904e609a42e188a10016108c20e80d303961a4c17c831d125a016c034832509b1002e3ae803280130bac6ec80030c361d0c214842300c6072c069835d073a017c00480f3020e037c43e802702d619bc98882df0e521cb439286c70dae1c6c00582ab0cb227ec51784770329002e0008ccf1e923d2c7958f4d1e82009479f81d30a7616e40e640098c36108c06984290396376413a82f9001207dc37a80e7048a11fc18340098e8609d41ec861b084610a4034831d0bed001e00b8005000e09cc1348da30012002c146801100ce072c6ec82eb047208dc1f68a850002019c6ec87b72136))) (q (q (ReplayFast.packedGroup 3 0x14000832702b500061368005064e0014137831f0002034200bc00103d5005600080cc8027000479f40118472005a006c0011c99002e0008f4a8013000479540078002086a002c007065200141058009001a00f46c4826704e600ac005400d8012001c194800504160aa4134800d0022000400180670c760aac14f804d18ba43443ab40118642001a006c007000a0024194800d04820c84000863b0ec23172006c007000a0024105806100c6000c033802d0baa079c13c82ab055a1cb452f86bb012e3afc19e8f60801709fc01787b6801300040038329000a082c00b800904ce09cc015812d001a0004194802b069e) (ReplayFast.packedGroup 2 0x1418f8055000e01f43338015116244aa003c003003e0c7c28981e50a0e0044070803b043e09e4394872d0e4e1be43bd87ad001e001c156829f101e006c86886d30029006e3358aa322fe02fa00cc00500e2000c16680050002007c18f851304ea092c00c806700ba049c32a800b0026002406a800c8033)) (q (ReplayFast.packedGroup 1 0x9e439686d7001e002c0098017001a03c4004400f80ce000c0f386eb055a0aac8b28a5f08f22bfc7b083af112d001e00283270002255400c810304ce) (ReplayFast.packedGroup 0 0x2832b000a01c4002831f02be00640798001003e001c031800302f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25949 : (runProg 6 (evenMask 217) (s25949,get4 s25949 0) p25949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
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
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h94 h100 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4028,(R Z7655 u44 44),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R (R Z4920 u78 78) u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2215,Z6008,Z2215,Z2215⟩,⟨Z3106,(R Z6824 u44 44),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4210 u84 84) u96 96),(R Z7843 u44 44),(R u1 Z199 1)⟩,⟨Z1361,(R Z5125 u78 78),Z1361,Z1361⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z6186 u82 82),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3273 63),(R (R Z6996 u44 44) u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4543 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1786 u36 36),(R (R Z5291 u84 84) u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2609 49),(R Z6473 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3524,Z7162,Z3524,Z3524⟩⟩,⟨⟨(R Z695 u30 30),(R Z4759 u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z1961 104),(R (R Z5731 u96 96) u126 126),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6683 u44 44) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3765,(R Z7297 u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4078 u96 96),(R Z7687 u118 118),(R u65 Z30 65)⟩,⟨(R Z996 u24 24),Z4982,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2278,(R Z6038 u70 70),Z2278,Z2278⟩,⟨Z3124,Z6870,Z3124,Z3124⟩⟩,⟨⟨Z300,(R Z4326 u96 96),Z300,Z300⟩,⟨Z1400,(R Z5163 u78 78),Z1400,Z1400⟩,⟨(R u104 Z2491 104),(R Z6222 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3328,(R (R Z7028 u44 44) u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z551 79),Z4610,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5477,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2669,Z6555,Z2669,Z2669⟩,⟨Z3596,(R (R Z7183 u44 44) u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z748 79),(R Z4801 u93 93),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2059 104),Z5792,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u113 Z2943 113),(R Z6712 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3827,Z7359,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4124 u78 78) u84 84),Z7756,(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5011 u96 96) u126 126),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2331,(R Z6086 u70 70),Z2331,Z2331⟩,⟨(R Z3201 u30 30),(R (R Z6896 u44 44) u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z375 u40 40),Z4448,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1464,(R (R Z5211 u84 84) u96 96),Z1464,Z1464⟩,⟨(R u113 Z2527 113),(R Z6274 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3418,(R Z7050 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z599,Z4686,Z599,Z599⟩,⟨Z1897,Z5621,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R Z6584 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,(R Z7229 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z766 15),(R Z4854 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R Z5837 u126 126),Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z6745,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3868,(R Z7449 u85 85),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,(R Z4166 u78 78),(R Z7792 u118 118),Z141⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5058 u78 78) u84 84),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2356,Z6139,Z2356,Z2356⟩,⟨(R u127 Z3252 127),(R Z6922 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4518 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1659,(R (R Z5256 u84 84) u93 93),Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R Z6346 u85 85),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,Z7117,Z3465,Z3465⟩⟩,⟨⟨Z618,(R Z4732 u126 126),Z618,Z618⟩,⟨Z1930,(R Z5683 u93 93),Z1930,Z1930⟩,⟨(R u63 Z2820 63),(R Z6654 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3718,(R Z7269 u82 82),Z3718,Z3718⟩⟩,⟨⟨(R Z888 u26 26),Z4894,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u42 Z2142 42),(R Z5963 u82 82),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3057 127),Z6767,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3976,(R Z7607 u44 44),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4040,(R Z7673 u44 44),(R u1 Z18 1)⟩,⟨Z974,(R (R Z4926 u84 84) u96 96),Z974,Z974⟩,⟨Z2229,Z6015,Z2229,Z2229⟩,⟨Z3111,Z6839,Z3111,Z3111⟩⟩,⟨⟨(R u1 Z213 1),(R Z4220 u84 84),(R Z7847 u44 44),(R u1 Z213 1)⟩,⟨Z1375,(R (R Z5140 u78 78) u96 96),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7000 u70 70),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨Z512,(R Z4547 u96 96),Z512,Z512⟩,⟨Z1791,(R Z5308 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2632 113),Z6482,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R Z7166 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z727 15),(R Z4765 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1990,(R (R Z5742 u96 96) u126 126),Z1990,Z1990⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6692,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3773,Z7320,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4090,Z7737,(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),(R Z4990 u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u100 Z2288 100),(R Z6055 u70 70),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3128 63),(R (R Z6876 u44 44) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4356,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1404,(R Z5169 u78 78),Z1404,Z1404⟩,⟨Z2496,(R Z6234 u85 85),Z2496,Z2496⟩,⟨Z3359,(R (R Z7032 u70 70) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z562,(R Z4618 u126 126),Z562,Z562⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5504,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2673 u36 36),Z6560,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3616,(R Z7187 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z752 79),Z4811,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5807,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2953 113),(R Z6719 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3831,(R Z7391 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4138 u78 78),(R (R Z7761 u44 44) u118 118),(R u1 Z91 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5027,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2341,(R Z6091 u70 70),Z2341,Z2341⟩,⟨(R u63 Z3235 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4460,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1473,(R (R Z5235 u84 84) u93 93),Z1473,Z1473⟩,⟨(R u113 Z2531 113),Z6282,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3436,Z7058,Z3436,Z3436⟩⟩,⟨⟨Z605,(R Z4708 u126 126),Z605,Z605⟩,⟨Z1907,Z5640,Z1907,Z1907⟩,⟨Z2756,(R Z6594 u118 118),Z2756,Z2756⟩,⟨Z3665,(R Z7235 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4858 u96 96) u126 126),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u42 Z2089 42),(R Z5871 u126 126),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3018,(R (R Z6749 u82 82) u85 85),Z3018,Z3018⟩,⟨Z3878,(R (R Z7482 u44 44) u85 85),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z153,(R Z4180 u78 78),(R Z7811 u44 44),Z153⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z5064 u78 78) u84 84),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u42 Z2360 42),Z6155,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3258 127),(R (R Z6936 u70 70) u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4522 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5265 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z6412,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R Z7132 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z622 15),(R Z4739 u93 93),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1934,(R Z5717 u96 96),Z1934,Z1934⟩,⟨(R u127 Z2837 127),Z6663,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,(R Z7282 u82 82),Z3733,Z3733⟩⟩,⟨⟨Z926,(R Z4900 u126 126),Z926,Z926⟩,⟨(R u42 Z2146 42),Z5978,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3068,Z6776,Z3068,Z3068⟩,⟨Z3990,(R Z7624 u44 44),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4054 u84 84),(R Z7679 u44 44),(R u65 Z22 65)⟩,⟨Z984,(R Z4934 u84 84),Z984,Z984⟩,⟨Z2238,(R Z6022 u118 118),Z2238,Z2238⟩,⟨Z3116,Z6844,Z3116,Z3116⟩⟩,⟨⟨Z249,(R Z4240 u84 84),(R Z7851 u118 118),Z249⟩,⟨Z1387,(R (R Z5145 u78 78) u96 96),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R (R Z7007 u70 70) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4551 u96 96) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5312 u84 84) u126 126),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2636 113),Z6535,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3559,Z7171,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z735 15),(R Z4771 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2003,(R Z5747 u96 96),Z2003,Z2003⟩,⟨(R u49 Z2917 49),Z6700,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3795,Z7334,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4106,Z7742,(R u1 Z40 1)⟩,⟨Z1142,(R Z5000 u93 93),Z1142,Z1142⟩,⟨Z2317,(R Z6067 u70 70),Z2317,Z2317⟩,⟨(R u127 Z3162 127),Z6880,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4364,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1414,(R Z5183 u78 78),Z1414,Z1414⟩,⟨(R u49 Z2510 49),Z6254,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R (R Z7036 u70 70) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z586,Z4636,Z586,Z586⟩,⟨Z1873,(R Z5599 u96 96),Z1873,Z1873⟩,⟨(R Z2695 u84 84),Z6566,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3620,(R (R Z7199 u82 82) u85 85),Z3620,Z3620⟩⟩,⟨⟨Z758,Z4834,Z758,Z758⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z5813 u126 126),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2961,(R Z6727 u70 70),Z2961,Z2961⟩,⟨Z3858,Z7396,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4147 u78 78) u96 96),Z7765,(R u65 Z115 65)⟩,⟨Z1251,Z5047,Z1251,Z1251⟩,⟨Z2347,(R Z6099 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R (R Z6909 u70 70) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4472 u93 93) u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5243 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6292,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,Z7067,Z3452,Z3452⟩⟩,⟨⟨Z610,Z4716,Z610,Z610⟩,⟨Z1917,(R (R Z5655 u93 93) u96 96),Z1917,Z1917⟩,⟨(R Z2775 u22 22),Z6599,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3677,(R Z7251 u82 82),Z3677,Z3677⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4873,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,(R Z5935 u44 44),Z2121,Z2121⟩,⟨(R u63 Z3030 63),(R Z6755 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3882,Z7589,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4187 u78 78) u126 126),(R Z7817 u118 118),(R Z166 u36 36)⟩,⟨(R u90 Z1330 90),(R (R Z5071 u78 78) u84 84),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2364,Z6160,Z2364,Z2364⟩,⟨(R u63 Z3265 63),(R Z6974 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z455,(R Z4532 u96 96),Z455,Z455⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5281 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6436,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,Z7136,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z657 79),Z4748,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1944,(R Z5722 u96 96),Z1944,Z1944⟩,⟨(R u127 Z2852 127),Z6672,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3756,(R (R Z7286 u44 44) u82 82),Z3756,Z3756⟩⟩,⟨⟨Z939,(R Z4906 u78 78),Z939,Z939⟩,⟨(R u42 Z2156 42),Z5991,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3089,(R Z6787 u85 85),Z3089,Z3089⟩,⟨Z4000,Z7643,Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R Z7683 u118 118),(R u65 Z26 65)⟩,⟨(R Z991 u24 24),Z4958,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2274,(R Z6030 u70 70),Z2274,Z2274⟩,⟨Z3120,(R Z6854 u118 118),Z3120,Z3120⟩⟩,⟨⟨Z262,(R (R Z4251 u84 84) u126 126),Z262,Z262⟩,⟨Z1392,(R Z5159 u78 78),Z1392,Z1392⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6216 u44 44) u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3324,(R (R Z7014 u70 70) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z543 79),Z4600,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5460 u96 96),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2658,Z6548,Z2658,Z2658⟩,⟨Z3585,(R Z7176 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z744 79),(R Z4780 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2009 104),(R (R Z5751 u96 96) u126 126),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2929 49),Z6707,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3813,(R Z7341 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4118 u126 126),(R Z7746 u118 118),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),(R Z5007 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2327,(R Z6079 u70 70),Z2327,Z2327⟩,⟨Z3188,(R Z6885 u70 70),Z3188,Z3188⟩⟩,⟨⟨Z353,(R Z4428 u96 96),Z353,Z353⟩,⟨(R u90 Z1424 90),(R (R Z5189 u78 78) u126 126),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2522 49),Z6260,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3395,(R Z7043 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z590 u44 44),(R Z4646 u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1892,(R Z5606 u96 96),Z1892,Z1892⟩,⟨(R u49 Z2706 49),Z6579,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,(R (R Z7222 u44 44) u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),(R Z4840 u93 93),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5828,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u42 Z2971 42),(R Z6733 u85 85),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3862,(R Z7424 u85 85),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4155 u78 78),(R Z7774 u118 118),(R u65 Z127 65)⟩,⟨(R Z1260 u26 26),(R Z5053 u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2351,Z6130,Z2351,Z2351⟩,⟨(R u127 Z3248 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4508 u93 93),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R (R Z5247 u84 84) u93 93) u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2540 113),(R Z6316 u85 85),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,Z7112,Z3458,Z3458⟩⟩,⟨⟨Z614,Z4724,Z614,Z614⟩,⟨Z1922,(R (R Z5661 u93 93) u96 96),Z1922,Z1922⟩,⟨(R u63 Z2808 63),Z6615,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3686,(R (R Z7255 u82 82) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2133 u106 106),(R Z5955 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6761 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3923,Z7594,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4204 u84 84),Z7837,(R u100 Z182 100)⟩,⟨Z1343,(R Z5100 u78 78),Z1343,Z1343⟩,⟨Z2368,(R Z6170 u82 82),Z2368,Z2368⟩,⟨(R u63 Z3269 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4539 u96 96),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u100 Z1751 100),(R Z5286 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2594,Z6454,Z2594,Z2594⟩,⟨Z3510,(R Z7150 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z682,(R Z4753 u78 78),Z682,Z682⟩,⟨(R Z1950 u40 40),(R Z5727 u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2870,(R Z6678 u44 44),Z2870,Z2870⟩,⟨Z3761,(R (R Z7290 u82 82) u118 118),Z3761,Z3761⟩⟩,⟨⟨Z961,(R Z4916 u78 78),Z961,Z961⟩,⟨(R Z2210 u44 44),Z5996,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6792 u85 85),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z4014,Z7648,Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4034,(R Z7662 u44 44),(R u1 Z9 1)⟩,⟨Z969,(R Z4922 u84 84),Z969,Z969⟩,⟨Z2217,(R Z6011 u44 44),Z2217,Z2217⟩,⟨Z3107,Z6825,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4211 u84 84) u96 96),(R (R Z7844 u44 44) u118 118),(R u1 Z200 1)⟩,⟨Z1362,(R (R Z5135 u78 78) u93 93),Z1362,Z1362⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6194 u82 82),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3274 63),(R Z6997 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4544 u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1787 u36 36),(R Z5299 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2610 49),(R Z6474 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,(R Z7163 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R Z696 u30 30),(R Z4762 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5739 u96 96),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6686 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3767,(R (R Z7302 u44 44) u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4080 u96 96),Z7733,(R u65 Z32 65)⟩,⟨Z1037,Z4987,Z1037,Z1037⟩,⟨(R u100 Z2285 100),(R Z6040 u70 70),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3125 63),Z6873,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4328 u96 96),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1401,(R (R Z5164 u78 78) u126 126),Z1401,Z1401⟩,⟨Z2492,(R (R Z6226 u82 82) u118 118),Z2492,Z2492⟩,⟨Z3351,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),Z4612,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1858 100),Z5484,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2670 u36 36),Z6556,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3613,(R Z7184 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),(R Z4802 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2060 104),(R Z5795 u126 126),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u113 Z2946 113),(R Z6713 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3828,(R Z7360 u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z88,(R Z4129 u78 78),Z7758,Z88⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5021,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2338,(R Z6087 u70 70),Z2338,Z2338⟩,⟨(R u63 Z3232 63),(R Z6898 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4454,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1465,(R Z5213 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2528 113),(R Z6276 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R Z7052 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z601,(R Z4690 u126 126),Z601,Z601⟩,⟨Z1899,Z5623,Z1899,Z1899⟩,⟨(R u113 Z2743 113),Z6587,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,(R Z7232 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z767 15),(R Z4855 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u42 Z2084 42),(R Z5865 u126 126),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u90 Z2995 90),(R Z6746 u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3873,(R Z7450 u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z146,(R Z4174 u78 78),Z7793,Z146⟩,⟨(R u90 Z1317 90),(R (R Z5060 u78 78) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2357,Z6148,Z2357,Z2357⟩,⟨(R u127 Z3253 127),(R (R Z6927 u44 44) u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4519 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5259 u84 84) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z6409,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,Z7128,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z619 15),(R Z4733 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1931,(R Z5702 u93 93),Z1931,Z1931⟩,⟨(R u63 Z2824 63),(R Z6655 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3719,(R (R Z7270 u82 82) u118 118),Z3719,Z3719⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4897 u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u42 Z2143 42),Z5966,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3061 127),Z6769,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z3978 u78 78),Z7609,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4042,Z7674,(R u65 Z19 65)⟩,⟨Z978,(R Z4928 u84 84),Z978,Z978⟩,⟨Z2230,Z6016,Z2230,Z2230⟩,⟨Z3112,Z6840,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z233 65),(R Z4224 u84 84),(R (R Z7848 u44 44) u118 118),(R u65 Z233 65)⟩,⟨Z1376,(R (R Z5142 u78 78) u96 96),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6199 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7001 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z513 15),(R Z4548 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u100 Z1796 100),(R (R Z5309 u84 84) u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),(R Z6486 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,Z7167,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z728 15),(R Z4766 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1999 u40 40),(R Z5744 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6694 u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3774,(R Z7330 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,Z7738,(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R (R Z4991 u93 93) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2291 u106 106),(R Z6062 u70 70),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3136 63),(R Z6877 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4358,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1411,(R Z5170 u78 78),Z1411,Z1411⟩,⟨(R u104 Z2497 104),Z6242,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3372,(R Z7033 u70 70),Z3372,Z3372⟩⟩,⟨⟨Z565,(R Z4620 u126 126),Z565,Z565⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5505 u126 126),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2681 100),(R Z6562 u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3617,(R (R Z7190 u82 82) u85 85),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z753 79),(R Z4812 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2065 104),(R Z5810 u126 126),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2955 113),(R Z6721 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3832,Z7392,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4140 u78 78),(R Z7762 u44 44),(R u1 Z92 1)⟩,⟨Z1235,(R Z5028 u126 126),Z1235,Z1235⟩,⟨Z2342,(R (R Z6094 u70 70) u118 118),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R (R Z6904 u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4462,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1553,(R (R Z5236 u84 84) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2532 113),(R Z6286 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,Z7062,Z3437,Z3437⟩⟩,⟨⟨Z606,Z4710,Z606,Z606⟩,⟨Z1911,Z5648,Z1911,Z1911⟩,⟨Z2764,(R Z6595 u118 118),Z2764,Z2764⟩,⟨Z3668,(R (R Z7236 u82 82) u118 118),Z3668,Z3668⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4868,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u42 Z2090 42),(R Z5872 u126 126),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3019 63),(R Z6751 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3879,(R Z7483 u85 85),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z158,(R Z4182 u78 78),(R Z7813 u118 118),Z158⟩,⟨(R u90 Z1324 90),(R (R Z5065 u78 78) u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u42 Z2361 42),Z6156,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3259 127),(R (R Z6966 u44 44) u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4523 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5266 u84 84) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6414,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,Z7133,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z630 15),(R Z4740 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1941,(R Z5719 u96 96),Z1941,Z1941⟩,⟨(R u127 Z2841 127),Z6664,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3735,(R (R Z7283 u44 44) u82 82),Z3735,Z3735⟩⟩,⟨⟨Z934,Z4901,Z934,Z934⟩,⟨(R u42 Z2153 42),Z5982,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3071,(R Z6777 u118 118),Z3071,Z3071⟩,⟨Z3991,(R (R Z7625 u44 44) u118 118),Z3991,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u84 84),(R (R Z7680 u44 44) u118 118),(R u65 Z23 65)⟩,⟨Z985,(R Z4935 u84 84),Z985,Z985⟩,⟨Z2240,(R Z6023 u118 118),Z2240,Z2240⟩,⟨Z3117,Z6845,Z3117,Z3117⟩⟩,⟨⟨Z251,(R Z4244 u84 84),(R Z7852 u118 118),Z251⟩,⟨Z1388,(R (R Z5146 u78 78) u96 96),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R (R Z7011 u44 44) u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4552 u96 96) u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u100 Z1846 100),(R (R Z5443 u93 93) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2647,Z6536,Z2647,Z2647⟩,⟨Z3572,(R Z7172 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4773 u84 84) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2004 104),(R Z5748 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2920 49),(R Z6702 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3799,Z7335,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4108,(R Z7743 u44 44),(R u1 Z41 1)⟩,⟨(R Z1153 u24 24),(R Z5003 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R Z6068 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6881 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4366 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1415 u26 26),(R (R Z5186 u78 78) u126 126),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2511 49),Z6255,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R Z7037 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z587 u44 44),Z4638,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1874,(R Z5600 u96 96),Z1874,Z1874⟩,⟨Z2700,Z6567,Z2700,Z2700⟩,⟨Z3632,(R Z7215 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z759 15),Z4836,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5815 u126 126),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2965,(R Z6728 u70 70),Z2965,Z2965⟩,⟨Z3859,(R Z7397 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4148 u78 78) u96 96),(R Z7766 u118 118),(R u65 Z116 65)⟩,⟨Z1254,(R Z5050 u126 126),Z1254,Z1254⟩,⟨Z2348,(R Z6102 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3243 63),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z406,(R Z4480 u93 93),Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5244 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6310 u85 85),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3454,(R (R Z7077 u44 44) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z611,(R Z4718 u126 126),Z611,Z611⟩,⟨Z1918,(R (R Z5657 u93 93) u96 96),Z1918,Z1918⟩,⟨(R Z2776 u22 22),Z6600,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3680,(R (R Z7252 u44 44) u82 82),Z3680,Z3680⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4874,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2122,Z5943,Z2122,Z2122⟩,⟨(R u63 Z3035 63),(R Z6756 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3884,Z7591,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4188 u78 78) u126 126),(R Z7833 u44 44),(R Z167 u36 36)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R (R Z5072 u78 78) u84 84) u126 126),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u42 Z2365 42),(R Z6162 u118 118),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3266 63),(R (R Z6977 u44 44) u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,(R Z4536 u96 96),Z459,Z459⟩,⟨Z1712,(R Z5282 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2570 113),Z6438,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z659 79),Z4749,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1945 u40 40),(R Z5723 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2855,(R Z6674 u44 44),Z2855,Z2855⟩,⟨Z3758,(R Z7287 u82 82),Z3758,Z3758⟩⟩,⟨⟨Z940,(R Z4908 u78 78),Z940,Z940⟩,⟨(R (R u42 Z2159 42) u44 44),Z5992,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R Z3092 u44 44),(R (R Z6788 u44 44) u85 85),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4006 u96 96),Z7644,(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4072,Z7684,(R u65 Z27 65)⟩,⟨(R Z992 u24 24),(R Z4965 u126 126),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2275,(R Z6031 u70 70),Z2275,Z2275⟩,⟨Z3121,(R Z6858 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4252 u84 84) u126 126),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1393,(R Z5160 u78 78),Z1393,Z1393⟩,⟨(R Z2477 u44 44),(R Z6218 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3325,(R Z7015 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z544 79),Z4604,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u100 Z1853 100),(R Z5461 u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2660,(R Z6549 u44 44),Z2660,Z2660⟩,⟨Z3589,(R Z7178 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),(R Z4781 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2029,(R (R Z5752 u96 96) u126 126),Z2029,Z2029⟩,⟨(R u49 Z2930 49),Z6708,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3816,Z7356,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u126 126),Z7747,(R u1 Z45 1)⟩,⟨(R u88 Z1165 88),(R Z5008 u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2328,(R (R Z6082 u44 44) u70 70),Z2328,Z2328⟩,⟨Z3194,(R Z6889 u70 70),Z3194,Z3194⟩⟩,⟨⟨Z354,Z4434,Z354,Z354⟩,⟨Z1430,(R Z5190 u78 78),Z1430,Z1430⟩,⟨(R u49 Z2524 49),Z6262,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,(R Z7047 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z591 u44 44),(R Z4648 u126 126),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1893,(R (R Z5607 u96 96) u126 126),Z1893,Z1893⟩,⟨(R u49 Z2707 49),Z6580,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7223 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z763 15),(R Z4850 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5832,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u42 Z2977 42),Z6738,(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3863,(R (R Z7429 u44 44) u85 85),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4156 u78 78),Z7786,(R u65 Z128 65)⟩,⟨(R u90 Z1264 90),Z5054,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2352,Z6131,Z2352,Z2352⟩,⟨(R u127 Z3249 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4510 u93 93) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5249 u84 84) u93 93),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2541,(R (R Z6330 u44 44) u85 85),Z2541,Z2541⟩,⟨Z3460,(R Z7113 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z615,(R Z4726 u126 126),Z615,Z615⟩,⟨Z1923,(R (R (R Z5662 u93 93) u96 96) u126 126),Z1923,Z1923⟩,⟨(R u63 Z2811 63),Z6616,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3688,(R Z7256 u82 82),Z3688,Z3688⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4880,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2134 u106 106),Z5958,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z3931 u96 96),Z7597,(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4206 u84 84) u93 93),(R Z7838 u118 118),(R u100 Z185 100)⟩,⟨Z1345,(R (R Z5101 u78 78) u126 126),Z1345,Z1345⟩,⟨Z2376,(R Z6172 u82 82),Z2376,Z2376⟩,⟨(R u63 Z3270 63),(R Z6981 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z470,(R Z4540 u96 96),Z470,Z470⟩,⟨(R u100 Z1754 100),(R Z5288 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2596 49),Z6455,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3517,(R Z7158 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z689,(R Z4755 u78 78),Z689,Z689⟩,⟨(R u104 Z1951 104),(R Z5728 u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2880 u40 40),(R Z6679 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3762,(R Z7291 u82 82),Z3762,Z3762⟩⟩,⟨⟨(R Z964 u84 84),(R Z4917 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2211 u44 44),Z5998,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3096 u44 44),Z6808,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z4016,Z7649,Z4016,Z4016⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4036,Z7663,(R u1 Z11 1)⟩,⟨Z972,(R Z4924 u84 84),Z972,Z972⟩,⟨Z2218,(R Z6012 u44 44),Z2218,Z2218⟩,⟨Z3108,Z6826,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4212 u84 84) u96 96),(R Z7845 u44 44),(R u1 Z201 1)⟩,⟨Z1364,(R (R Z5136 u78 78) u93 93),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),(R Z6998 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4545 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1788 u36 36),(R (R Z5302 u84 84) u126 126),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2621 113),(R Z6476 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,(R Z7164 u44 44),Z3536,Z3536⟩⟩,⟨⟨(R Z697 u30 30),(R Z4763 u78 78),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1977,(R Z5740 u96 96),Z1977,Z1977⟩,⟨(R u88 Z2892 88),(R Z6688 u44 44),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3769,(R Z7304 u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4086,Z7735,(R u65 Z34 65)⟩,⟨Z1038,Z4988,Z1038,Z1038⟩,⟨(R u100 Z2286 100),(R Z6050 u70 70),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3126 63),(R Z6874 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4336,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1402,(R Z5166 u78 78),Z1402,Z1402⟩,⟨(R u104 Z2494 104),(R Z6230 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3352,(R (R Z7030 u44 44) u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),Z4614,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1859 100),Z5486,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2671 u36 36),Z6558,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3614,(R Z7185 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z750 79),Z4804,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5803,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2947 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3829,Z7366,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4130 u78 78),(R Z7759 u44 44),(R u1 Z89 1)⟩,⟨(R u88 Z1218 88),Z5025,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2339,(R Z6088 u70 70),Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4456,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),(R Z5214 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2529 113),Z6278,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3433,(R Z7053 u85 85),Z3433,Z3433⟩⟩,⟨⟨Z602,(R Z4692 u126 126),Z602,Z602⟩,⟨Z1900,Z5628,Z1900,Z1900⟩,⟨(R (R Z2750 u85 85) u118 118),Z6588,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3651,(R (R Z7233 u44 44) u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z768 15),(R Z4856 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u42 Z2086 42),Z5869,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u90 Z3006 90),Z6747,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3874,(R (R Z7451 u85 85) u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z147,(R Z4176 u78 78),(R Z7809 u44 44),Z147⟩,⟨(R u90 Z1318 90),(R (R (R Z5061 u78 78) u84 84) u93 93),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2358,(R Z6151 u44 44),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z6929 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4520 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5260 u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6410,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,Z7129,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z620 15),(R Z4734 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1932,(R Z5703 u93 93),Z1932,Z1932⟩,⟨(R u63 Z2826 63),(R Z6656 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3721,(R (R Z7278 u44 44) u82 82),Z3721,Z3721⟩⟩,⟨⟨Z917,Z4898,Z917,Z917⟩,⟨(R u42 Z2144 42),Z5968,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3062 127),(R Z6774 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z3982 u84 84),(R Z7618 u44 44),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4046 u126 126),Z7677,(R u65 Z20 65)⟩,⟨Z979,(R Z4929 u84 84),Z979,Z979⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨Z3113,Z6842,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z238 65),(R Z4232 u84 84),(R Z7849 u118 118),(R u65 Z238 65)⟩,⟨Z1381,(R (R Z5143 u78 78) u96 96),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6200 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R (R Z7004 u44 44) u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4549 u96 96) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u100 Z1799 100),(R Z5310 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2634 113),(R Z6487 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3555,Z7169,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4767 u78 78) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2001 u40 40),(R Z5745 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,(R Z6695 u118 118),Z2912,Z2912⟩,⟨Z3793,Z7331,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4098,(R Z7739 u118 118),(R u1 Z38 1)⟩,⟨Z1129,(R Z4993 u93 93),Z1129,Z1129⟩,⟨Z2295,(R Z6063 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3138 63),Z6878,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4360,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1412,(R (R Z5171 u78 78) u126 126),Z1412,Z1412⟩,⟨Z2503,Z6244,Z2503,Z2503⟩,⟨Z3375,(R (R Z7034 u70 70) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z577,Z4628,Z577,Z577⟩,⟨(R u100 Z1868 100),(R (R Z5587 u93 93) u96 96),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2687 100),(R Z6563 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3618,(R (R Z7192 u82 82) u85 85),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z754 79),(R Z4827 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2066 104),Z5811,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2956 113),(R Z6723 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3847,(R Z7393 u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4145 u78 78) u96 96),Z7763,(R u1 Z102 1)⟩,⟨Z1247,Z5032,Z1247,Z1247⟩,⟨Z2343,(R (R Z6095 u70 70) u118 118),Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R (R Z6905 u70 70) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4466 u126 126),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5238 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z6290,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3439,(R Z7063 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z607,Z4712,Z607,Z607⟩,⟨Z1912,Z5650,Z1912,Z1912⟩,⟨Z2765,(R Z6596 u118 118),Z2765,Z2765⟩,⟨Z3670,(R Z7237 u82 82),Z3670,Z3670⟩⟩,⟨⟨Z811,Z4870,Z811,Z811⟩,⟨(R u42 Z2093 42),(R Z5887 u82 82),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u63 Z3024 63),(R Z6752 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3880,Z7568,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4184 u78 78),Z7814,(R Z164 u36 36)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5069 u78 78) u84 84),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2362,Z6158,Z2362,Z2362⟩,⟨(R u127 Z3263 127),(R Z6968 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4524 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5267 u84 84) u96 96) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6416,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,Z7134,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z631 15),Z4742,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1942,(R Z5720 u96 96),Z1942,Z1942⟩,⟨(R u127 Z2847 127),(R Z6666 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3738,(R (R Z7284 u44 44) u82 82),Z3738,Z3738⟩⟩,⟨⟨Z935,(R Z4903 u126 126),Z935,Z935⟩,⟨(R u42 Z2154 42),Z5983,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3073,Z6778,Z3073,Z3073⟩,⟨Z3992,(R Z7626 u44 44),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R Z7681 u44 44),(R u65 Z24 65)⟩,⟨Z986,(R (R Z4936 u84 84) u126 126),Z986,Z986⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨Z3118,(R Z6846 u118 118),Z3118,Z3118⟩⟩,⟨⟨Z258,(R Z4246 u84 84),Z258,Z258⟩,⟨Z1389,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1389,Z1389⟩,⟨Z2454,(R (R Z6214 u44 44) u82 82),Z2454,Z2454⟩,⟨Z3322,(R Z7012 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z531 15),Z4590,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5455 u96 96),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2652,Z6540,Z2652,Z2652⟩,⟨Z3575,(R (R Z7173 u82 82) u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z742 79),(R Z4775 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2006 104),(R (R Z5749 u96 96) u126 126),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2921 49),(R Z6703 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3800,(R Z7338 u44 44),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4112,Z7744,(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),(R Z5004 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,(R Z6071 u70 70),Z2319,Z2319⟩,⟨(R (R Z3175 u93 93) u126 126),Z6882,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4422 u93 93),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1416 u26 26),(R Z5187 u78 78),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2515 49),Z6256,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R (R Z7038 u82 82) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R Z588 u44 44),Z4642,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1886,(R Z5604 u96 96),Z1886,Z1886⟩,⟨(R u49 Z2701 49),Z6568,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3633,(R Z7217 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z760 15),(R Z4837 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2070 104),(R Z5816 u126 126),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2966,(R (R Z6729 u70 70) u118 118),Z2966,Z2966⟩,⟨Z3860,(R Z7413 u85 85),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4153 u78 78),Z7767,(R u65 Z117 65)⟩,⟨(R Z1256 u26 26),Z5051,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u42 Z2349 42),(R Z6103 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3244 63),(R (R Z6913 u70 70) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4500 u93 93),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5245 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6312 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R Z7102 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z612,(R Z4720 u126 126),Z612,Z612⟩,⟨Z1919,(R (R Z5659 u93 93) u96 96),Z1919,Z1919⟩,⟨(R Z2778 u22 22),(R Z6611 u44 44),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3682,(R Z7253 u82 82),Z3682,Z3682⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4875 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2130 u106 106),Z5951,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3036 63),(R (R Z6759 u44 44) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3885,(R Z7592 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z172,(R Z4194 u84 84),(R (R Z7835 u44 44) u118 118),Z172⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5091 u78 78) u96 96),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u42 Z2366 42),(R Z6163 u118 118),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3267 63),(R Z6978 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z460,(R Z4537 u96 96),Z460,Z460⟩,⟨(R Z1735 u36 36),(R Z5283 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2575 113),(R Z6442 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3505,Z7141,Z3505,Z3505⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z4750 u126 126),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z1946 u40 40),(R (R Z5724 u96 96) u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2859,(R Z6675 u44 44),Z2859,Z2859⟩,⟨Z3759,(R (R Z7288 u82 82) u118 118),Z3759,Z3759⟩⟩,⟨⟨Z941,(R (R Z4910 u78 78) u96 96),Z941,Z941⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨Z3093,(R Z6789 u85 85),Z3093,Z3093⟩,⟨(R Z4007 u96 96),Z7646,(R Z4007 u96 96),(R Z4007 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4074 u93 93),(R Z7685 u118 118),(R u65 Z28 65)⟩,⟨(R Z993 u24 24),(R Z4979 u93 93),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u100 Z2276 100),(R (R Z6034 u70 70) u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3122,(R Z6861 u118 118),Z3122,Z3122⟩⟩,⟨⟨(R Z270 u22 22),Z4318,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,(R Z5161 u78 78),Z1394,Z1394⟩,⟨(R Z2478 u40 40),(R Z6219 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3326,(R Z7026 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z545 79),Z4606,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5462 u96 96),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2665,(R Z6551 u44 44),Z2665,Z2665⟩,⟨Z3591,(R Z7179 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z746 79),(R Z4782 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5790,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u49 Z2932 49),(R Z6710 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3823,(R Z7357 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4122 u78 78) u84 84),(R Z7754 u44 44),(R u65 Z63 65)⟩,⟨Z1174,(R Z5009 u96 96),Z1174,Z1174⟩,⟨Z2329,(R (R Z6083 u44 44) u70 70),Z2329,Z2329⟩,⟨Z3198,(R Z6891 u70 70),Z3198,Z3198⟩⟩,⟨⟨Z364,Z4436,Z364,Z364⟩,⟨(R u90 Z1436 90),(R (R Z5192 u78 78) u126 126),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2525 113),Z6270,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3399,(R (R Z7048 u44 44) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z593,Z4680,Z593,Z593⟩,⟨Z1894,Z5617,Z1894,Z1894⟩,⟨(R u49 Z2717 49),(R Z6582 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3642,(R Z7224 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z764 15),(R Z4851 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5833,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u42 Z2979 42),Z6742,(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3864,(R Z7431 u85 85),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4158 u78 78),(R Z7787 u44 44),(R u65 Z129 65)⟩,⟨(R u90 Z1265 90),(R Z5055 u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u42 Z2354 42),Z6132,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3250 127),(R Z6919 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4512 u93 93) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1629 u30 30),(R (R Z5253 u84 84) u93 93),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2542 49),(R Z6336 u85 85),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,Z7114,Z3463,Z3463⟩⟩,⟨⟨Z616,(R Z4728 u126 126),Z616,Z616⟩,⟨Z1924,(R Z5672 u93 93),Z1924,Z1924⟩,⟨(R u63 Z2814 63),(R Z6622 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3708,(R Z7262 u82 82),Z3708,Z3708⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4882 u126 126),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2135,Z5959,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z6763 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3942,(R Z7600 u44 44),Z3942,Z3942⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4208 u84 84) u93 93),Z7839,(R Z188 u84 84)⟩,⟨Z1355,(R (R Z5116 u78 78) u96 96),Z1355,Z1355⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6174 u82 82) u85 85),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3271 63),(R Z6992 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4541 u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1763 u106 106),(R Z5289 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2597 49),Z6456,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,Z7159,Z3521,Z3521⟩⟩,⟨⟨Z693,(R (R Z4756 u78 78) u93 93),Z693,Z693⟩,⟨(R u104 Z1952 104),(R Z5729 u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6680 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3763,(R (R Z7292 u82 82) u118 118),Z3763,Z3763⟩⟩,⟨⟨(R Z965 u84 84),(R Z4918 u78 78),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2212 u44 44),Z6006,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6813 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z4018,(R Z7650 u118 118),Z4018,Z4018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4038,(R Z7665 u118 118),(R u1 Z16 1)⟩,⟨Z973,(R (R Z4925 u84 84) u93 93),Z973,Z973⟩,⟨Z2219,Z6014,Z2219,Z2219⟩,⟨Z3109,(R Z6827 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z211 1),(R Z4218 u84 84),(R (R Z7846 u44 44) u118 118),(R u1 Z211 1)⟩,⟨Z1366,(R (R Z5139 u78 78) u96 96),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4546 u96 96),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R Z1789 u36 36),(R Z5307 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),Z6480,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3539,(R (R Z7165 u44 44) u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z726 15),(R Z4764 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1989,(R Z5741 u96 96),Z1989,Z1989⟩,⟨(R u88 Z2903 88),Z6691,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3771,(R Z7306 u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z35,Z4088,(R Z7736 u44 44),Z35⟩,⟨(R Z1045 u22 22),Z4989,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2287,(R Z6054 u70 70),Z2287,Z2287⟩,⟨(R u63 Z3127 63),(R Z6875 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4340,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1403,(R Z5168 u78 78),Z1403,Z1403⟩,⟨(R u104 Z2495 104),(R Z6231 u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3357,(R Z7031 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z557 79),Z4616,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5503,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R Z2672 u36 36),Z6559,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3615,(R (R Z7186 u82 82) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z751 79),Z4807,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5806 u126 126),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2952 113),(R Z6715 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3830,(R Z7389 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4131 u78 78),(R Z7760 u44 44),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5026,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2340,(R Z6090 u70 70),Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R Z6900 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4458,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),(R Z5218 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2530 113),Z6280,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3434,Z7055,Z3434,Z3434⟩⟩,⟨⟨Z604,Z4704,Z604,Z604⟩,⟨Z1905,Z5630,Z1905,Z1905⟩,⟨Z2755,Z6591,Z2755,Z2755⟩,⟨Z3661,(R Z7234 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z789 79),(R Z4857 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u42 Z2087 42),(R Z5870 u126 126),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6748 u82 82),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,⟨Z3875,(R (R Z7480 u44 44) u85 85),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z149,(R Z4178 u78 78),(R (R Z7810 u44 44) u118 118),Z149⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z5062 u78 78) u84 84) u96 96),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u42 Z2359 42),(R Z6152 u44 44),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3257 127),(R Z6931 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4521 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5264 u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6411,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,Z7131,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z621 15),Z4736,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1933,(R (R Z5704 u93 93) u126 126),Z1933,Z1933⟩,⟨(R u127 Z2834 127),Z6660,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3722,(R Z7279 u82 82),Z3722,Z3722⟩⟩,⟨⟨Z922,Z4899,Z922,Z922⟩,⟨(R u42 Z2145 42),(R Z5970 u85 85),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3063 127),Z6775,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z3984 u84 84),(R Z7623 u44 44),(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4050 u78 78),(R Z7678 u44 44),(R u65 Z21 65)⟩,⟨Z980,(R Z4933 u84 84),Z980,Z980⟩,⟨Z2237,Z6019,Z2237,Z2237⟩,⟨Z3115,(R Z6843 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4238 u84 84),Z7850,(R (R Z244 u70 70) u85 85)⟩,⟨Z1382,(R (R Z5144 u78 78) u96 96),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z7005 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4550 u96 96) u126 126),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1817,(R (R Z5311 u84 84) u126 126),Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6534,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3557,(R Z7170 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z732 15),(R Z4769 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2002 u40 40),(R (R Z5746 u96 96) u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2914 49),(R Z6696 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3794,Z7333,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,Z7740,(R u1 Z39 1)⟩,⟨Z1141,(R Z4998 u93 93),Z1141,Z1141⟩,⟨Z2316,(R Z6066 u70 70),Z2316,Z2316⟩,⟨(R u63 Z3140 63),(R Z6879 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4362,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,(R Z5179 u78 78),Z1413,Z1413⟩,⟨(R u49 Z2509 49),Z6246,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z7035 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z579,Z4634,Z579,Z579⟩,⟨Z1871,(R Z5589 u93 93),Z1871,Z1871⟩,⟨(R u100 Z2690 100),(R Z6564 u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3619,(R (R (R Z7197 u44 44) u82 82) u85 85),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),Z4829,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5812,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u113 Z2958 113),(R (R Z6726 u44 44) u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3854,(R Z7395 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4146 u78 78) u96 96),(R Z7764 u118 118),(R u1 Z104 1)⟩,⟨Z1248,Z5034,Z1248,Z1248⟩,⟨Z2345,(R Z6098 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R (R Z6907 u70 70) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4470 u93 93) u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5239 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6291,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z7066 u118 118),Z3451,Z3451⟩⟩,⟨⟨Z608,Z4714,Z608,Z608⟩,⟨Z1913,(R (R Z5654 u93 93) u96 96),Z1913,Z1913⟩,⟨Z2767,Z6598,Z2767,Z2767⟩,⟨Z3672,(R Z7249 u82 82),Z3672,Z3672⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4872,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2099,Z5915,Z2099,Z2099⟩,⟨(R u63 Z3025 63),(R Z6754 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3881,Z7588,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4186 u78 78) u126 126),(R Z7815 u118 118),(R Z165 u36 36)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5070 u78 78) u84 84),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2363,Z6159,Z2363,Z2363⟩,⟨Z3264,(R Z6972 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z452 65),(R Z4530 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5277 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6430 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R Z7135 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z634 15),Z4747,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1943,(R Z5721 u96 96),Z1943,Z1943⟩,⟨(R u127 Z2850 127),(R Z6667 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3739,(R (R (R Z7285 u44 44) u82 82) u118 118),Z3739,Z3739⟩⟩,⟨⟨Z936,(R (R Z4904 u78 78) u84 84),Z936,Z936⟩,⟨(R u42 Z2155 42),Z5990,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3086,(R Z6783 u85 85),Z3086,Z3086⟩,⟨Z3998,Z7627,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,Z7682,(R u65 Z25 65)⟩,⟨Z990,(R Z4955 u96 96),Z990,Z990⟩,⟨(R u100 Z2273 100),Z6027,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3119,Z6847,Z3119,Z3119⟩⟩,⟨⟨Z260,(R (R Z4250 u84 84) u126 126),Z260,Z260⟩,⟨Z1390,(R Z5157 u78 78),Z1390,Z1390⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6215 u44 44) u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3323,(R Z7013 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z539 79),Z4592,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5456 u96 96),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2654,Z6546,Z2654,Z2654⟩,⟨Z3579,(R Z7175 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z743 79),(R Z4776 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2007 104),(R Z5750 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2927 49),Z6706,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3810,Z7340,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,Z7745,(R u1 Z43 1)⟩,⟨(R u88 Z1161 88),(R Z5006 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2326,(R Z6078 u70 70),Z2326,Z2326⟩,⟨Z3182,(R (R Z6884 u70 70) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z349,(R Z4426 u96 96),Z349,Z349⟩,⟨(R u90 Z1423 90),(R Z5188 u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2521 49),Z6258,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3394,(R Z7041 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z589 u44 44),Z4644,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1887,(R Z5605 u96 96),Z1887,Z1887⟩,⟨(R u49 Z2705 49),Z6571,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3635,(R Z7219 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4838 u93 93) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2071 104),Z5824,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u42 Z2968 42),(R Z6731 u82 82),(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3861,(R (R Z7418 u44 44) u85 85),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4154 u78 78),(R Z7768 u118 118),(R u65 Z126 65)⟩,⟨(R Z1259 u26 26),Z5052,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2350,Z6106,Z2350,Z2350⟩,⟨(R u63 Z3247 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4502 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5246 u84 84) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6314 u85 85),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,Z7108,Z3456,Z3456⟩⟩,⟨⟨Z613,Z4722,Z613,Z613⟩,⟨Z1920,(R (R Z5660 u93 93) u96 96),Z1920,Z1920⟩,⟨Z2806,(R Z6612 u44 44),Z2806,Z2806⟩,⟨Z3684,(R Z7254 u82 82),Z3684,Z3684⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4877,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2131 u106 106),(R Z5954 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6760 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3886,Z7593,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4202 u84 84),(R Z7836 u44 44),(R u100 Z176 100)⟩,⟨Z1341,(R Z5096 u78 78),Z1341,Z1341⟩,⟨(R u42 Z2367 42),Z6168,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3268 63),(R Z6979 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4538 u96 96),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u100 Z1750 100),(R (R Z5284 u84 84) u126 126),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6448,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3506,(R Z7147 u44 44),Z3506,Z3506⟩⟩,⟨⟨Z676,(R (R Z4751 u78 78) u84 84),Z676,Z676⟩,⟨(R Z1948 u40 40),(R Z5726 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2860,(R Z6676 u44 44),Z2860,Z2860⟩,⟨Z3760,(R Z7289 u82 82),Z3760,Z3760⟩⟩,⟨⟨Z960,(R Z4912 u78 78),Z960,Z960⟩,⟨Z2203,Z5995,Z2203,Z2203⟩,⟨(R Z3094 u44 44),(R Z6790 u85 85),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z4008 u96 96),(R Z7647 u44 44),(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4077 u96 96),Z7686,(R u65 Z29 65)⟩,⟨(R Z995 u24 24),(R Z4980 u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u100 Z2277 100),(R (R Z6035 u70 70) u82 82),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3123,(R Z6869 u44 44),Z3123,Z3123⟩⟩,⟨⟨(R Z272 u22 22),(R Z4322 u93 93),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1399,(R Z5162 u78 78),Z1399,Z1399⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6220 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3327,(R (R Z7027 u44 44) u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z550 79),Z4608,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5463 u96 96) u126 126),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2668 u36 36),(R Z6552 u44 44),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3595,(R Z7180 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4783 u84 84) u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2058 104),Z5791,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u113 Z2940 113),(R Z6711 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3826,Z7358,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4123 u78 78) u84 84),Z7755,(R u65 Z70 65)⟩,⟨(R Z1181 u85 85),(R Z5010 u96 96),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2330,(R (R Z6084 u44 44) u70 70),Z2330,Z2330⟩,⟨(R Z3200 u30 30),(R Z6893 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z374 u24 24),Z4440,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5209 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2526 113),Z6272,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3417,(R Z7049 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z595,Z4684,Z595,Z595⟩,⟨Z1896,Z5619,Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R Z6583 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R Z7228 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z765 15),(R Z4853 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2080 104),(R Z5834 u126 126),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u42 Z2982 42),(R Z6743 u44 44),(R u42 Z2982 42),(R u42 Z2982 42)⟩,⟨Z3866,(R (R Z7448 u44 44) u85 85),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4160 u78 78),(R (R Z7789 u44 44) u118 118),(R u65 Z130 65)⟩,⟨(R Z1287 u93 93),(R Z5056 u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u42 Z2355 42),Z6135,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3251 127),(R Z6920 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4517 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5254 u84 84) u93 93),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),(R Z6338 u85 85),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,(R Z7116 u118 118),Z3464,Z3464⟩⟩,⟨⟨Z617,(R Z4730 u126 126),Z617,Z617⟩,⟨Z1929,(R Z5677 u93 93),Z1929,Z1929⟩,⟨(R u63 Z2815 63),Z6628,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3715,(R (R Z7267 u44 44) u82 82),Z3715,Z3715⟩⟩,⟨⟨(R Z887 u22 22),Z4890,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u42 Z2141 42),(R Z5962 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3051 127),(R Z6764 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3966,Z7601,Z3966,Z3966⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4209 u84 84) u96 96),Z7841,Z194⟩,⟨Z1356,(R Z5118 u78 78),Z1356,Z1356⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z6182 u82 82),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3272 63),(R Z6993 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4542 u96 96),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1765,(R Z5290 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6472,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3522,Z7160,Z3522,Z3522⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4757 u78 78) u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1955,(R Z5730 u96 96),Z1955,Z1955⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6682 u44 44) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3764,(R Z7295 u85 85),Z3764,Z3764⟩⟩,⟨⟨(R Z966 u84 84),(R Z4919 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2214 u44 44),Z6007,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,Z6819,Z3099,Z3099⟩,⟨Z4020,Z7651,Z4020,Z4020⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25949 ok25949)
