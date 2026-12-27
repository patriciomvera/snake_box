import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s36970 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224653501) (lf 990899682979577924) (lf 155653)) (node (lf 6509830173) (lf 783715955829489692) (lf 6567788577942053109796) (lf 6509830173)) (node (lf 35738222026805) (lf 1008898681950502936) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825607806998102042) (lf 1116998268757835840) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1138699) (lf 3277077) (lf 6272640657369000624136) (lf 1138699)) (node (lf 92919941079177) (lf 10939367476) (lf 765703199339659302) (lf 92919941079177)) (node (lf 116561454579844) (lf 1008923970718318616) (lf 116561454579844) (lf 116561454579844)) (node (lf 843877) (lf 860288693024784392) (lf 843877) (lf 843877))) (node (node (lf 936836693155233932) (lf 3162443) (lf 6789140486433576091660) (lf 936836693155233932)) (node (lf 1071961176664227982) (lf 123158389325900) (lf 990900775847247920) (lf 1071961176664227982)) (node (lf 100344827939109294114947084) (lf 7600878305864728363048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 936853735786283028) (lf 15906726059) (lf 15906726059))) (node (node (lf 12550627475) (lf 3473791) (lf 9002920912068589207564) (lf 12550627475)) (node (lf 135802102669479) (lf 7084333429808762830864) (lf 9003002007648207601732) (lf 135802102669479)) (node (lf 7852433477) (lf 9150593962542034059310) (lf 7852433477) (lf 7852433477)) (node (lf 139104664461525) (lf 105015708942384) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597587) (lf 974959) (lf 1062960575552520266) (lf 1597587)) (node (lf 352291) (lf 1008913529384468508) (lf 8707628904894762926116) (lf 352291)) (node (lf 4094074909) (lf 102258474123288) (lf 4094074909) (lf 4094074909)) (node (lf 51133398294605) (lf 1135020364117164108) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 5167620109) (lf 3195173) (lf 882780298319101960) (lf 5167620109)) (node (lf 90068884532267569981440010) (lf 864791194952532022) (lf 891806189405732906) (lf 90068884532267569981440010)) (node (lf 5436399685) (lf 7822203199355556839452) (lf 5436399685) (lf 5436399685)) (node (lf 1925283) (lf 860268902083624972) (lf 1925283) (lf 1925283))) (node (node (lf 7748434236364146507923) (lf 3277139) (lf 7305676342096147333132) (lf 7748434236364146507923)) (node (lf 63225878470707) (lf 1117009268907638868) (lf 7674674294856513683506) (lf 63225878470707)) (node (lf 8781650092566125297862) (lf 1116985074618302504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958123) (lf 122606552743972) (lf 1958123) (lf 1958123))) (node (node (lf 85837127663780156267462668) (lf 864780748316999696) (lf 8707601874500905631764) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 864770298393133072) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653364932) (lf 1135009369000722484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880247) (lf 1004403883919212594) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000375941) (lf 1958079) (lf 6272523563778688778248) (lf 10000375941)) (node (lf 30239724216359) (lf 963877533915988008) (lf 7305712384087305895972) (lf 30239724216359)) (node (lf 516155) (lf 1135007169977434136) (lf 516155) (lf 516155)) (node (lf 139103322218715) (lf 8265105228598277226574) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 5301985295) (lf 3162419) (lf 8117396129536604045320) (lf 5301985295)) (node (lf 4093992973) (lf 963872585778118714) (lf 8707773023381373927466) (lf 4093992973)) (node (lf 99740291233316286277107722) (lf 927827290380402716) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443613413) (lf 882810539720867852) (lf 16443613413) (lf 16443613413))) (node (node (lf 85771907383428) (lf 3490145) (lf 6936777489418304241676) (lf 85771907383428)) (node (lf 64325524299827) (lf 1135043456478969976) (lf 8117504239017405317170) (lf 64325524299827)) (node (lf 15101206735) (lf 95662612316206) (lf 15101206735) (lf 15101206735)) (node (lf 140753462198480) (lf 1004418176631062564) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 8117288054694580748428) (lf 1134996725959720976) (lf 891794094777827348) (lf 8117288054694580748428)) (node (lf 106115288719529) (lf 9298086833846011674640) (lf 106115288719529) (lf 106115288719529)) (node (lf 999917328870719638) (lf 1008922871206674484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615731) (lf 1004406083345154104) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11208417415) (lf 2105569) (lf 7674512142180183867400) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 954858789453594670) (lf 7305793448880598712356) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 116553870311448) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 794719) (lf 9298167939321234718810) (lf 794719) (lf 794719))) (node (node (lf 44533509398537) (lf 3440955) (lf 9003001974662858768392) (lf 44533509398537)) (node (lf 11068532865974057336844) (lf 981890282822516800) (lf 936849882931986480) (lf 11068532865974057336844)) (node (lf 42336231399437) (lf 7600842277067709333544) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 1004393986301149204) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759301653) (lf 3424633) (lf 8707709956493916209164) (lf 31337759301653)) (node (lf 93091568025198314593337364) (lf 1134986279256260624) (lf 7748542341442337062972) (lf 93091568025198314593337364)) (node (lf 8043744303020015894674) (lf 8265006131814288850990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329415221) (lf 990896932522786854) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1564833) (lf 13086851096) (lf 7453331363877431509012) (lf 1564833)) (node (lf 94905178124558541550600218) (lf 954848888546885656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510256153) (lf 9298023804341949300790) (lf 6510256153) (lf 6510256153)) (node (lf 68727329366109) (lf 945860937725395004) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1138821) (lf 139104664395965) (lf 1062957271447494724) (lf 1138821)) (node (lf 4362346513) (lf 837759151358033948) (lf 7674593222366639472676) (lf 4362346513)) (node (lf 4094124085) (lf 819750793317302296) (lf 4094124085) (lf 4094124085)) (node (lf 121510733373595) (lf 9150539929242110165056) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 9597722763) (lf 3424537) (lf 7674593206973476683784) (lf 9597722763)) (node (lf 11342766217) (lf 116561319460916) (lf 846767993437683750) (lf 11342766217)) (node (lf 1630279) (lf 1135026961187029016) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 882810539452432392) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3422724115) (lf 3375437) (lf 7453223273088327909388) (lf 3422724115)) (node (lf 3288719377) (lf 954876381639639118) (lf 990902974870536240) (lf 3288719377)) (node (lf 61028197556295) (lf 9150404808059149271080) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 1004418175557320724) (lf 16846250155) (lf 16846250155))) (node (node (lf 14698373275) (lf 89619861536784) (lf 8707854071681992327180) (lf 14698373275)) (node (lf 135801968320663) (lf 8264925050528321617936) (lf 8117504252211544850506) (lf 135801968320663)) (node (lf 51132995510293) (lf 864791188308672564) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498644) (lf 107764957872176) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 1409359877) (lf 2105591) (lf 990907373118521426) (lf 1409359877)) (node (lf 1400995) (lf 783718705078321192) (lf 846766893926055972) (lf 1400995)) (node (lf 106115557187741) (lf 116553870114840) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725718605853) (lf 1117009263874179148) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 702640716170477700) (lf 3162407) (lf 990866690986606600) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 963877534855512118) (lf 6936777505910978658346) (lf 837765199679471754)) (node (lf 5436399625) (lf 9297942725255005323292) (lf 5436399625) (lf 5436399625)) (node (lf 8929278100447367282850) (lf 1004392886252634124) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004497941) (lf 3293529) (lf 9002776796880513089548) (lf 29139004497941)) (node (lf 133603213631667) (lf 1008923977362178134) (lf 9002857882564526833714) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 8265096200508301541416) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1004403882979688484) (lf 16040943823) (lf 16040943823))) (node (node (lf 121506572230797) (lf 927831143100301328) (lf 9002758786880050085908) (lf 121506572230797)) (node (lf 66524279136281) (lf 8265006115321614434320) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002017000365523092) (lf 1008911876090232884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 1004410480989077554) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 13221666949) (lf 8658067553) (lf 6936606350433440595976) (lf 13221666949)) (node (lf 30239724199943) (lf 1116999921246863400) (lf 9002812838871671652388) (lf 30239724199943)) (node (lf 1564859) (lf 1008908577555300376) (lf 1564859) (lf 1564859)) (node (lf 139103053766813) (lf 9150593980134220103758) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 13892722831) (lf 3326259) (lf 9002857859474782650376) (lf 13892722831)) (node (lf 3288637453) (lf 1008913531397734458) (lf 9003074050948594499626) (lf 3288637453)) (node (lf 129206509461643) (lf 1008892084881031196) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443547813) (lf 909804096918732812) (lf 16443547813) (lf 16443547813))) (node (node (lf 954848892909928580) (lf 3260771) (lf 8117369110137863028748) (lf 954848892909928580)) (node (lf 33538930286629) (lf 783705503086870544) (lf 8707709980683172020280) (lf 33538930286629)) (node (lf 1728595) (lf 1116988373152989230) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1062972118612672548) (lf 7718199347) (lf 7718199347))) (node (node (lf 8117414157133615890572) (lf 107213658325016) (lf 1098959680723877908) (lf 8117414157133615890572)) (node (lf 105565532897448) (lf 8043744265628499492880) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510272597) (lf 1117010363385823284) (lf 6510272597) (lf 6510272597)) (node (lf 8255135803) (lf 1004411580903374904) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 22541666230281) (lf 3260675) (lf 6272631650169745866760) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 981891932828155950) (lf 9002893903664964468772) (lf 8486322024707295297670)) (node (lf 1597507) (lf 136347495530520) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 107764958093380) (lf 1843423) (lf 1843423))) (node (node (lf 82209907429036952849072136) (lf 3350935) (lf 666609713886167052) (lf 82209907429036952849072136)) (node (lf 91276186993368266130636814) (lf 1116998271643877440) (lf 891816085010481200) (lf 91276186993368266130636814)) (node (lf 51132727140421) (lf 9150368779262130241576) (lf 51132727140421) (lf 51132727140421)) (node (lf 16711999657) (lf 860285395295158292) (lf 16711999657) (lf 16711999657))) (node (node (lf 3825410057) (lf 3219847) (lf 7674728317161321299980) (lf 3825410057)) (node (lf 30239992635415) (lf 9150287701274697891856) (lf 7453376426261984362564) (lf 30239992635415)) (node (lf 1744981) (lf 1116988373153185838) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 105014769352746) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1564827) (lf 116561319460888) (lf 7748515297854340235284) (lf 1564827)) (node (lf 103916399583387) (lf 1116978477548142616) (lf 103916399583387) (lf 103916399583387)) (node (lf 991329) (lf 8265123229802647207990) (lf 991329) (lf 991329)) (node (lf 114852675792889672658288700) (lf 1004423675799896124) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138823) (lf 9445872513900345000124) (lf 1099000917779185732) (lf 1138823)) (node (lf 12953329821) (lf 107212853313564) (lf 6567806592340562624548) (lf 12953329821)) (node (lf 8389107771) (lf 927837185984806936) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 9150593972437638709312) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11476787339) (lf 3473693) (lf 6789167505832317108232) (lf 11476787339)) (node (lf 12416524425) (lf 123158389325876) (lf 7231925408891845099558) (lf 12416524425)) (node (lf 56630151012359) (lf 6420223628153316507676) (lf 56630151012359) (lf 56630151012359)) (node (lf 1876163) (lf 891787499385962504) (lf 1876163) (lf 1876163))) (node (node (lf 10403094675) (lf 3359055) (lf 8707601870102859120652) (lf 10403094675)) (node (lf 4362477609) (lf 1008919579315667022) (lf 1062963868517138480) (lf 4362477609)) (node (lf 100949364644900102929432590) (lf 7822284270745919422504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501035) (lf 1062954525352886292) (lf 8389501035) (lf 8389501035))) (node (node (lf 33537319477269) (lf 756694357259911184) (lf 6272631656766815633428) (lf 33537319477269)) (node (lf 9076653869361651826838) (lf 864770297587728400) (lf 9003002015344788996178) (lf 9076653869361651826838)) (node (lf 134705007206611) (lf 1116992771199516724) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147479) (lf 114362027737136) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4630618117) (lf 2056439) (lf 1062970465587028060) (lf 4630618117)) (node (lf 2751766533) (lf 837761900606865448) (lf 936838887815643172) (lf 2751766533)) (node (lf 105565801365660) (lf 136347495333912) (lf 105565801365660) (lf 105565801365660)) (node (lf 68725987057741) (lf 1117010363385823308) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 85771370446980) (lf 3375405) (lf 7231925392399170682888) (lf 85771370446980)) (node (lf 8633913991695749628042) (lf 1116999922186387510) (lf 8707691958588081111082) (lf 8633913991695749628042)) (node (lf 565257) (lf 954848888547082268) (lf 565257) (lf 565257)) (node (lf 7315693605) (lf 105012756086796) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801187861) (lf 3473755) (lf 882782497342357516) (lf 46732801187861)) (node (lf 1089973376418857106) (lf 1008926176385433690) (lf 7748524321546269409330) (lf 1089973376418857106)) (node (lf 44535523155985) (lf 9150548923247225389096) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040714415) (lf 882795693293994020) (lf 16040714415) (lf 16040714415))) (node (node (lf 103914654638221) (lf 963859940119330832) (lf 7453250299084138692628) (lf 103914654638221)) (node (lf 31339638497305) (lf 963849490866470928) (lf 31339638497305) (lf 31339638497305)) (node (lf 5839151127) (lf 116553870311476) (lf 5839151127) (lf 5839151127)) (node (lf 13872528070710259515448) (lf 1004418177570586674) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4764803079) (lf 8657838145) (lf 8707493781512778776584) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 819750800632234030) (lf 8707691955289546227748) (lf 88859811120685952419553314)) (node (lf 35738222010417) (lf 927847081589604376) (lf 35738222010417) (lf 35738222010417)) (node (lf 139103053717661) (lf 8265123246295321624660) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 13892706439) (lf 3359031) (lf 9002893888271801679880) (lf 13892706439)) (node (lf 7315267597) (lf 105564055633984) (lf 891810587452260400) (lf 7315267597)) (node (lf 1053962173196812426) (lf 9150512887853136592924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 6912794663) (lf 1004423672578670604) (lf 6912794663) (lf 6912794663))) (node (node (lf 5838675991) (lf 3482023) (lf 7305739392490930634764) (lf 5838675991)) (node (lf 64325255864357) (lf 864770297587499024) (lf 8707755016679445807160) (lf 64325255864357)) (node (lf 133605092925651) (lf 9150404811357684154414) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 105014500917286) (lf 16443662515) (lf 16443662515))) (node (node (lf 221207) (lf 13086654488) (lf 7453286327881157722132) (lf 221207)) (node (lf 1116998273120780456) (lf 9150566924451595370512) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 794711) (lf 1135030259721961524) (lf 794711) (lf 794711)) (node (lf 16980598971) (lf 1062972119954849848) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 92918464454791) (lf 3326211) (lf 6936714436824497684488) (lf 92918464454791)) (node (lf 22542605918217) (lf 1116999921649516590) (lf 8707773020082839044132) (lf 22542605918217)) (node (lf 1614019) (lf 1008919572671741976) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 666607518017028104) (lf 1843297) (lf 1843297))) (node (node (lf 114908697059465) (lf 3473729) (lf 7305577262904345001996) (lf 114908697059465)) (node (lf 91277957943849737030778894) (lf 113260637044812) (lf 1098981670956531760) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 92364077432872) (lf 51132727140365) (lf 51132727140365)) (node (lf 2039977) (lf 860290892853379092) (lf 2039977) (lf 2039977))) (node (node (lf 1946378251) (lf 3441021) (lf 7453376395475658784780) (lf 1946378251)) (node (lf 93696104730989123407855654) (lf 7084306408210998558736) (lf 7674755369545411149892) (lf 93696104730989123407855654)) (node (lf 5704933397) (lf 9298086850338686091310) (lf 5704933397) (lf 5704933397)) (node (lf 112434676543674628493180980) (lf 860290894329774122) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1826967) (lf 123156241842200) (lf 8117477200926966628372) (lf 1826967)) (node (lf 138001260109995) (lf 819747494782369816) (lf 138001260109995) (lf 138001260109995)) (node (lf 12691900407449786155032) (lf 927843783054819386) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 139105067245789) (lf 891820491177246788) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1204363) (lf 1056863) (lf 1099000917913403462) (lf 1204363)) (node (lf 15101075617) (lf 963877533110681628) (lf 7305676355290286866468) (lf 15101075617)) (node (lf 68723839311925) (lf 1008901980485435416) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555817045) (lf 963883575726948428) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1946263563) (lf 3440927) (lf 9002776794681489833992) (lf 1946263563)) (node (lf 3959775243) (lf 136352529055796) (lf 801734195516145706) (lf 3959775243)) (node (lf 963883583311200390) (lf 783712100559470620) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892547) (lf 1004423672310235144) (lf 1892547) (lf 1892547))) (node (node (lf 14161207443) (lf 3539279) (lf 765688905688498188) (lf 14161207443)) (node (lf 1466419) (lf 963886881576763476) (lf 1099008059235991600) (lf 1466419)) (node (lf 131405532717255) (lf 9298023796645367906344) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 860278799299035172) (lf 16980484325) (lf 16980484325))) (node (node (lf 85835946946058649289785356) (lf 107212047810576) (lf 6936714443421567451156) (lf 85835946946058649289785356)) (node (lf 31339772813353) (lf 1116971880478572560) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206597) (lf 954865381221548084) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130791) (lf 122610311200816) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9463472261) (lf 2023663) (lf 1099008064269221996) (lf 9463472261)) (node (lf 125355601207458) (lf 92369916100648) (lf 1098968476816900132) (lf 125355601207458)) (node (lf 138551150198940) (lf 954863182198259736) (lf 138551150198940) (lf 138551150198940)) (node (lf 51132995575837) (lf 1135026961187029068) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 5301739535) (lf 3408175) (lf 8707664918298619166728) (lf 5301739535)) (node (lf 7315267627) (lf 878307492936286266) (lf 8707709972986590625834) (lf 7315267627)) (node (lf 58829979623499) (lf 9150422815860589019164) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941733) (lf 860288693293219852) (lf 1941733) (lf 1941733))) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 990868890009862156) (lf 83418980840616371454885892)) (node (lf 31339638579221) (lf 1117015863829921888) (lf 7748542335944778924082) (lf 31339638579221)) (node (lf 6510223437) (lf 9298275998224501112872) (lf 6510223437) (lf 6510223437)) (node (lf 2105581) (lf 1004413778584485924) (lf 2105581) (lf 2105581))) (node (node (lf 121506572181645) (lf 1008895936393117712) (lf 801722100888240148) (lf 121506572181645)) (node (lf 66524816023593) (lf 7896134284241535614992) (lf 66524816023593) (lf 66524816023593)) (node (lf 118211661586583) (lf 136347495530548) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 1062954527366152242) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 11208302727) (lf 17249050817) (lf 666607514862911496) (lf 11208302727)) (node (lf 127005338443943) (lf 95668450983982) (lf 7453331372673524531236) (lf 127005338443943)) (node (lf 96718788228421268019740704) (lf 1008911876090232856) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135030266232520860) (lf 8265123247394833252438) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 26939175854093) (lf 3522871) (lf 8707773004689676255240) (lf 26939175854093)) (node (lf 7315365901) (lf 954868685058244672) (lf 1098976173398310960) (lf 7315365901)) (node (lf 59928820162635) (lf 9150593952646429409308) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892519) (lf 1099000914021089292) (lf 1892519) (lf 1892519))) (node (node (lf 12282159239) (lf 3342709) (lf 7305757406889440149516) (lf 12282159239)) (node (lf 64325524299797) (lf 963849490866044944) (lf 8707746011679214305340) (lf 64325524299797)) (node (lf 133605361377491) (lf 864786791067549742) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 882810541465698342) (lf 16846315699) (lf 16846315699))) (node (node (lf 86441664369572614215221262) (lf 107214866432024) (lf 7674674278363839266836) (lf 86441664369572614215221262)) (node (lf 32439015923739) (lf 783712100156669976) (lf 32439015923739) (lf 32439015923739)) (node (lf 712729) (lf 7600923349557583544374) (lf 712729) (lf 712729)) (node (lf 16846250171) (lf 1004410481660166204) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 756683911430455428) (lf 3408145) (lf 7674584199774221926408) (lf 756683911430455428)) (node (lf 31339370061861) (lf 107214597963828) (lf 9002956954059747770404) (lf 31339370061861)) (node (lf 1613893) (lf 981901273039798296) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 860278797419986952) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 114909770817673) (lf 3178821) (lf 9002677717688710758412) (lf 114909770817673)) (node (lf 131403384938639) (lf 117660831105100) (lf 990899676335603760) (lf 131403384938639)) (node (lf 59928551661581) (lf 1008898681950601256) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 1004410478975811604) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537361555) (lf 3359103) (lf 7674755338759085572108) (lf 10537361555)) (node (lf 101717107957927) (lf 8264898028930557345808) (lf 8707800059272789360708) (lf 101717107957927)) (node (lf 64327135158293) (lf 8265105211006091182126) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 1062954526829281322) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1318945) (lf 138549404860440) (lf 9003001981259928535060) (lf 1318945)) (node (lf 9224227824150620029082) (lf 927833887449874456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961290) (lf 9150593969139103825978) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067049149) (lf 1004413780731969604) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 155659) (lf 141304224522429) (lf 990899676537126980) (lf 155659)) (node (lf 2214797329) (lf 89620667072540) (lf 6789149506826970382372) (lf 2214797329)) (node (lf 4362575931) (lf 1116985074618007576) (lf 4362575931) (lf 4362575931)) (node (lf 121510733439179) (lf 8043708263219759530048) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 2885787659) (lf 3293461) (lf 747672308155727880) (lf 2885787659)) (node (lf 11342766245) (lf 13086851124) (lf 6936741474914936373286) (lf 11342766245)) (node (lf 125357547602052) (lf 1117010363385823256) (lf 125357547602052) (lf 125357547602052)) (node (lf 942181) (lf 1004403881100640264) (lf 942181) (lf 942181))) (node (node (lf 936836693155233928) (lf 3244363) (lf 6936714439023520940044) (lf 936836693155233928)) (node (lf 8781505959233624260750) (lf 136352529055820) (lf 1062958370958917680) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 7822239234749645635624) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 1004417076045676564) (lf 16040943819) (lf 16040943819))) (node (node (lf 14698111123) (lf 3506559) (lf 8117504218126684389388) (lf 14698111123)) (node (lf 135802102669463) (lf 783705505100316688) (lf 9003074065242245660740) (lf 135802102669463)) (node (lf 5704818709) (lf 9298167915131978907694) (lf 5704818709) (lf 5704818709)) (node (lf 9298276040563618513108) (lf 122607894986800) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 7158066364012550996100) (lf 974943) (lf 1062960569982378058) (lf 7158066364012550996100)) (node (lf 417827) (lf 1116999920441557020) (lf 9002776810074652622884) (lf 417827)) (node (lf 8389107765) (lf 105557411659800) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605909) (lf 963886874261880908) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 81000833945388945089052676) (lf 3260709) (lf 891787497708060680) (lf 81000833945388945089052676)) (node (lf 102816082649227) (lf 878307492667850806) (lf 936842186350526506) (lf 102816082649227)) (node (lf 581701) (lf 8043564128240474112028) (lf 581701) (lf 581701)) (node (lf 1990851) (lf 666609717040283660) (lf 1990851) (lf 1990851))) (node (node (lf 1220629) (lf 3293523) (lf 7674611223571009454092) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 1135023667417153620) (lf 7748461271151486107698) (lf 92487031301390908245950482)) (node (lf 8191291231262545068174) (lf 8265069178910537269288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958119) (lf 860285396368900132) (lf 1958119) (lf 1958119))) (node (node (lf 85837127663781805736230924) (lf 878307490117713936) (lf 9002749779680795328532) (lf 85837127663781805736230924)) (node (lf 66524816023607) (lf 7600923328666862616592) (lf 66524816023607) (lf 66524816023607)) (node (lf 990909030104334484) (lf 105558217064500) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 860290894866645042) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11074117765) (lf 1827007) (lf 630578717843881992) (lf 11074117765)) (node (lf 30239321546759) (lf 981891932425502760) (lf 7453286336677250744356) (lf 30239321546759)) (node (lf 516151) (lf 864793387331960856) (lf 516151) (lf 516151)) (node (lf 123709890977949) (lf 8265123242996786741326) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 9731956875) (lf 3195187) (lf 8707691939896383438856) (lf 9731956875)) (node (lf 7315365931) (lf 963877535123947578) (lf 8707800044979138199594) (lf 7315365931)) (node (lf 99740291233317385788735498) (lf 954848888547278876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676933) (lf 882782499154460684) (lf 15906676933) (lf 15906676933))) (node (node (lf 954848892909928580) (lf 3514795) (lf 7231925394598193938444) (lf 954848892909928580)) (node (lf 29140480991253) (lf 1135043458626453624) (lf 9002947954557074407474) (lf 29140480991253)) (node (lf 14027448465) (lf 927837185984856110) (lf 14027448465) (lf 14027448465)) (node (lf 1990771) (lf 990896932388569124) (lf 1990771) (lf 1990771))) (node (node (lf 8117414157133615939732) (lf 1135014318145765392) (lf 936830091722620948) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 7896161305839299887120) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553951382) (lf 1117009263874179124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615723) (lf 882810542673657912) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13355901063) (lf 2105537) (lf 8707529810309797806088) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 963865988708352046) (lf 7453367401470543560740) (lf 8486322024707362447522)) (node (lf 9445602264933595545760) (lf 117653516156952) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 778331) (lf 9298276025712291807322) (lf 778331) (lf 778331))) (node (node (lf 82209907356971112272592904) (lf 3473723) (lf 9003074032256896827400) (lf 82209907356971112272592904)) (node (lf 1433647) (lf 981891934036115520) (lf 1062950674377408560) (lf 1433647)) (node (lf 59929625469003) (lf 7822203205952626606120) (lf 59929625469003) (lf 59929625469003)) (node (lf 15503777959) (lf 860280997248581652) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759285257) (lf 3449251) (lf 9002857861673805905932) (lf 31337759285257)) (node (lf 93091568025198314593222676) (lf 6198808649475800924176) (lf 8707773033276978577468) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 9150449847353957941294) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 1062954526560845862) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1826977) (lf 113260637044760) (lf 7748479269057321205780) (lf 1826977)) (node (lf 103916399648939) (lf 963856087935844376) (lf 103916399648939) (lf 103916399648939)) (node (lf 991317) (lf 1116992771199696950) (lf 991317) (lf 991317)) (node (lf 68727329366077) (lf 1004418178241675324) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1204357) (lf 139104127525053) (lf 1062972120760156228) (lf 1204357)) (node (lf 6509830161) (lf 864780749122306076) (lf 8117315080136474017828) (lf 6509830161)) (node (lf 33539064504349) (lf 837765192095219736) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003407855819) (lf 8265105220901695832128) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 10403029131) (lf 3375389) (lf 8117315064743311228936) (lf 10403029131)) (node (lf 101716168319113) (lf 117660831105076) (lf 882796790993518630) (lf 101716168319113)) (node (lf 5839118407) (lf 1117015860944044056) (lf 5839118407) (lf 5839118407)) (node (lf 1892581) (lf 882780300131205128) (lf 1892581) (lf 1892581))) (node (node (lf 5570207763) (lf 3391821) (lf 7674584201973245181964) (lf 5570207763)) (node (lf 35737416622121) (lf 954876383787122766) (lf 1062960569982206000) (lf 35737416622121)) (node (lf 100949364644900102929465414) (lf 9297978760649094119464) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 990896931314827284) (lf 15772246187) (lf 15772246187))) (node (node (lf 8043618171440365453450) (lf 107212047581200) (lf 9003001976861882023948) (lf 8043618171440365453450)) (node (lf 7010591510958326464662) (lf 9150368766067990708240) (lf 8707800062571324244042) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 954863182198259764) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 107758515421232) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483101701) (lf 2105583) (lf 1004423677276291154) (lf 2483101701)) (node (lf 1466531) (lf 92369915904040) (lf 882795691481890852) (lf 1466531)) (node (lf 139101174472891) (lf 117653515960344) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555767885) (lf 1135023662652096588) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 702640716170477700) (lf 3211559) (lf 1062924286098276360) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 1008906383028650038) (lf 8707664936990316838954) (lf 1053944579064422562)) (node (lf 581641) (lf 819740897712701468) (lf 581641) (lf 581641)) (node (lf 1876069) (lf 860278797688422412) (lf 1876069) (lf 1876069))) (node (node (lf 46731190542357) (lf 3359067) (lf 801717702841729036) (lf 46731190542357)) (node (lf 837769598262853778) (lf 1117010368419266646) (lf 7305793456577180106802) (lf 837769598262853778)) (node (lf 1712209) (lf 9150539916047970631720) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 860290893927120932) (lf 16040943791) (lf 16040943791))) (node (node (lf 121508719730843) (lf 927848735286345744) (lf 6567806583544469602324) (lf 121508719730843)) (node (lf 35737953542185) (lf 9150449830861283524624) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269653250196) (lf 1116998268757737524) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 1004411580500721714) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221798021) (lf 8658067521) (lf 7231754255613330292744) (lf 13221798021)) (node (lf 56628540203047) (lf 1134999476013858856) (lf 6936804524210208047140) (lf 56628540203047)) (node (lf 1564855) (lf 1116994970222805016) (lf 1564855) (lf 1564855)) (node (lf 139103322218709) (lf 9298276019115222040654) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 11745222795) (lf 3375413) (lf 7305793433487435923464) (lf 11745222795)) (node (lf 7315267621) (lf 1116994973108994106) (lf 828760191729549360) (lf 7315267621)) (node (lf 1053962173398212802) (lf 1116978477548535836) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15369543845) (lf 1004413776973873164) (lf 15369543845) (lf 15369543845))) (node (node (lf 116558702747780) (lf 3309923) (lf 8707664920497642422284) (lf 116558702747780)) (node (lf 33538930286613) (lf 79168327057424) (lf 9002857885863061717048) (lf 33538930286613)) (node (lf 102158438002440724053245970) (lf 1135002771930906670) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1098983323445657636) (lf 16577896691) (lf 16577896691))) (node (node (lf 270363) (lf 95668450738200) (lf 6936777493816350752788) (lf 270363)) (node (lf 1116998273120780456) (lf 8265105194513416765456) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 712789) (lf 1008926169741606964) (lf 712789) (lf 712789)) (node (lf 16980599027) (lf 936853738202202168) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1677860873) (lf 3285391) (lf 738665108900970504) (lf 1677860873)) (node (lf 1384489) (lf 1008901984982138926) (lf 7674737337554715590692) (lf 1384489)) (node (lf 565315) (lf 138546787221528) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 129755190755423) (lf 1827035) (lf 1827035))) (node (node (lf 82209907429036952849055752) (lf 3375425) (lf 6567707499954620760076) (lf 82209907429036952849055752)) (node (lf 91277957943850287122169894) (lf 1116999922857476160) (lf 936852081955274800) (lf 91277957943850287122169894)) (node (lf 59928820162629) (lf 9297942731852075089960) (lf 59928820162629) (lf 59928820162629)) (node (lf 2040037) (lf 1004400583371014164) (lf 2040037) (lf 2040037))) (node (node (lf 84626873552489231146975240) (lf 3375485) (lf 8117450174931155845132) (lf 84626873552489231146975240)) (node (lf 65424633258007) (lf 6420223621556246741008) (lf 7674737355146901635140) (lf 65424633258007)) (node (lf 6241820755) (lf 1135002771931103278) (lf 6241820755) (lf 6241820755)) (node (lf 68727329169461) (lf 860285396771553322) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1826971) (lf 117658683621400) (lf 8117450179329202356244) (lf 1826971)) (node (lf 138001394393259) (lf 1134992876326060056) (lf 138001394393259) (lf 138001394393259)) (node (lf 794649) (lf 9150593966940080570422) (lf 794649) (lf 794649)) (node (lf 114852675792889672121417788) (lf 1062954528037240892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204359) (lf 9445872513899808129212) (lf 1004417079401119814) (lf 1204359)) (node (lf 15100813469) (lf 927831143905607708) (lf 6789167521225479897124) (lf 15100813469)) (node (lf 68723570860061) (lf 954858784151683096) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 9298167925027583557696) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 11476885643) (lf 3490077) (lf 6936741458422261956616) (lf 11476885643)) (node (lf 828755251310133384) (lf 136347495333923) (lf 7453286337776762372134) (lf 828755251310133384)) (node (lf 127008023109831) (lf 7084306414808068325404) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 1004411577682149384) (lf 1876131) (lf 1876131))) (node (node (lf 12013707411) (lf 3408207) (lf 9002749775282748817420) (lf 12013707411)) (node (lf 3288670225) (lf 1117005970372755534) (lf 1098992666072973360) (lf 3288670225)) (node (lf 114912858300615) (lf 7896071247040891846696) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501029) (lf 1062930883168428052) (lf 8389501029) (lf 8389501029))) (node (node (lf 33537050976269) (lf 783715955024183312) (lf 738671705970737172) (lf 33537050976269)) (node (lf 9076653868811560468630) (lf 954842291477315600) (lf 9003074078436385194076) (lf 9076653868811560468630)) (node (lf 121510330785941) (lf 1135007169977434164) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 122609505796144) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483200005) (lf 2056431) (lf 1062972122370768988) (lf 2483200005)) (node (lf 6778331173) (lf 878304193193394216) (lf 945846087204601892) (lf 6778331173)) (node (lf 138551351550138) (lf 138546787024920) (lf 138551351550138) (lf 138551351550138)) (node (lf 53332555702301) (lf 1135024762163740748) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 85771571798148) (lf 3391789) (lf 7305712368694143107080) (lf 85771571798148)) (node (lf 3288686629) (lf 1135007172595253302) (lf 7231970447087142141994) (lf 3288686629)) (node (lf 663561) (lf 1116978477548339228) (lf 663561) (lf 663561)) (node (lf 7852564549) (lf 122604942131212) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980732527781374738436) (lf 3490139) (lf 891789696731316236) (lf 83418980732527781374738436)) (node (lf 8929061901273685835922) (lf 1117012567442522202) (lf 8117459203021131530290) (lf 8929061901273685835922)) (node (lf 6510223439) (lf 9150566937645734903848) (lf 6510223439) (lf 6510223439)) (node (lf 1958125) (lf 1004410480049553444) (lf 1958125) (lf 1958125))) (node (node (lf 121506840682637) (lf 963877532305375248) (lf 7748398204264028389396) (lf 121506840682637)) (node (lf 66524279119913) (lf 1008885487811264528) (lf 66524279119913) (lf 66524279119913)) (node (lf 7986667591) (lf 117653516156980) (lf 7986667591) (lf 7986667591)) (node (lf 16712130805) (lf 990896933328093234) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 4765048839) (lf 17249050873) (lf 9002641686692668473352) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 837765199141748782) (lf 9002839860469435924516) (lf 88859811120682653817520134)) (node (lf 96716463925156082222497824) (lf 954868679756480536) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1135030266232520916) (lf 9150566961834990714964) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 13892968591) (lf 3408183) (lf 7674737322161552801800) (lf 13892968591)) (node (lf 4093943821) (lf 107215269232704) (lf 936846584397054000) (lf 4093943821)) (node (lf 8634058124478159274122) (lf 8265105201110486532124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958119) (lf 1062954524816015372) (lf 1958119) (lf 1958119))) (node (node (lf 5838921751) (lf 3178869) (lf 7674674273965792755724) (lf 5838921751)) (node (lf 64325255864341) (lf 79169937670160) (lf 9002947957855609290808) (lf 64325255864341)) (node (lf 118211795902611) (lf 7822257252446690033710) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 860285396503117862) (lf 16577880275) (lf 16577880275))) (node (node (lf 221199) (lf 100066497314840) (lf 7674647256766074994708) (lf 221199)) (node (lf 136352328261800) (lf 9150593946049359642640) (lf 136352328261800) (lf 136352328261800)) (node (lf 8120967255) (lf 1135043453861691444) (lf 8120967255) (lf 8120967255)) (node (lf 16846315739) (lf 1098983324787834936) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 7231862342004387381256) (lf 92918464454789)) (node (lf 31339370061863) (lf 1135002774548742190) (lf 8707800041680603316260) (lf 31339370061863)) (node (lf 1630403) (lf 1117005965339246616) (lf 1630403) (lf 1630403)) (node (lf 6510321745) (lf 1004384089891045384) (lf 6510321745) (lf 6510321745))) (node (node (lf 88520417976457) (lf 3506497) (lf 7748299120674179547148) (lf 88520417976457)) (node (lf 96218744414351) (lf 113262784528460) (lf 891820483057057840) (lf 96218744414351)) (node (lf 59928820162573) (lf 927833887449972776) (lf 59928820162573) (lf 59928820162573)) (node (lf 136354878750888) (lf 1004406080929234964) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 3959660571) (lf 3473789) (lf 7674737324360576057356) (lf 3959660571)) (node (lf 93696104730989123407855638) (lf 756683907336044560) (lf 7748542345840383574084) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 8043735274921919152174) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187076642734132) (lf 882810541734133802) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1564815) (lf 123158389325848) (lf 9002947938064399990804) (lf 1564815)) (node (lf 138001260044443) (lf 837761893560287256) (lf 138001260044443) (lf 138001260044443)) (node (lf 1794139) (lf 1008908577555447866) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 891820484734795844) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1335435) (lf 1007735) (lf 1004417079669555274) (lf 1335435)) (node (lf 1008911880453062800) (lf 981874339434151964) (lf 7674611236765148987428) (lf 1008911880453062800)) (node (lf 4362575901) (lf 1116988373152940056) (lf 4362575901) (lf 4362575901)) (node (lf 53332555817037) (lf 981897974504865868) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 1946296333) (lf 3490079) (lf 801715503818473480) (lf 1946296333)) (node (lf 7181131819) (lf 138549404860468) (lf 828755793683021866) (lf 7181131819)) (node (lf 1035941177349128326) (lf 7084333436405832597532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892515) (lf 1098983321566609416) (lf 1892515) (lf 1892515))) (node (node (lf 12013756563) (lf 3162451) (lf 6789167508031340363788) (lf 12013756563)) (node (lf 32439284441139) (lf 981901280086278228) (lf 6936804531906789441586) (lf 32439284441139)) (node (lf 113813078204559) (lf 954855485617045544) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554371817700) (lf 1004393987374891044) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85837127537679366701088780) (lf 819744752043212816) (lf 7231862348601457147924) (lf 85837127537679366701088780)) (node (lf 31339772813337) (lf 7084369458605781860368) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510330671253) (lf 963872580610506804) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 129755190755376) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 10000343173) (lf 2023647) (lf 1099008066416705644) (lf 10000343173)) (node (lf 1026913085091496068) (lf 107213658619944) (lf 6789203550022498926628) (lf 1026913085091496068)) (node (lf 138551351550108) (lf 963870381587218456) (lf 138551351550108) (lf 138551351550108)) (node (lf 68725718556701) (lf 1117015860944044108) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 3154239499) (lf 3440943) (lf 9002812823478508863496) (lf 3154239499)) (node (lf 4093992997) (lf 102265520750650) (lf 9002857878166480322602) (lf 4093992997)) (node (lf 50032947060747) (lf 864776895462899740) (lf 50032947060747) (lf 50032947060747)) (node (lf 2007269) (lf 1004403881369075724) (lf 2007269) (lf 2007269))) (node (node (lf 83418980840616371656237060) (lf 3408225) (lf 1062926485121531916) (lf 83418980840616371656237060)) (node (lf 64325255864371) (lf 1117015865977405536) (lf 8117477217419641045042) (lf 64325255864371)) (node (lf 5436448785) (lf 819750793317351470) (lf 5436448785) (lf 5436448785)) (node (lf 1941713) (lf 936853736860024868) (lf 1941713) (lf 1941713))) (node (node (lf 121508719730837) (lf 1008913528579162128) (lf 828743699055116308) (lf 121508719730837)) (node (lf 66524816023577) (lf 8043708236831480463376) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804116164759) (lf 1008919572671742004) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249018041) (lf 1098983324385181746) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 13355786375) (lf 2105593) (lf 6567707497755597504520) (lf 13355786375)) (node (lf 100616656707719) (lf 107214061273134) (lf 7674692301558441803812) (lf 100616656707719)) (node (lf 106115557171361) (lf 1116998268757737496) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135028616763703452) (lf 9150593984532266614870) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 26939175854089) (lf 3211577) (lf 9002920909869565952008) (lf 26939175854089)) (node (lf 11068532865974057386020) (lf 954870336271843392) (lf 846777889042399280) (lf 11068532865974057386020)) (node (lf 44535388921869) (lf 783718697629237288) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 860277698713649172) (lf 16040911047) (lf 16040911047))) (node (node (lf 14429642887) (lf 3252619) (lf 7453331359479384997900) (lf 14429642887)) (node (lf 64324987297813) (lf 981863889643962384) (lf 9002893916859104002108) (lf 64324987297813)) (node (lf 120410953375891) (lf 7600923345159537033262) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 882796792805621798) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319067) (lf 105564055535640) (lf 8707691946493453205524) (lf 1319067)) (node (lf 94902964506261946789871642) (lf 85765396856856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120885273) (lf 7822284278442500816950) (lf 8120885273) (lf 8120885273)) (node (lf 16846119099) (lf 1004411581171810364) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 92368171745412) (lf 3457297) (lf 8117306057544056471560) (lf 92368171745412)) (node (lf 26940786647049) (lf 102265520603188) (lf 8707854084876131860516) (lf 26940786647049)) (node (lf 5704884293) (lf 1008922871206674456) (lf 5704884293) (lf 5704884293)) (node (lf 1153045214564941984) (lf 105012487651336) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 720655664502898824) (lf 3260741) (lf 6272631652368769122316) (lf 720655664502898824)) (node (lf 855780147877691534) (lf 119857706909772) (lf 1062957271447273520) (lf 855780147877691534)) (node (lf 59929625468941) (lf 1116985074618105896) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040960235) (lf 1004411578487455764) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537361547) (lf 3383707) (lf 7748542315054057996300) (lf 10537361547)) (node (lf 101717107957911) (lf 9150341744470226436112) (lf 8117513256112264724548) (lf 101717107957911)) (node (lf 6241820741) (lf 9150548926545760272430) (lf 6241820741) (lf 6241820741)) (node (lf 139104933028069) (lf 1098983323848310826) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2214830105) (lf 138551552344088) (lf 9003074038853966594068) (lf 2214830105)) (node (lf 9224227824150619963546) (lf 954855485616750616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104575551798932480008470554) (lf 927847081589702720) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224719069) (lf 1004417079266902084) (lf 141304224719069) (lf 141304224719069)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527069) (lf 1004423676336767044) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 107212853116956) (lf 6936723459416915230756) (lf 4362346521)) (node (lf 35738222026781) (lf 1134999473395925016) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139091) (lf 8265069192104676802624) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 5033271307) (lf 3326229) (lf 6567788562548890320904) (lf 5033271307)) (node (lf 101716168335497) (lf 113260637044788) (lf 801731996492890150) (lf 101716168335497)) (node (lf 1026937276495052932) (lf 1008926169741606936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 860290892048072712) (lf 942183) (lf 942183))) (node (node (lf 936836693155217544) (lf 3293515) (lf 7231862344203410636812) (lf 936836693155217544)) (node (lf 3288719401) (lf 138549404860492) (lf 1098987168514752560) (lf 3288719401)) (node (lf 1695823) (lf 7896026211044618059816) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 945860935041040404) (lf 16040943787) (lf 16040943787))) (node (node (lf 12550627467) (lf 89619861889040) (lf 8707800028486463782924) (lf 12550627467)) (node (lf 100617327796375) (lf 7822203192758487072784) (lf 8707773038774536716358) (lf 100617327796375)) (node (lf 7852433429) (lf 9298276001523035996206) (lf 7852433429) (lf 7852433429)) (node (lf 1135043461982863588) (lf 105015977410608) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 1089541) (lf 115457138689183988937637950) (lf 1062972121162809418) (lf 1089541)) (node (lf 1351843) (lf 1134996726765027356) (lf 801730896981262372) (lf 1351843)) (node (lf 68723570810909) (lf 5100699672) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605901) (lf 981901273039798348) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 86321394720907) (lf 3309861) (lf 936823494652854280) (lf 86321394720907)) (node (lf 129205167055019) (lf 927841589735833654) (lf 1062942977795948586) (lf 129205167055019)) (node (lf 4765294601) (lf 8264925057125391384604) (lf 4765294601) (lf 4765294601)) (node (lf 1990819) (lf 1004384090159480844) (lf 1990819) (lf 1990819))) (node (node (lf 15944596496403) (lf 3342675) (lf 8117333081340843999244) (lf 15944596496403)) (node (lf 92487031319405306755432466) (lf 981902379597906006) (lf 9002839868166017318962) (lf 92487031319405306755432466)) (node (lf 8781650092566125297806) (lf 9150512894450206359592) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958095) (lf 1004400584444756004) (lf 1958095) (lf 1958095))) (node (node (lf 86322065875085) (lf 89619861962768) (lf 6567788569145960087572) (lf 86322065875085)) (node (lf 31339772715033) (lf 7822284257551779889168) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269653364884) (lf 954868679756480564) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 1004406082942500914) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221601413) (lf 9445859000902036996286) (lf 6567671468958578475016) (lf 13221601413)) (node (lf 56628540153895) (lf 1008898686447255592) (lf 7674647265562168016932) (lf 56628540153895)) (node (lf 516143) (lf 102259682131992) (lf 516143) (lf 516143)) (node (lf 139103053766869) (lf 9150566958536455831630) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 9731956871) (lf 3277107) (lf 9002839845076273135624) (lf 9731956871)) (node (lf 7315218445) (lf 981886984287633466) (lf 9002956957358282653738) (lf 7315218445)) (node (lf 129207314800843) (lf 963856087936237596) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676901) (lf 1004410478438940684) (lf 15906676901) (lf 15906676901))) (node (node (lf 116558702747794) (lf 3539297) (lf 7305712370893166362636) (lf 116558702747794)) (node (lf 64324987412517) (lf 702640708586242064) (lf 9002956961756329164850) (lf 64324987412517)) (node (lf 15101206673) (lf 954858784151732270) (lf 15101206673) (lf 15101206673)) (node (lf 7852679251) (lf 1004423674189283364) (lf 7852679251) (lf 7852679251))) (node (node (lf 8117414157133615939724) (lf 107212852920344) (lf 990873288056373268) (lf 8117414157133615939724)) (node (lf 136901614297257) (lf 8043735258429244735504) (lf 136901614297257) (lf 136901614297257)) (node (lf 1108007568553853078) (lf 1135023662652096564) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 882806688410271800) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13356032135) (lf 17248821441) (lf 9002677715489687502856) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 963877534318641198) (lf 7674728330355460833316) (lf 8486285992611741450374)) (node (lf 1153027620231151776) (lf 119852807847960) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778327) (lf 9298276029010826690656) (lf 778327) (lf 778327))) (node (node (lf 82209907429028706310520840) (lf 3506491) (lf 6051198665889813790732) (lf 82209907429028706310520840)) (node (lf 26941189349415) (lf 1008911880586788928) (lf 1098979471933243440) (lf 26941189349415)) (node (lf 51132458688525) (lf 8043564134837543878696) (lf 51132458688525) (lf 51132458688525)) (node (lf 2040039) (lf 105013292957716) (lf 2040039) (lf 2040039))) (node (node (lf 1677893641) (lf 3539321) (lf 7305793435686459179020) (lf 1677893641)) (node (lf 1499191) (lf 6420169578360718196752) (lf 9002920938456868274236) (lf 1499191)) (node (lf 8929206032956583854226) (lf 9298023799943902789678) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 1098983323579875366) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269911) (lf 113262784528408) (lf 8117414150532183326740) (lf 1269911)) (node (lf 103916399648923) (lf 981870486713761816) (lf 103916399648923) (lf 103916399648923)) (node (lf 696345) (lf 9150512902146787754038) (lf 696345) (lf 696345)) (node (lf 114852675792889672658419804) (lf 990896933999181884) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1335429) (lf 9445872513900345131228) (lf 1098986074036666436) (lf 1335429)) (node (lf 6510092321) (lf 878307490923020316) (lf 8707610890496253411364) (lf 6510092321)) (node (lf 68723570860085) (lf 864786790262095896) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675210) (lf 8265123235300205346880) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 11476770955) (lf 3391773) (lf 765686706665242632) (lf 11476770955)) (node (lf 12416524453) (lf 119857706909748) (lf 936839987327270950) (lf 12416524453)) (node (lf 5302181895) (lf 1135030259721961496) (lf 5302181895) (lf 5302181895)) (node (lf 1925349) (lf 1004410478170505224) (lf 1925349) (lf 1925349))) (node (node (lf 5570453523) (lf 3457357) (lf 7748371178268217606156) (lf 5570453523)) (node (lf 26941189333009) (lf 963883583041880142) (lf 945870276460675120) (lf 26941189333009)) (node (lf 100948774286038799349235726) (lf 864783492532666408) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 990873288258060308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1286173) (lf 734172510832263184) (lf 9003074034455920082956) (lf 1286173)) (node (lf 9076653869361651925158) (lf 9297942718657935556624) (lf 8707854105766852788298) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 963870381587218484) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748884) (lf 122608700391472) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 1409392645) (lf 2105567) (lf 1062964968028889170) (lf 1409392645)) (node (lf 1351717) (lf 819747502097350696) (lf 891802890870849572) (lf 1351717)) (node (lf 139100906021021) (lf 119852807651352) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057749) (lf 981902372551442508) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 79174300680324) (lf 3326247) (lf 1098953083654111240) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 1008913531129298998) (lf 6936804527508742930474) (lf 1053937981793255562)) (node (lf 663621) (lf 837755296490618908) (lf 663621) (lf 663621)) (node (lf 7852630117) (lf 860280996711710732) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801155093) (lf 3391835) (lf 828739301008605196) (lf 46732801155093)) (node (lf 1089973376620322978) (lf 1135024766928781398) (lf 7453367409167124955186) (lf 1089973376620322978)) (node (lf 5436465229) (lf 9298113868637915480104) (lf 5436465229) (lf 5436465229)) (node (lf 16040911055) (lf 1004406082002976804) (lf 16040911055) (lf 16040911055))) (node (node (lf 88521223348365) (lf 954852740864573456) (lf 6789167512429386874900) (lf 88521223348365)) (node (lf 35737953542169) (lf 927820693310636048) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761367) (lf 1135012667535654964) (lf 1761367) (lf 1761367)) (node (lf 8658034805) (lf 1004417078058942514) (lf 8658034805) (lf 8658034805)))) (node (node (node (lf 7231862348606289805445) (lf 8658034785) (lf 7305541231908302716936) (lf 7231862348606289805445)) (node (lf 56628003266567) (lf 1135014319756378152) (lf 7674674287159932289060) (lf 56628003266567)) (node (lf 1564847) (lf 1135009369000722456) (lf 1564847) (lf 1564847)) (node (lf 123709890928797) (lf 8265105231896812109908) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 13892706443) (lf 3391797) (lf 7674728314962298044424) (lf 13892706443)) (node (lf 4094042125) (lf 1116999922454822970) (lf 846774590507466800) (lf 4094042125)) (node (lf 981897982089117834) (lf 1134992876326453276) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892455) (lf 1004417075508805644) (lf 1892455) (lf 1892455))) (node (node (lf 1237015) (lf 3342691) (lf 6936804511016068513804) (lf 1237015)) (node (lf 64325524332597) (lf 819734300642705424) (lf 7748515317645549535288) (lf 64325524332597)) (node (lf 102158438020455122562727954) (lf 7822239238048180518958) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 1099000915631702052) (lf 16846332147) (lf 16846332147))) (node (node (lf 270359) (lf 107214061027352) (lf 7231925398996240449556) (lf 270359)) (node (lf 136352328261814) (lf 9150548910053085855760) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120885333) (lf 1117012562409111604) (lf 8120885333) (lf 8120885333)) (node (lf 16980599019) (lf 945860937456959544) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2751602697) (lf 3293443) (lf 6567779555349635563528) (lf 2751602697)) (node (lf 26940786663461) (lf 1008913530592428078) (lf 8707755005684329529380) (lf 26940786663461)) (node (lf 614467) (lf 954876376337989656) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 134153237332063) (lf 1827031) (lf 1827031))) (node (node (lf 79724190736521) (lf 3408193) (lf 6789068428839538032652) (lf 79724190736521)) (node (lf 91277957943850287122169870) (lf 1135012670153392192) (lf 990895278289027120) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 819747494782468136) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876137) (lf 860288693830090772) (lf 1876137) (lf 1876137))) (node (node (lf 1269787) (lf 3391869) (lf 8707745985290935238668) (lf 1269787)) (node (lf 65424633159703) (lf 756683905725431824) (lf 8707755023276515573828) (lf 65424633159703)) (node (lf 5704933445) (lf 8265069182209072152622) (lf 5704933445) (lf 5704933445)) (node (lf 112434676557187077582258228) (lf 860288695306485802) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1237135) (lf 117660831105048) (lf 9002893894868871446548) (lf 1237135)) (node (lf 138001394393243) (lf 783718697226534936) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120967193) (lf 7822284280641524072506) (lf 8120967193) (lf 8120967193)) (node (lf 114852565098911132447113276) (lf 1098983325056270396) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335431) (lf 1056891) (lf 1004423676470984774) (lf 1335431)) (node (lf 12953329809) (lf 927848736091652124) (lf 6936741473815424745508) (lf 12953329809)) (node (lf 4362575925) (lf 963865983540641816) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956382669815962) (lf 9298276011418640646208) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 13624500363) (lf 3522845) (lf 7305676339897124077576) (lf 13624500363)) (node (lf 1400875) (lf 136350381572148) (lf 6936804525309719674918) (lf 1400875)) (node (lf 118211393151111) (lf 756690504405811228) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 1004417075240370184) (lf 1925351) (lf 1925351))) (node (node (lf 14161191059) (lf 3457359) (lf 6567788564747913576460) (lf 14161191059)) (node (lf 4362477585) (lf 1135020366734786638) (lf 1062970465587003440) (lf 4362477585)) (node (lf 131405666967755) (lf 8265006128515753967656) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389501005) (lf 1098983322371915796) (lf 8389501005) (lf 8389501005))) (node (node (lf 51129237020685) (lf 878297594512916496) (lf 6567779561946705330196) (lf 51129237020685)) (node (lf 1515577) (lf 963849490866274320) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 864793387331960884) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 115461539381296) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630683653) (lf 2056415) (lf 1098999268176199772) (lf 4630683653)) (node (lf 55528894308389) (lf 864783498371137576) (lf 990882084149395492) (lf 55528894308389)) (node (lf 1135012671898730652) (lf 864791188308672536) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725987057693) (lf 1008926169741606988) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1171471) (lf 3457325) (lf 7748434226463977652232) (lf 1171471)) (node (lf 4094042155) (lf 1135014320695902262) (lf 7305757423382114566186) (lf 4094042155)) (node (lf 1663051) (lf 1134992876326256668) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 860285394758287372) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371656237074) (lf 3539291) (lf 909804095509233676) (lf 83418980840616371656237074)) (node (lf 33538930286643) (lf 1135026963804553306) (lf 9002902918560800620594) (lf 33538930286643)) (node (lf 5436465169) (lf 9150593959243499175976) (lf 5436465169) (lf 5436465169)) (node (lf 16040960209) (lf 1004411579561197604) (lf 16040960209) (lf 16040960209))) (node (node (lf 121508719763613) (lf 981874338628845584) (lf 8707628896098669903892) (lf 121508719763613)) (node (lf 66524279119897) (lf 1116971880478769168) (lf 66524279119897) (lf 66524279119897)) (node (lf 5839052823) (lf 119852807847988) (lf 5839052823) (lf 5839052823)) (node (lf 16712130745) (lf 990889780932476978) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 9597689991) (lf 2105597) (lf 6051198663690790535176) (lf 9597689991)) (node (lf 100617059377319) (lf 864786796906020910) (lf 7231970443788607258660) (lf 100617059377319)) (node (lf 96718788228421268288241696) (lf 963875879145439256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1008927827197329564) (lf 9150593983432754987092) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 7600842263877932630150) (lf 3424567) (lf 8707754990291166740488) (lf 7600842263877932630150)) (node (lf 7315365925) (lf 927847087293972544) (lf 990889780730806320) (lf 7315365925)) (node (lf 44535388921925) (lf 9150548916650155622428) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023655) (lf 1062972117002059788) (lf 2023655) (lf 2023655))) (node (node (lf 12282159251) (lf 3277173) (lf 8707691942095406694412) (lf 12282159251)) (node (lf 33538661720085) (lf 927820693310210064) (lf 7305793462074738245692) (lf 33538661720085)) (node (lf 133605361361107) (lf 8264979110216524578862) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 860288695038050342) (lf 16577880243) (lf 16577880243))) (node (node (lf 778267) (lf 107214597963800) (lf 7748434233061047418900) (lf 778267)) (node (lf 1531963) (lf 9298275985030361579536) (lf 1531963) (lf 1531963)) (node (lf 6510272537) (lf 7822257256844736544822) (lf 6510272537) (lf 6510272537)) (node (lf 16846315707) (lf 1099000916973879352) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 756683911430455428) (lf 3326221) (lf 7305649318299359805448) (lf 756683911430455428)) (node (lf 26940786663433) (lf 1135014320159031342) (lf 9002947946860493013028) (lf 26940786663433)) (node (lf 1663171) (lf 1135020364117164056) (lf 1663171) (lf 1663171)) (node (lf 106390194929471084095471648) (lf 860277697908342792) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 114908697043081) (lf 3522881) (lf 8117234002149041668108) (lf 114908697043081)) (node (lf 131403384971431) (lf 116559171977292) (lf 909834881834975280) (lf 131403384971431)) (node (lf 59929625468997) (lf 954855485616848936) (lf 59929625468997) (lf 59929625468997)) (node (lf 1925227) (lf 882810540257738772) (lf 1925227) (lf 1925227))) (node (node (lf 6107144219) (lf 3506557) (lf 8707754992490189996044) (lf 6107144219)) (node (lf 93696104730989123407757334) (lf 7600815242275805528080) (lf 8117477227315245695044) (lf 93696104730989123407757334)) (node (lf 64327135158341) (lf 8265096203806836424750) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 882798991828877354) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1826959) (lf 136350381572120) (lf 8117513229723985657876) (lf 1826959)) (node (lf 7010609527555859234970) (lf 864783491727163416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398278219) (lf 8043735281518988918842) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 1004411581708681284) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1597579) (lf 1007727) (lf 945866978798223434) (lf 1597579)) (node (lf 303139) (lf 981891931620196380) (lf 7748398213060121411620) (lf 303139)) (node (lf 8389140541) (lf 1135002771930857496) (lf 8389140541) (lf 8389140541)) (node (lf 68725987057755) (lf 1008919572671742028) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 42333143965709) (lf 3522847) (lf 828737101985349640) (lf 42333143965709)) (node (lf 32438747488267) (lf 138551552344116) (lf 846770192460939306) (lf 32438747488267)) (node (lf 1035945575395639430) (lf 783712102170083356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 1098953083654496264) (lf 1990891) (lf 1990891))) (node (node (lf 14161240211) (lf 3195219) (lf 6936741460621285212172) (lf 14161240211)) (node (lf 30240126951443) (lf 1008922875703066708) (lf 7231952437086679138354) (lf 30240126951443)) (node (lf 131405532717199) (lf 963862685006004264) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 860280998322323492) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663781805736280084) (lf 878301992559493136) (lf 7305649324896429572116) (lf 85837127663781805736280084)) (node (lf 66524279136309) (lf 9150404794865009737744) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705007206549) (lf 1008908577555300404) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 134153237332016) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074084997) (lf 2023615) (lf 5460866824533992112136) (lf 11074084997)) (node (lf 125355399856260) (lf 927848736896958504) (lf 6936777502612443775012) (lf 125355399856260)) (node (lf 1564735) (lf 1008906378532012056) (lf 1564735) (lf 1564735)) (node (lf 68725718491165) (lf 1135043453861691468) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 5301723147) (lf 3457327) (lf 6936804508817045258248) (lf 5301723147)) (node (lf 2885984269) (lf 927843788759089210) (lf 7674728333653995716650) (lf 2885984269)) (node (lf 50033081278475) (lf 8265006121918684200988) (lf 50033081278475) (lf 50033081278475)) (node (lf 1876165) (lf 860290892316508172) (lf 1876165) (lf 1876165))) (node (node (lf 117108525670547) (lf 3440993) (lf 1098955282677366796) (lf 117108525670547)) (node (lf 33538661834789) (lf 1135030262339436640) (lf 9002920932959310135346) (lf 33538661834789)) (node (lf 53331750395921) (lf 837765192095268910) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248919761) (lf 1004417077119418404) (lf 17248919761) (lf 17248919761))) (node (node (lf 121508719730829) (lf 1116982327450206224) (lf 846758097833033748) (lf 121508719730829)) (node (lf 66524279021593) (lf 8265069165716397735952) (lf 66524279021593) (lf 66524279021593)) (node (lf 135804116066455) (lf 1117005965339246644) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 1099000916571226162) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11208351879) (lf 17249018081) (lf 6789068426640514777096) (lf 11208351879)) (node (lf 100617059360903) (lf 927837191689322542) (lf 8707709969688055742500) (lf 100617059360903)) (node (lf 141300197728441) (lf 1135012667535654936) (lf 141300197728441) (lf 141300197728441)) (node (lf 1135030266232471708) (lf 9298167937122211463254) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 26939175837705) (lf 3359035) (lf 8707800026287440527368) (lf 26939175837705)) (node (lf 11068532865974057385996) (lf 963875884313002048) (lf 882806686598234160) (lf 11068532865974057385996)) (node (lf 51132458688581) (lf 7084333443002902364200) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911015) (lf 1004392886789505044) (lf 16040911015) (lf 16040911015))) (node (node (lf 14429905047) (lf 3375481) (lf 7674692288364302270476) (lf 14429905047)) (node (lf 93089501971846011145191444) (lf 1008885487810838544) (lf 7453376421863937851452) (lf 93089501971846011145191444)) (node (lf 133605361344659) (lf 7822284274044454305838) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 891817740720455718) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319063) (lf 107215269134360) (lf 7231970434992514236436) (lf 1319063)) (node (lf 94905178124558541550665770) (lf 864776894657298456) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794709) (lf 8265006136212335362102) (lf 794709) (lf 794709)) (node (lf 9298289549712696230074) (lf 909832140706365500) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 92368641532038) (lf 3490065) (lf 8707601867903835865096) (lf 92368641532038)) (node (lf 31338833158153) (lf 105564055535668) (lf 9003001990056021557284) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 1117009263874179096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005126304) (lf 122604673695752) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7674566190327676371080) (lf 3293509) (lf 738667307924226060) (lf 7674566190327676371080)) (node (lf 1071961176664260774) (lf 119859854393420) (lf 1098986069003108400) (lf 1071961176664260774)) (node (lf 100344827939109294114947140) (lf 7084369471799921393704) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 909832138022010900) (lf 16846266603) (lf 16846266603))) (node (node (lf 12550643867) (lf 3408255) (lf 8117477196528920117260) (lf 12550643867)) (node (lf 135802102669491) (lf 9297915697060171284496) (lf 9002956971651933814852) (lf 135802102669491)) (node (lf 7852499029) (lf 8265123225404600696878) (lf 7852499029) (lf 7852499029)) (node (lf 139104933028053) (lf 105015306240048) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2214830097) (lf 756694358065217564) (lf 6272640672762163413028) (lf 2214830097)) (node (lf 9224227823600260169882) (lf 963862685005709336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 954868679756578880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 945863686705791044) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 1106053) (lf 139104664527037) (lf 1062957277017636932) (lf 1106053)) (node (lf 6509830169) (lf 878301993364799516) (lf 7231871364596804927524) (lf 6509830169)) (node (lf 68723839311931) (lf 95661001654296) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139083) (lf 9150512907644345892928) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 5033517067) (lf 3408153) (lf 6789149491433807593480) (lf 5033517067)) (node (lf 12416524455) (lf 113262784528436) (lf 828753594659766310) (lf 12416524455)) (node (lf 1026937276495052932) (lf 1117012562409111576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942187) (lf 1004406080123928584) (lf 942187) (lf 942187))) (node (node (lf 1204243) (lf 3342667) (lf 7305649320498383061004) (lf 1204243)) (node (lf 4362477615) (lf 138551552344140) (lf 936859778536783920) (lf 4362477615)) (node (lf 44535523139655) (lf 8264961092519480180776) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 945837291984273428) (lf 16846250187) (lf 16846250187))) (node (node (lf 14698111115) (lf 95668450910254) (lf 9002956940865608237068) (lf 14698111115)) (node (lf 135801968418983) (lf 8043564121643404345360) (lf 9003074066341757288518) (lf 135801968418983)) (node (lf 64327672045637) (lf 837769590141796404) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863572) (lf 122608163455024) (lf 1135043461982863572) (lf 1135043461982863572)))) (node (node (node (lf 872488965) (lf 2105595) (lf 1099000918584492112) (lf 872488965)) (node (lf 1368227) (lf 1135014318951071772) (lf 828752495148138532) (lf 1368227)) (node (lf 8389107741) (lf 113254932578328) (lf 8389107741) (lf 8389107741)) (node (lf 51133398229021) (lf 1008922871206674508) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 86321394720901) (lf 3326245) (lf 945830694041813000) (lf 86321394720901)) (node (lf 129205167022219) (lf 954870335600754742) (lf 1098971775351783466) (lf 129205167022219)) (node (lf 663623) (lf 9150368772665060474908) (lf 663623) (lf 663623)) (node (lf 1597603) (lf 860277698176778252) (lf 1597603) (lf 1597603))) (node (node (lf 29139004465171) (lf 3211609) (lf 8707628891700623392780) (lf 29139004465171)) (node (lf 102816619585683) (lf 1008923975214694486) (lf 7453331380370105925682) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 7896161319033439420456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958063) (lf 860288694903832612) (lf 1958063) (lf 1958063))) (node (node (lf 103914386186381) (lf 107212048007184) (lf 6936723450620822208532) (lf 103914386186381)) (node (lf 66524279136297) (lf 7896071233846752313360) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098995421161226388) (lf 963875879145439284) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 882810542271004722) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074183301) (lf 8658067577) (lf 6789032397843495747592) (lf 11074183301)) (node (lf 56627600613383) (lf 1008913530189774888) (lf 7748434241857140441124) (lf 56627600613383)) (node (lf 1581247) (lf 954865381221548056) (lf 1581247) (lf 1581247)) (node (lf 121510733455517) (lf 9298140911126400680014) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 11745239183) (lf 3309875) (lf 8707709954294892953608) (lf 11745239183)) (node (lf 4094042149) (lf 1008908582051905594) (lf 8707854088174666743850) (lf 4094042149)) (node (lf 120410416439435) (lf 981870486714155036) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443547845) (lf 1004411577950584844) (lf 16443547845) (lf 16443547845))) (node (node (lf 116558232961156) (lf 3162467) (lf 7453286323483111211020) (lf 116558232961156)) (node (lf 64324987412501) (lf 756683904919994384) (lf 7674692312553558081592) (lf 64324987412501)) (node (lf 123159329751184) (lf 1008901980485484590) (lf 123159329751184) (lf 123159329751184)) (node (lf 7852679219) (lf 1062954526426628132) (lf 7852679219) (lf 7852679219))) (node (node (lf 8117414155484147122316) (lf 92369915805720) (lf 1062930883168043028) (lf 8117414155484147122316)) (node (lf 136902151184553) (lf 9150539902853831098384) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076798001593970114710) (lf 1008923970718318644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 1004410481391730744) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1122313) (lf 3162371) (lf 6125057697579801018376) (lf 1122313)) (node (lf 8486322021408760414342) (lf 981880387217866798) (lf 8707745998485074772004) (lf 8486322021408760414342)) (node (lf 1153027620231119008) (lf 123151745384472) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 778319) (lf 105015977697340) (lf 778319) (lf 778319))) (node (node (lf 82209907429036952849072140) (lf 3522875) (lf 6272559594774731063308) (lf 82209907429036952849072140)) (node (lf 25841409253391) (lf 1008913531800387648) (lf 882808885621522480) (lf 25841409253391)) (node (lf 59928551710733) (lf 8264925063722461151272) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892521) (lf 122605479002132) (lf 1892521) (lf 1892521))) (node (node (lf 3825410069) (lf 3187075) (lf 7453367388276404027404) (lf 3825410069)) (node (lf 31339772796967) (lf 702640711807500304) (lf 8707800054874742849596) (lf 31339772796967)) (node (lf 8929206034056095482002) (lf 1008901980485681198) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306044981) (lf 1099000915765919782) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1269903) (lf 116559171977240) (lf 9002857866071852417044) (lf 1269903)) (node (lf 138001394393267) (lf 1008892084880637976) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120868889) (lf 8265105215404137693238) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658419772) (lf 990895278490615868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1597573) (lf 9445872513900345131196) (lf 1098986069003329604) (lf 1597573)) (node (lf 10805813393) (lf 89620667269148) (lf 765702099828031524) (lf 10805813393)) (node (lf 4094124061) (lf 95662612267032) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 9150566950839874437184) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 13624254603) (lf 3440925) (lf 6567806576947399835656) (lf 13624254603)) (node (lf 11342749833) (lf 123156241842228) (lf 990883183661023270) (lf 11342749833)) (node (lf 6912925767) (lf 1135043453861691416) (lf 6912925767) (lf 6912925767)) (node (lf 1990885) (lf 891817738707189768) (lf 1990885) (lf 1990885))) (node (node (lf 10134659219) (lf 3490125) (lf 8117306059743079727116) (lf 10134659219)) (node (lf 35737416622097) (lf 1008919577168183374) (lf 990906273405468720) (lf 35737416622097)) (node (lf 100949364644900102929465358) (lf 7600923341861002149928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 1004423673115541524) (lf 1941613) (lf 1941613))) (node (node (lf 33537051025429) (lf 878287698908119056) (lf 6125057704176870785044) (lf 33537051025429)) (node (lf 9076653869361651925142) (lf 819734300642934800) (lf 9003074071839315427408) (lf 9076653869361651925142)) (node (lf 121510330785989) (lf 1008906378532012084) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 122608834625584) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 2105535) (lf 1099000918718709842) (lf 2483134469)) (node (lf 3557105701) (lf 878301994170105896) (lf 909817289648767012) (lf 3557105701)) (node (lf 139101174472861) (lf 123151745187864) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555767837) (lf 1008923970718318668) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 85771571798154) (lf 3326251) (lf 6936777487219280986120) (lf 85771571798154)) (node (lf 1053944578863022218) (lf 1116992774085738550) (lf 7305739408983605051434) (lf 1053944578863022218)) (node (lf 5436383241) (lf 864776894657495068) (lf 5436383241) (lf 5436383241)) (node (lf 7315693637) (lf 76970042195980) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004465157) (lf 3440987) (lf 846753699786522636) (lf 29139004465157)) (node (lf 1089971177395601554) (lf 1008926174237950042) (lf 9002893911361545863218) (lf 1089971177395601554)) (node (lf 53331750412365) (lf 8265105207707556298792) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 882810541331480612) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506840682645) (lf 954870333050617872) (lf 7305676346494193844244) (lf 121506840682645)) (node (lf 66524816023605) (lf 954842291477512208) (lf 66524816023605) (lf 66524816023605)) (node (lf 5839151175) (lf 113254932774964) (lf 5839151175) (lf 5839151175)) (node (lf 8121131065) (lf 945860937054306354) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 2617319431) (lf 8658034753) (lf 7674476113383164837896) (lf 2617319431)) (node (lf 56628540137479) (lf 95668450787374) (lf 8117396144929766834212) (lf 56628540137479)) (node (lf 1581121) (lf 105558217064472) (lf 1581121) (lf 1581121)) (node (lf 139103322218653) (lf 9150548947436481200212) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 11745222791) (lf 3424565) (lf 8707745983091911983112) (lf 11745222791)) (node (lf 7315365937) (lf 1135009371618508858) (lf 882803388063301680) (lf 7315365937)) (node (lf 1053955576127045770) (lf 8043708243428550230044) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986798663) (lf 945860934504169484) (lf 7986798663) (lf 7986798663))) (node (node (lf 3691192343) (lf 3285391) (lf 7231952416195958210572) (lf 3691192343)) (node (lf 31339638464533) (lf 837748699420622864) (lf 8707746009480191049784) (lf 31339638464533)) (node (lf 120410953392339) (lf 8264961095818015064110) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 860280998456541222) (lf 16443662547) (lf 16443662547))) (node (node (lf 778273) (lf 10939170840) (lf 7305712375291212873748) (lf 778273)) (node (lf 136351858475176) (lf 8265123208911926280208) (lf 136351858475176) (lf 136351858475176)) (node (lf 5839167513) (lf 1117015860944044084) (lf 5839167513) (lf 5839167513)) (node (lf 16980599003) (lf 1004418177973239864) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2751668233) (lf 3318163) (lf 6789140484234552836104) (lf 2751668233)) (node (lf 31338833174565) (lf 1116988376039227438) (lf 9002902910864219226148) (lf 31338833174565)) (node (lf 680003) (lf 981897974504865816) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 860268901815189512) (lf 1827023) (lf 1827023))) (node (node (lf 114908697059469) (lf 3440961) (lf 6936642381429482881036) (lf 114908697059469)) (node (lf 91277957943850287122137102) (lf 1135014321366990912) (lf 1062952873400696880) (lf 91277957943850287122137102)) (node (lf 59929625501773) (lf 864783491727261736) (lf 59929625501773) (lf 59929625501773)) (node (lf 16711983273) (lf 1004403881905946644) (lf 16711983273) (lf 16711983273))) (node (node (lf 1946378259) (lf 3416479) (lf 9002893890470824935436) (lf 1946378259)) (node (lf 93694038668630720082395158) (lf 6862945479326081286160) (lf 9002902928456405270596) (lf 93694038668630720082395158)) (node (lf 7852433491) (lf 9150512897748741242926) (lf 7852433491) (lf 7852433491)) (node (lf 112434528969722038816768052) (lf 1004403883382341674) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1564823) (lf 119859854393368) (lf 9002902902068126203924) (lf 1564823)) (node (lf 102816351084699) (lf 92362466721816) (lf 102816351084699) (lf 102816351084699)) (node (lf 991257) (lf 9150449853951027707962) (lf 991257) (lf 991257)) (node (lf 114852675792886373586534460) (lf 1099000917242314812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1597575) (lf 1056879) (lf 1062972120894373958) (lf 1597575)) (node (lf 15100813457) (lf 954870333855924252) (lf 7231889378995314442276) (lf 15100813457)) (node (lf 35738221977629) (lf 981880382318559256) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810525) (lf 954876376337989708) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3359007) (lf 8707628889501600137224) (lf 1155085)) (node (lf 3959808043) (lf 136347495456820) (lf 8707800042780114944038) (lf 3959808043)) (node (lf 1035945575865442498) (lf 9150341751067296202780) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990887) (lf 945860934235734024) (lf 1990887) (lf 1990887))) (node (node (lf 12013723795) (lf 3490127) (lf 6936723446222775697420) (lf 12013723795)) (node (lf 35737416572945) (lf 1135020368882270286) (lf 1098999263142838320) (lf 35737416572945)) (node (lf 114912858267791) (lf 9150449844055423057960) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484331) (lf 1099000914557960212) (lf 16980484331) (lf 16980484331))) (node (node (lf 51131384569877) (lf 89619861766160) (lf 6789140490831622602772) (lf 51131384569877)) (node (lf 35737953558581) (lf 1008885487811067920) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319253) (lf 102259682132020) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 120959097602096) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630814725) (lf 2056383) (lf 1099000919389798492) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 878307491728326696) (lf 1062939679261065252) (lf 88255274414891845003001860)) (node (lf 1135012671898730652) (lf 100060658843672) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725718556749) (lf 1117012562409111628) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 3154255887) (lf 3359023) (lf 8117369107938839773192) (lf 3154255887)) (node (lf 3288686605) (lf 864793393975787578) (lf 7674692304856976687146) (lf 3288686605)) (node (lf 50033081294923) (lf 819740899189112860) (lf 50033081294923) (lf 50033081294923)) (node (lf 6778560549) (lf 1004400582834143244) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840614172431630340) (lf 3318163) (lf 936825693676109836) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 1135026965952036954) (lf 7674755359649806499890) (lf 31339638579237)) (node (lf 53331750412305) (lf 9298167911833444024360) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958097) (lf 909832139095752740) (lf 1958097) (lf 1958097))) (node (node (lf 103914386137229) (lf 981891930814890000) (lf 9002776801278559600660) (lf 103914386137229)) (node (lf 35737953443865) (lf 7822347307946563190800) (lf 35737953443865) (lf 35737953443865)) (node (lf 135804116164807) (lf 123151745384500) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018101) (lf 1004423675128807474) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 10134560903) (lf 17249050849) (lf 6272559592575707807752) (lf 10134560903)) (node (lf 96218610196615) (lf 878307492130979886) (lf 7305757420083579682852) (lf 96218610196615)) (node (lf 96718788228421268288176160) (lf 981890277923356696) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9298167940976811344028) (lf 9298167936022699835476) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1187857) (lf 3506487) (lf 9002902895471056437256) (lf 1187857)) (node (lf 7315169293) (lf 927848738507571264) (lf 1062947375842476080) (lf 7315169293)) (node (lf 51132727140427) (lf 9298140883638609985564) (lf 51132727140427) (lf 51132727140427)) (node (lf 1892551) (lf 1098983321835044876) (lf 1892551) (lf 1892551))) (node (node (lf 14429642899) (lf 3309941) (lf 7231970430594467725324) (lf 14429642899)) (node (lf 64325524299813) (lf 954842291477086224) (lf 7748515319844572790844) (lf 64325524299813)) (node (lf 133604958691475) (lf 9150422825756193669166) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846315731) (lf 860290894061338662) (lf 16846315731) (lf 16846315731))) (node (node (lf 188431) (lf 102265520603160) (lf 9002812830075578630164) (lf 188431)) (node (lf 33539064487979) (lf 756690501989793816) (lf 33539064487979) (lf 33539064487979)) (node (lf 991319) (lf 864791189114060854) (lf 991319) (lf 991319)) (node (lf 16846250203) (lf 882810542942093372) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 79174032212100) (lf 3375377) (lf 7453223270889304653832) (lf 79174032212100)) (node (lf 31338833174537) (lf 100066497314868) (lf 8707809048879858073636) (lf 31338833174537)) (node (lf 1728707) (lf 963886874261880856) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 1004392885984198664) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 114909770817677) (lf 3547567) (lf 8707529812508821061644) (lf 114909770817677)) (node (lf 131403384971407) (lf 116561319460940) (lf 936856480001851440) (lf 131403384971407)) (node (lf 51132458639373) (lf 963862685005807656) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742795) (lf 882786897200971796) (lf 7315742795) (lf 7315742795))) (node (node (lf 6107389979) (lf 3539325) (lf 9002902897670079692812) (lf 6107389979)) (node (lf 93696104730988573316399126) (lf 7822176171160722800656) (lf 8707773037675025088580) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 9150539919346505515054) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 1004423674591936554) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8191210140627507527822) (lf 136352529055768) (lf 9002956945263654748180) (lf 8191210140627507527822)) (node (lf 9224227824150620029098) (lf 92364077334552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398212635) (lf 8265105217603160948794) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180221) (lf 909834883244310596) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 1335443) (lf 1007711) (lf 990902975072010314) (lf 1335443)) (node (lf 319523) (lf 1008895937198424092) (lf 8117333094534983532580) (lf 319523)) (node (lf 68723839311901) (lf 100059182432280) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555816989) (lf 1117005965339246668) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 5167521805) (lf 3178789) (lf 846751500763267080) (lf 5167521805)) (node (lf 58827831894059) (lf 837769597188259894) (lf 882798990016774186) (lf 58827831894059)) (node (lf 8486466157489704943750) (lf 7600842270470639566876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 1099000913752653832) (lf 1925315) (lf 1925315))) (node (node (lf 14161436819) (lf 3227987) (lf 7231889365801174908940) (lf 14161436819)) (node (lf 63225610018867) (lf 1008922877850550356) (lf 7305739413381651562546) (lf 63225610018867)) (node (lf 131405532684431) (lf 1008898681950797864) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 105014366699556) (lf 7449731119) (lf 7449731119))) (node (node (lf 85837127663781805736280076) (lf 837759150552727568) (lf 7674584206371291693076) (lf 85837127663781805736280076)) (node (lf 35737953558569) (lf 9150422809263519252496) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 1116994970222805044) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 860288695843356722) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221568645) (lf 1958111) (lf 6051162634893771505672) (lf 13221568645)) (node (lf 1368103) (lf 954855490918711336) (lf 7231925407792333471780) (lf 1368103)) (node (lf 532543) (lf 1116992771199516696) (lf 532543) (lf 532543)) (node (lf 123709890978005) (lf 8043735292514105196622) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 5301723143) (lf 3506479) (lf 7674674271766769500168) (lf 5301723143)) (node (lf 7315218469) (lf 954865386523361338) (lf 9002902914162754109482) (lf 7315218469)) (node (lf 99740291179273090748661770) (lf 9150449837458353291292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876133) (lf 1004406080392364044) (lf 1876133) (lf 1876133))) (node (node (lf 117108525670533) (lf 3473761) (lf 6789203536828359393292) (lf 117108525670533)) (node (lf 33538661834773) (lf 1135030264486920288) (lf 7748569357542543196210) (lf 33538661834773)) (node (lf 6510223377) (lf 864786790262145070) (lf 6510223377) (lf 6510223377)) (node (lf 2105553) (lf 945860936114782244) (lf 2105553) (lf 2105553))) (node (node (lf 6936696433977169445004) (lf 1116999919636250640) (lf 882786895388868628) (lf 6936696433977169445004)) (node (lf 94300641436780481642561560) (lf 9150512881256066826256) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1108007568553951430) (lf 981901273039798324) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 860290895269298232) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 17249018049) (lf 6936642379230459625480) (lf 13355835527)) (node (lf 127005875364007) (lf 927848737299611694) (lf 9002857874867945439268) (lf 127005875364007)) (node (lf 869299194305118368) (lf 113254932774936) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911))) (node (node (lf 44533509398541) (lf 3391803) (lf 8707854069482969071624) (lf 44533509398541)) (node (lf 11068532865973654683660) (lf 963877535526600768) (lf 891813885987192880) (lf 11068532865973654683660)) (node (lf 59928551710789) (lf 783718699239850024) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 860278798225293332) (lf 16577781959) (lf 16577781959))) (node (node (lf 963870385950048390) (lf 3408249) (lf 7748479264659274694668) (lf 963870385950048390)) (node (lf 93091568025198314593337380) (lf 1116971880478343184) (lf 8707755018878469062716) (lf 93091568025198314593337380)) (node (lf 8929206034056162730178) (lf 8043645202929371578414) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 945860936248999974) (lf 2007157) (lf 2007157))) (node (node (lf 1319055) (lf 10939367448) (lf 7305757411287486660628) (lf 1319055)) (node (lf 94905178124558541550665754) (lf 85767007469592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967253) (lf 9150449851752004452406) (lf 8120967253) (lf 8120967253)) (node (lf 2072701) (lf 936853738470637628) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92368641532036) (lf 3178773) (lf 9002749773083725561864) (lf 92368641532036)) (node (lf 31339370061833) (lf 107215269134388) (lf 9003074047650059616292) (lf 31339370061833)) (node (lf 125358554259650) (lf 1135023662652096536) (lf 125358554259650) (lf 125358554259650)) (node (lf 1153045214564843680) (lf 1004400582565707784) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 936828446616682632) (lf 3342661) (lf 6567779557548658819084) (lf 936828446616682632)) (node (lf 1071961176664260750) (lf 123156241842252) (lf 936857579513495600) (lf 1071961176664260750)) (node (lf 100344237589254090412032012) (lf 819747496258879528) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 909808494965243924) (lf 15906726091) (lf 15906726091))) (node (node (lf 14698127515) (lf 3441023) (lf 8707773006888699510796) (lf 14698127515)) (node (lf 101717107859607) (lf 783705503489703952) (lf 8707854102468317904964) (lf 101717107859607)) (node (lf 6241820693) (lf 9150566940944269787182) (lf 6241820693) (lf 6241820693)) (node (lf 136905641205973) (lf 122607492284464) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 4362346525) (lf 878294296783290396) (lf 747687701318516772) (lf 4362346525)) (node (lf 1548349) (lf 981877083783626776) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1008911876090331200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653533) (lf 945863680263340100) (lf 141304224653533) (lf 141304224653533)))))))
set_option maxRecDepth 524288 in
private def p36970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fd41d18bf0a98f0eec1d48cfc874f0ef41d383b91869531601d8074a8ff1b2ca3f54c3a3da15c49be54bb905220c44064d099a1252ea6f7c47708e2169a65ccdef197e100c65c54c1949227dc03489bea97f11d438586a89bbf1a6400b826687f311241fc48af91d222ba684cddf076e0e846844ddf9a2e0e946ef54bd8096121aa5dcc3f18060e7c62d54b9822a1592a5bc00f002e01d2a5ad4b129670164133455f8cd619b42af54b18dc21b74422432384460c8a6f7c40f083637baa57c2cf05b243f2a56c7d107f150ae42a942aa9572164231456388ee158aa54c6eb0e4e519aa53c2270db2098aa52c0b705dd0fee22483faa94711243e883faa94305f40e2549f8e160254157549d908e1d943f44301889a0c02a4dc4470422117a11ec2250d9208f2a4cd499224e447415c9160a24f4e6415a9126a933446489782c322754ebe16693ae99ab0bf4397c72f0e561aa25f1cbe30bb217bc66a4be3a92e175c5f14cd599aa026c5e64be397c6026c5ac549797d2026c5af518982d20594876446790ca119a8b5d497293245ac26f9188a933525ca4c84dd22d952662719497a2fe45f427a9166a92b46ec0b2909ca92742440b291aca9234ef4a4894931b120eec6c8549387420ea46d55491a77a30c460f83a31845523e224874d0ea20ff2a46c4e509c24dfaa45c031290d520e1129482a9131e1c3a785a2a90f1abc23e48fd926e23f2a42c6c90f09220e49b8882a907010c11e54818d82201c3c2488591d22212a3fc04b27b951f634a86970fb94f0e37193c2a8f71ae436c9448a8f3111c432821908c551de432821908c951d60638100a8e710bca38c85908c951be4258454a8db0854232546b8e8e16140848137064651a6082887ea8cf51244298844a88b085ca22467f90ca19faa32c7b50f762112460c1650b0a04da082c967118103fe08281df01fd08ee1128047047519fe33482190cfd481e13d8275240d4a2e91582712515518e08f856686e7110c1b954618b921754630545f8d7e4f72a2ec47300be034c24f545b86f24f0aa2cc6bf28af010c9ee5455811e1332a29c17f02f61332a28c66d27a2008c0bc81f6a89f23ac45bc97b116d066e33086750336513649d944b92de2232a24c7cd0f961aa2a23c215288b031c08140b3a4624a3413890a4815f02bc00480b284cb089c1325443811e133a9e1c2272785510698884df260d50e6223885f0786119a9c5d38b26f250e49b8538ba716138426f9184a7174e2c27c9178a87f111c233543d8f9e1924409543b82ea17faa1cc4e709be45a2292c66f01a61492a1bc08f09a150d63e985550c2150ce38386a8a86323cc4a0c9431281043e020810f004550be3e4817707bd50b622487d928571c8442254298cd2193433d54278cd611243ed8844890701242415425808e16aaa11c77d102150863ad811f065d0726063821501f5071e0e381db0391507e1a3858d021204e2a0ec3b7074a375aa0dc0f500f150663938740a82f01040a05415822601040db8140a8271f44422541190aa2032a07c7e10b161dc2a06c0a9034a06b40fb540b87d207daa04c1b101e602a2a03c1a703ed50163f1877090d721ac4aa8770a8071e9c0ae838ea80300440048076a7ff00740048482a7fb1ce43998844a7f715e40858138a7f31e9c0ae85c2a7ef228c440c94f11014fd63d987b710894fce0228482a7e31c943a053ef83be0774180883907214fb63938300a7d71f3c308414b8d7e08e20a2c14b001605129f4d3e905960b2482853e9a07e0b4483e407f811a02a203ec07f000e01f29f3c6690cfd044623a8110a7cb1b64143837f00c2099a9f1c10f028104463858095099d043e088810f03ed4f8623886c3090514963988524a7bf11c428984830d1a133a17fc44d05fd4eae11593aa915b19bc292487390e622b2480c96712014f76112823a921b2544486448588e212129edc4e325f124864358920918b21ac46248c38d964f52455c8ab12d2230a242c6c709094f6623886bd090512162cf848485f7113417d490588e2120a437c86f12094f5e35f86bd220922a64b388a8a7ab089411e53d3927e21ee4a8887aa7a3055c0ad8022a79f05640aa802288cb111c23253cd8f9e05fc30853cb816e0c3c07453c98e2a4f1e04f8500a78b1ae43a053c380ca099a9e0c429042211929dfc8dd12f625aa22bc43f08ad1e36038807300451e1e3c6868f0f0d4ef69dd93bd076a0e7461a53bda776377c1cd8c5aa7770ebc1cb83ad187d4ee69db911905ae4a929dbc2cb05920acc89353b5a1fa48dc162920ea76749fc91c82d122254ec616b82cb22794ebe16882b725714eb62f085df0b92320a6f6c4091bd94eae0898751065d4ea60ee81e503894e9e6348e3b0baa38c29d1c17b02fe13429a5c2270d2e0ca41345325a64a4e8c9a55141a282440c1a29162a7474e8c92f833726514c96992834d066a0d2492453a1a7420d341a49238a74b20bc413817d07f14e8e19d835124794d2e9a59325a64a0d041ab923aa64b494c19e9324a743489c1ab92e4a697492c98d834526952ef629c853b0a5a2ef29cfc05d00c207da9cec045090d4e6e0208148a3eb15b42bd91f4804f4e6c9ce8027005643929ced39b20aa00bc81e539b805200b4019903ea7330b6416782c322314e5e16182cf05aa483a9cac20d08a9) (ReplayFast.packedGroup 6 0x53faa7bc52b29ed53b6a76843aaa27244443b55118e4e0bfaa76cc3129da536aa87c73105fd53b692994ed07a5543618b8545173153dea7b80ea85df1c7c177550b8db252caa84c6d70de5541e85085812159540e35e847ea9db116c6598dd329da30c4a6d8cfb07fe540c6188cb327ce19eca61852b00de07ec31f8dcd1b7205d42a28b99013a067c075950590f62242a81d4ef173215149f354ef862633eaa6dc5eb1b9d17f63e285fca98717946e154b58fd652be4aa893aa4a7111c233524f8c2e19ea2fccdd307fe493c0de8643037619348808dcd232e1e1c6e18db90f8a494c3f5857909ce17e2a54c04728bd52960bf8dcca91b0844a1f405780aa015c0fb486d90da226aa45d07b037a508c81f548791660b82a3dc7250a4d51be0088074a8d71f144b3543b817203a2a15c03d28bd508e04f8db8a83f53bc6e7541ba08642ac162908ca81f1c9c17e540d860a0c4c6a494d71731502608f875b06614fbe22694a885f3113417c53cb8082503266ac44d19a94e5611394b4a517088ca35419b8402066a903d4d92985449e16691269183481c945402980522302684c6ad281d260e33494da9303139ca46497f89f2522a3e6c7cd285525f616a94ae92f71114a5243a7874e34224b7c22728f510fe21f946e92db11aca43496990c61d024b3c6632875258e0f093ee92b700e4a044951806a507a4a1c039283524de429942288b310fc22c42ed888a0bb2150c2210541130e23684c2926708249e546758cc219d21bac44306e9094e10f825284a3087c12842ef888a0bba174c44505d112fe23684be86ef110c1bb437188860dc21b7c44306dd0f7622083dc85e3111417842eb888a0baa11bc21d046d0c96111832491ef10fc9ca4455887e1152229c43f08a511f6235847c8a9711bc2a545fb8cc617ea2ffc6630bfd143e333850e8bf3198c2fc489991ee226247ac8f711e9239e47b88e691b323dc46c41d992860762449c9431125243e4a1890e922f250c48b48e9928624ca43ec94310f900164748004914f23a4453487591d221d2464c8e9119121b649b886c925324dc4944923926e248a48ac951122922f64a888bc916b254445a48cf92c6233a4aac96f12d924b64b7892c921725bc48548df92de237a466c96f119922ce4b788b2929325ec4a4487192f621c2495c97b125524464bd891091bb25ec46e48d192f623424a7c94f12a9240e4ad8902924f25a449348db92d2236a4a3c967128d219e4b388669237259c48d4825930220924bcc97d104925364c18824929725fc412494992f22092344c9490d11251e4a38688913b2534344489b92961a220ecc89b03b1226644e81d8912f22640ec4871912e0762002c871000921b6436800490d321a4002486790ce0012446c2010cc219d449d896f111a05cc0ce896d0f8e1fa449c897b11ba0d1c1ef55018092166c24343db88820f6a1efc44107bd0f8622083e08c03198c30045fd8cc617f2286c6670a19142e333850a8a23199c28844c188da13022a6c46f0a9947d62c191f4830f19ac0c354d585025352a69c28329a5532e22494caa957111ca5544678432119aa59c22729654e76238939ca97b11c4a5e54bf845252faa56c449295952e623b94b8a8b71b8ca2d54ff842a51d2a29c47528a5515623a9454a8c71d6ca31543788ea50daa14c213285150be220942e829708940a5544388ea510a241c47109054fce23893f2a86b19aca1a53ed889a4fb29e6c64927990bf622682fc860711341814239844a08e2294c66f0a510aa611482a8855b08a415642ab84520aaa306c66b0c1912062388480890f11c4243447f88e211fa269c47509a5133623a84cc899711d426545238cde148a290c66f0a41149e3378526871b112c1c6439188960e421c9c44b07250ff622483fc87ef11241fb43f588920fd2133c22704cd098e113826284d3089c13442af84520aba195c22b06550cbe115832e8acf11dc2b3456188ee1582130c22704c11276239849c8b8f19b42e345c58cda17122e1c66d0b850e2e225838a871f112c1c753c188924f02199c22b06650cb6115832c866308ac19842b184520ac224fc473093d126e239849a892f11cc24b449988e61262267c475099d134623a84d08acb11dc2b245bf8cda16fa2e0c66d0b811186223846088c7111c231445f888e117a33dc6690cf5185633586148c2319ac308460f8cd6183a309c66b0c254e8e23a93a28cf319a433c46778cd219da33ec6690cf9538623994e0a93f1b14a2b455f88ee157a6efc229293d1a9e3538ddea9fb1b2411d5473842251ca9fcc66d27f150861159420a807112ca0154fb808a4f629f2c22727c953e60248484a9ef02746dc54f58d761e12a79c109064651a409c54f18206017413254ef8c6236e2444c963111153b631e8db8a9d704540a454e983ea2112a73c6970f0923564b188d4a9cb084423254e39106255a9f5c7170e321aa20c3c18727d50be642282f903ed538603286e3093d537e06780cb00455376007869127b9536e325867aa9b315bc2c2858123d1535e22680c727d95356112803d29661a2c9ee54d3844a1b64a2f800704cd53460ff840502e60672a67c6b90de553361008945033a225647b8894a9971f441fb54c98db21bca2e6c5e70bbe173464054c78e461c84354496192c625821d3c3a7298e)) (q (ReplayFast.packedGroup 6 0xf829b8c3ff04164a5c6d594f70f8236e431895251ba54a5e10587c107fe10bc214950d1ba53abe3e8953c8f834a5c757954b1b9e215c10b8db926e214ac33e880b0f814dc694b8eaf2a96373c6dc8857042e03942a2867d1016192c32087411b86373437687210e4a11ecaa6847f28864dc46de5569808a1202395c2fb06021cac1574eaf97323abcaa1c53b1b713abe94b954b1b9e215c6598b99013603947578315061236ac6a48447085608646cf84412a8619f440594189d5f4a5caa58dcf19662e6404d81fd01ca0ffc6dc80af226e3abc75885411b7a02e4073887710f6244447895431b5610c422b87d1102e54f628784b5096e3734320953caa8708642338c310782550c0a78d9091ff229c47f5567916e21daab2c47b26e312dc9b855638f9212dc2ff556181821442aafc52b0ced55763ed8614a52f4a5caadd54b1b9d555e30a86130a9e1972aa5c5eb1861548e12a9490a52f548c6e98cb301ca36e4430843b0872028438a84470432119c1e08c311b22053c2219297173202bcaa19185226e0c246a48727278a1c6c14382a505f9550e0fd88610a82552c6de88770cce02e443881750bca3734aa1867aa52f36e46e9871510c2151494b87c303ce030c3999556aab3442c89182b3226d555e9e2871b05221a743ec870101fe0ff4058955580160cba94bc74128324c4439082870522352494b810305ca030c15692c2aaa70c3c05b954eaaa30104055554f88ae507c073554d81fe040403980c3120a133c9c5554b8a8236f403580b901c55526a1083fcaa8f24ac445553d8312184aa94c7eb2a4f22544bb55239b72548c29d8b98aa47039421d82171b7214ac22384670a5a36f406487c38522040a118c52b0202032411847c18a561d0439282318a5a36f20d5c2d7224505c60bb87c907c10396118817101ca373c67d83ff1b7206ac659842f1b5608341889522835708c40b88855035603946e78cfb07fe080431987c11b562144a7b867504f2251447a88f68f8303946e78633040208c40b8885503560ffc2158d9f014205cc0cf888b1122512c46e887b127619d440a83e1052a0acc14b8d490e4e0bfc05a80c701ce2e620b8c23101ca373c0b88dab041a374c67d83ff1b7218c418894f68a0305dc2ff4233864e0e2a118c0e51b9e14e46dc41719ba6549c0b8842901ca373c1ff8d9f0f8e36e4a9494b482e32a4c54b83ff01ca373c6e995271966218c0d58cfb046608c46dc816f9092080431a867512762554485944b127224440508715296a140c0cf81a30a021fbc40e87c30f8a1f040e9816f02e216343b789531202251c43384c309221442a9dc05904c9549e6dc88632a7954366cf87c71b7252d642486310e2a493ea5a867481d7072c1f040e599f60ffc43081ab2a7603940758dab249e54345cc806d2a9154366d58cfb2a8e493e43086690a8a1504a868db9173236f40368209017203a443b887b116e2444478845308ae0e7c13788171b2225ec28785110896352425b848b0e4e37346e487cf0f4e2112075c67f01ca10bc659842b1b3e05cc10c953b10c233ec1ff85451b722e64050831303fa01b407588792896493c0cf40e590c2374c072953f2a4e10eaaa4cc3107a601f41db90beaa8f2184a0655458db20992a93cdd301ca19fa3f6c6c308fd0396a9d8cfb07fe15142a08b991b7a01b405c80e51b56212ca8682092a4d039667d953b1b7215145cc85411b7a02e4aa28cb3042601b443084291b3e1c5404f83130f8e039443c89550cf60ffc30b81bd037619343f690e90b0a370aaa2c06d07fe18f40fe809d01c621e4a25890b033e05b40ba81731b9a367c3ed87152792140c25a847b0c26550e31f8dc2aa83084c327867caa7754ec6dc553f84264f9aa9dc52b10c254eaa9ec52b2a7714ec2968b991b7a1c9406493c52a12149aa9cc6c5047154de0bf8612aa6b01b407455338dc61272a98c1e701f954be0c487db0c2554b61f0829505fd54ae9e6854f1b9217546185529840e30c20d5c1ab1b71549e22b80e9283f21f447941ab87fe06aca0f842f1b5633ec188951d1b9e549610685392a4753dc2ee85d10c36370c6e48dcd2a4319b42a793ccaa3f031c17f551d8c9e501aa8dc85108ad546601e93dcaa2f250445f5515818e5442a7bc85108ae50c6a188674a83f30c4a0f94daa9df05cc0cf54ed89d644c2a61c19f28eb513433a541f996606ac67d83ff186251d4a618b99062601a430b81fb29da08646d5941f11e621f4a7b8676a9db260c6e186391b71530e30b948b842e19eaa3acc31291601f45cc8cfb00de06aca3a94ef215151d66188cb30c9605146e1812b28e9522e10b81ab2916151433e548b8c96530a443d44b110d51d65cc8cb31b720274057831321d1507e1db831708a5503610b93e6835706ac6e9941f0356185ca769407842619ea2fcc05700f106aea768c310356084ca6d41ab9862536c67d8c3129da374c1ff94071b560f4c42583b7040a10fc47988ed11d225542fc9459186233ec1db806f281a3e0484e81ab00f9503618b830b2a1a2e64a3a8d48a80f53b42238cfb186201bca1f83cf280e06ac5cc807d291642a4a3f864d2142370c23d8db8835719a4a7685450cfa06f40d5864d01fe015c6e18db900f611ec01e803f2455501e2238669062650341828b9906fe35242a280c7280e) (q (ReplayFast.packedGroup 6 0xeb422a446788960f0423355c7ab8e2f4c2978bbeab8f14f42988e48ab8b11240be81f6ab87190c33e55c1904e1f543ec93c50d512a561568729152956fe39880d30a4d56f615e8f1eaa9748a489782bd2539054e0a9954aab77100c0b8c29702e1546e14b84030f9205dca8d83e12b73237c47655b7811a56d638082aca89f513c17655b3855a02440468100ab630834a8d48b191ba0f82280c7c90a010b7614b840305ba22c445a88b711e20bb440b8456ab5f05f4a5655ad8626026c87e55ab82e61f2430f83e12942067aad4c0b903fa14dc3e093d301cd2226067825d060105ae01c80a881b7153c2e140d982e611040fe80db0332036406e8897111205aa06dc88f1116222443880db02d5569e3608784aadf1cc4ab755a590ca19eaad1c709055d56860e883e0ab3f04a40fd819cab3b1f143f5559b868a42b266cd59b19b218f471d559b8c6a18c46655599807601daacbc915127d565618d942eab27044c195559182ba1712ac7d4af0fd1563605c80b71add493e424924e84af0c0412b825d079d562ea6f8300ab1320c4308557b88ee11d4307556f81a60c02aa5c79506e5550e2928ddf02dd54a60098140a3f31dac09891f89233226448c4183830607daa87c8650cf953de30994a583ce22b27c9c3c1287e20a44158f92a947549c0cf54a191262392a20c1730f8e54a40cf488782d6221c0d1488d8c6a22329a3c1e70c253e4e12a830103da0e426e7c54f27f12e661208399250d05be069950e816b552c6e78861016a14ac0b7940d1731374e10986789b571124abd4d9f807617e26a4c1e7020533ee01f8480952b1c2c45647558dbe12720b7d54301690396a25819e816b039405a875502de083c54a94411b560c4467d83071a92031c9f6810304aa0a141409491268e0b1c92641c582fe190c0e24a99841a53da54ac75502de083c05a80e515322a547c98f9125d651046d5841d0806374c6cf817d0fa20fe4a5194a1014a029ca5282ad018e040c0fb8057022e008aa50c7d102fa0fe410780ff294206fc328803b2ab7044c0a3544181ca50f43aa4db9a8824bda0b7c75502de02d4aa58dcf042e215c9f34cb38d9208e254bd45f04720024549c68d055905be6598755016a039454b8a931ba636e4aad80a1084e1c548ae9367287a36ac18383111a9233ec063872705fe023438080b10e36009403986ab288a05bc6e7555b8eaa02d407292eb083e50f46d55541807a54ae36293d4aa4b24b449d551d88ae067ca11c89311e54a5e05c80e68eab2e6405a80e515322a5494b8dab062a3e4c7c892eb083610742018cb31ba6367c0be87d1294652b4a11808d294a0ab43938855283221143aa86d527d55296346870129064c4416a9230a84702d418a9423226d51c642b9540a8db21849f340b5aade02d2a1ec86328d94bb642b951ca52f556c07294769d67029ca28423182e608c20bdc17902f6008a757c18103ed08c620982309b870854a384dbd925a244a05ac0b517323abc07295772a4902d65cc94a51d5e02d410988610a8236e46de809f0172039c43c890b1b8619ea6e6c84b083a54f26e1c6170c86193c6e68dd3096e4f226c8d1392262137489a4c319222143a05acb99294a3abc0728a99152a373cabb8dab10a256246188db91b223acc6e98855252e113405a862b0c36370c6e6866b279a05fc3e7943d0c26155438b944327d6034ca5893ec816b113442a80e52aee36ac42894a515322a547cc92ed0cea100c49f8d9f10f605f43e894ad01ce204c40880b50ea24fb4a5893eaa52f21540728d492aa6100c6cf817d0fa2528c409808d0e2e0ab2759c631083a4bb26c8cb9918620394abb8dab10a2529430b81a90cea53dc49f8403083a21ec6cf8dd301ce4a5c22487d1295a2154a5180b50172352404693ed1b7a1c9c056866f108a002c1c38755065d30c607295771b562144a528eb31d6244bc61884031ba6367c42a817d0fa252b418c8db92a56185c33a893d127e235443d80e7252e02d40eb8d4927da1c9c11f88450f1e0e1c1bb8d90aa5754ac89c86311ba55626a118b98ab0f0a5c94e5585850653f2ac1c4e125f556063cf8844aaff12dcabec71f0a1d55ee3ea83f92af31d544225577842255d64318464aae31c7c176552baa5644e2ab2c04727a930c620e8c3129ed54ae315861b1b8654ac6e654a581ca08241058dab28ee373a9d4d3a909ee139497a53a9a5f213849844dc98e120ac2618c0e50c2e4ea4a52862d0c3a076c6e18dcd186217546e4854f0c2220c42e154a581ca185c30e94a503893abeaad8b9901ca51dc6d585411b7a0c545cc80e528ee36ac6598db9013a3abc6cf8405015e44ba757c1fd01ca51dc6d580b9013a039c43d88f12aca374c43b89111d5e205c20d954eaacb107c4258456a52f02dc18780e68f8318d4424867484631f1c1f040e58f824a5c10780e50a5636e411881bd2aca36e429c80e58f824a5c107957101ca552cab2c6791b9d536e38082aa81cb55c43e09297041e03940de80ff020201cc06180c91862536c6de8db90c8619346e684cd1b861204ab255738592448aab8d2972adf1514aad52979732550c94b5371909655b294bd371252d55b622b87eb2ad72554476553d84120c5404f954ea6e3218461887c10bca50a46e152979732373c9b892972a4b0c546d5550d852e) (ReplayFast.packedGroup 6 0x59646f1565f8f560f347cf565d90ce227c11b53a78b5a4e9c2e985db18cd596e34a84ceacb30e841d48e00ac9708d4b258904acaf11242258f58acab176c2f68bca979b2f345af85d517a5594e2d78c82aca3199c06081d8ac9f2d341d18b50ac9b1124225832cac97112c22680070db209a2b24c83703d216542cc8610ac8f112c22696458dc6019413456438d2a004413456358dfe50dab19c6bd0905589e03b952b802202aaa71c6bd2a013d9628981109eaf016c24e46f9810e1be42604f55901606f421b4f538d8e16649ce4f518892112c08f875b06653d3e35e963c9e33150c0814edf97560c246b14eab88921134b164e7988921134a6d4cb587460e84355c13729c61dba242c1b7086108d67a886ab1dbe32d47ab8f4f090a3c6411a828d051e3d5473c844708a2058c6114cb58d5632d42428f191ec63aac41b8449105e111ca4184310d9206f44064eab9dbe121478c82351d563d4c1468f549d573aac7a884851e3208d47b280dd051e39e27b2c4851e3208d41478f651eaa3b7c0f981e11cf203ec0b18b4a9ecb121478c828d04693d8e224844708653d4e224844b06720d4c7a94cb58892111c65a8433196a121478c87e31d563b7c22481e103d2111c7ab81bf032658cc7a7c44908963d8a65acedf090a3c64224844b1e9e3d5c65a8f6386b20cfc7a9cf651ea63d663a8832c996b121478c87e31d563b7c7a78f57032607840f481bf088e32d46574f4f8fc611240f081e9088e202cb1a4cb5890a3c643f1844903c207a47ab841b037e100c65647e38d8a520a355c4851e32011c355952b1ec51aae7a786ab1eca112c22495931ea620dc41784470e1e3d647ab880f06821f8c6d68cb5080a36827accf4f0892111c2184f4f8d56112c22495931ea6121478c8047106e20bc226844727aa1a3436282ab1ec63d3c7ac81bb101a10ca7acc70f1eca20dc224882f1eae203c1a087e307ae3682355c4851e3208f6023823c890b1aac7a98485066e0d147aa8f650f721aac7a98485066e59047aa4485890a08d41488e7900561aac7a9826b1eb2590c3d587b91eca1ad43a39627046d590e24296418896111c1e64f59ac823d642b49502ac83121411a8291096239e2b1fc6bb0f114e6e0dc939aac771d3c402878aac6b07042185633995e32b42038cb4ac5b02341545623806604dc9fb82369ec31b5c24e4f5d8e9204342a544859eaa08d413581ef089620f422394912c4612143748f611eb21adc25884a3046e39e47ae88a500b6127444185c32c5a3b7c01d8597022a051ab16d63302ce160c09b4f618d7611fc2258447292220dc41781e103d2167c3be85990b2a3b7c7b0867b0c22059c617962b985a18746194485804a00dc0198f59090a3b7ab11c44b088e3d54a488f5f905e20f43de46ab846a09ac224844b088e0cb4a1095930ea23d7c76f8f650af20d6c01986b5046e228c4a796350f560f34a488f54846b08d47a996230d55589e3b79625929e228a11ac2351e32112c223962b0d57112cb1684471b1233b422686aaaa331f7c0c68434846b58b4225844d088e5464b148f5328fe3d6411a962d0896111c7b294a91dbe58cc01a858d2c4a36243a38323118e04144418953026e1dbc1dd9626ac531124225832d06561a3c00593dcac4b588c1a38f52846b08d47b286b50d6658ea11ad6251e321adc11a8f5929f23b7ab12d62d089611342239519ac52362467686abac4a34ea11ac6ab1cf258b4225816517e208d460f46ab8d56546478c86b71eb258f601f8904ac773c64a3f8f58ac5b112c22383c92c5958e63a3876eac6f201c21956358892112c19687430ea21dbc7b256338892112c083810906563d4ab16d62d088e3d54b18d631073e0e94611563197de0e84677562f8896111c1e4562dac463d4cb168f192c523d941a394a91dbd58b6b118f530896111cb15c3372c4d58a6b118f530896111ca7e8edf0672589e1e48f54ac4b0c2c7a856238892112c196832b2b261a3c3a8800b1dbe4f747b2835b1e315886225844d00b20982b0fc54128d958762a1947aac37106421f561988821f1c4a456178452089c17e55798eb255e2b0ac7c70fd54d4e8ec935306b64932b09c09d03fa067aa45c8612915584641485c4ac1f085c2a2946cac1b4f9c0ef88acac171c3c3a0560983ca1852abec0c12af9581e4a088e90cea072c2ff558f8c3a1f1442482010f821094ac7560583121f6c308560390a61df43de560190ba1ef2affc64d2bfb2174a03541fa83e1162a87c2192a1d57ee424861d0ce94e2630d84b70a5e4e2294bc20b0a6e4a5aafcc2152be30f1caf855f786021cac41593c0abeb18d40cf55f391aa23824bcc8df12f152bea5787eeabe3217ca1f544188265102af7d3d10b89043e0468229021d476e861816523b556ae10095aaabdb0ea40a7879306e957aeaf5912d05964402af5c2d705a2489aaf4d15505924942af3d5e3191657962eb8c80abc717642f78e5aabc317a42ee8c7cabbf17ac2f48be8a71b17ac9c655dd8bd6576e2e88bfcabb305742e34beb8c3a2faaaebc7c5249d4e362f485d119054dd68b5898126ea13e49c6411d8bda4e9a08cc11d023207da66bc6310c66186c66b55d585a249eaae9c54f0b7d57460508bd6ab9f001c00880b0ab9b0a1c37955c9840a5722ae5c2130c9a19e2ae4c4191096)))) (q (q (ReplayFast.packedGroup 6 0x9046a98299053621b2769c747021222944518883129e04dc2f7876e9d2f0acc772429d853a09226eac34506863c52043c449088e3a5c04382bf0866201c7884087810e08d422682bf1da60d0c0848d4d1a8a092635b803708d6087c12082492cb93536224844b089a375414b8d4c9da7112422396371f713a5e74b8ea7057e4082767c0f52c4d3a9e22484472c6d3a5e15f88671ae70acc7cd4d09807202c2433c8071ae50ac608682b08aef112422381bd101210d2158c7490a990a7e2cb85a905623e8c7eb8ef11d7a00dc35b834302121d0c452888311fa0a7c7f5857712da04e426f818d1fba023c058803909623a122bbc5831de10a7e01b86b71f463bc41a18743113e11acb238f71053e15dc2c4858d1fc23f946848fec900b2014360878a853f08d410f8449089611346c58d991a8a0c8414f4743846a08dc1368f848563165c3a18d96810308d410f8449089a0202125c235043e112422684470642101469f80818496092444e88670dea02041584d9785760b547568e791da51d0e2cb85a90e86365a6faceab1ee5365e2d48fa7067a08d4224844d1b2e3dcc1eb96771a79365eb2382d5200d35ce3608d4b8dfe1c6a693c235046e09b415d8eab1ed120de1728ee48e8711243a18d271dd20cf46cc83d7106d349e224844706aa36642018da48e871d0c2c18ee88e871d0c2c188369a131b04b1d48379d563b8a3a1c33d07ae112423d8d968b2f16a479785970e863c9c79188371e560d047a58cb58896111c4a3c7b9079920de22487431e5616a47918ea71d563c741eb8235089a251c69e4459909e11623a1c5a91e463cbc7538449088e1d0c2428eda8e873a9c3a18109196a255c6848f4b0e8e0d1c41b4d098892111c75584331e3a201c7a382b91e3d32d601a8449088e220c47e8cb51e9610cc40488071e863d1c27a896c996b112422389511957063421848378d6600d422484470ee21f7c21b818d037a04e47a188811a1223ec7a3847d09d21cec79d45979d4e165c79187431e560cd411a83670896111c6c484511e3d1d0e22484470af63d0c0de84308d5f112422584471b0e36242028caa8b2f3c8c11a83671d4e112c3578edb106e362c79186af1d4e3b6c41b8743072a20bc225883d088e165c3de94908b2f08d41b385971e7e1d240868323118e248c421c5d90a9520de2248447066a12147954743846a0d9c2258c1e8d5f3c8c75386af046a0d9c78f8167089611342238c3518120c3c5a646af9e4608d41b38395047e112c35780f51e3e39d4149827302c62fc2342c2510d0a0c8a357cf1f108220bc3a08f23067208d41b3844b089a591c78e82e51a7516a669386af1d4e3d44224844b089a111c1959593065a006434e875105623c743a184331e7e3cbc76d8577106e1124421882f089a111c21881bd279a3d0c2d4880d2c6a3cdc2fa8df5052e35ca3a1c4490d3a11341588f1d1e963cfc7978edb0aee08d479583590e86251e1728f1e8e87112422684471a8a34f469f85a9080e10146a5865119311abe224844b2cae0cb434786af29063b5a357c44908960cac196868f0d3a113400c82b10e86041c4a386af046a3a5c76794831d823ab475882e50b1a00d41a9844b089a111c69d8cb51a7d3b3ea418ea09d2f1124225832d0d1e58a4a41828d1d7139be4418eec8d5f349c35786b30d5a3cbc76087e3200d1abe6938449089659fc3578f591e963b5c3f190389a4f0c6469386b70d6a599a693cd271d2e39bcb4289471a4e3a5c7508f511d9e00dc78082352ccb09b4758564d802202b2b13c0392c4d3f4e0058f05803202aa74bc44908960cac744c00b003202b2693d685006e251c7a882351a4e0e541378e971e0a595c78a8e890aea1d1411b88a3129e3f4a74bc2351a4e09bcb428037069e08dc451894f1d2e5a1cb26869d0ea259947ce82b31ef55a1e2c6964d0e863f4e3b787ab2ce53a6e405871a9d2f08d401b826f069e08dc45288831ea23b3c08585771dd9349eb428037128e3d44b458d271d9e3a847808e6facae3b5a693c0371ea239bc6938e9b1e0212c474b4e9bacae12c474d4d279cde00dc7a88449089603d46938fcd1e023d647e94d279ea2595c0f7882f03c220f414885c30b4e4f9c6934f0186b65a1c11b4d278b06349c69485d517f539be2588e6f01ea12b4780568b846a09b4135844b088e0f247c05685928e3d4418c82351ffa3bd401996852cfe5a1c11b968984da3e22b43c7450af2042c44f88a51146246c441894f0a9604dc2ed876ead0b0d6cb3354058af21d14a0256838ede5a062ed854aacff0c64b3349478892112cac9429f84960a7c4a3567d846e09b41378f80acf70e8c1dd8c08accb11242269664acf33dccb3bc2e51f11591e224844d0e025992a8dc5f509814e9e16582bf1ed13bb60b381369d1f0c1ca8d4e8986a20d6c7764235846a4e9c7478e889fe306dc0584e8988961134a5382892c8e3fc42558e88aceb1eac3b74e8f88961134a5382892c8e12c42518e8eace7112c2239490ace3001c9ea566f8d2a1c6ab21c4490896113415596430551225e46a8896acdb06ec0a1566b8dfe510ab18c6c1100a1e0a676d63119d959a634e8784accf1124225900d1eb23e9ab32c08d0561598e224844d0e160254158564b889a0aa29d3c6bd2c9504769d38e2f023a318ab30cc692cb3) (ReplayFast.packedGroup 6 0x92e16280250d5a092c34e803f0096002c16b906920da0a7c838425184a200fc37f870b12a30b5c4a3c2bd212d0946025803f0e161bfc12846878b5a16bc34348fd91fa0d141a3905491fb416c1ad906c84a3094483e4687893a41d22bbc03f009641fc2bb82d721c515de01f868721b6012c83f95030ad2002437f84d10be615dc48d82b121760b4c47e4577aa06002401f804b20fe0124832810b0d7a00944a8887f0ad204e40ca85768d0f00fc0249065009641fca8185690d7a00944a390e3184213042bbc57721c11306042810b032a13942fa813910fe240448d84c10d0e1532610c009007e012c83f804920ca25461a190bb06aa23f647e90c8928f00fc02582d720fd23f616b82bd21c64264380874891571b5c24d48a9893241d244fc34720da0a6c19848678a0a141c421c49b20e920de1ea83e320da0d1c192474987c60aba3a1c80b0d09064e1ac819327f51ac63e7860c8d5f17d471246858e021c6a2bbc2bd0aee1c0484c46818dfe133a2bbc2d30e36202c864443d8e1613421ebc6530cba0c860bf8614853f0f8c198429da7f20cba0cbc0850dee065a14dc3e304a30b14834424b86b250140c9895711064fea124c37904cd09163e8880e832f139c25f419186f20cba0c7c7a72bb10496346868b0a26126c00884ce8177006405840878dca1aa2040c5970b520204043824501760a6c0c78125067a0d0c7784125831e1adc01b8569024a3bc43a18109114a220c09c818d096212b47428ecf1fbd04960c786b7006e15a411a844b088e349c4528883024a0d9c0c881090272251c3584191846a1124226829c831f1adc01b8ee91f460d5469388a5110615a40f78449107a111c0c781971f6616447d785c3021606446cd81c38bb204da0c8c413080a36b4325877d1b5217a405a418f8896111c42189471f3d049622481e103d2112c223818e81771adc01b844903c207a4225844706420a6c05d8fa31f76349c45288a31106253c092818f8d5e361c6c481c30ca2101c6c94125824a3e8c7748569088e063c0cb8413080a3ecc3b98dad0c9617a46d4418f9f463ba42b481e103d2111c09d818f195e070c32685eb1b51063e2258447080e063a092cfa31dd215a422481e103d2111c6ca8191024a04ec65681c30c9a17ac6ce41259dd211240928c208323112c2238139026e107c0c7c3a12cbe1dca05dc6b7006e11ac2b48235089210f4226844704a23c547f68e6d0212349c44f88a5114e220c47e813908fa06340cb8191031e1abc81a83690496365469e841f0492368405d864b113236744a2853910a219d2125c18d0d5e0f5c1258f7a84a308d4224844d04a23bc414eceab1dc60f5c41b8d3c84a31d1c35b8037046a112c223810904a21d0c44f88a3020a253c191876f06ce1eac1e68fbe84a304243a386b7006e0944693429b9b2e3af2128c89f114a228c0828883129e0c944a884130ee1091604380810ad2165c2d4825105360a7475a8ea1048a3b5a14ec29b0ad20c843a488a3129e229444186b7006e112422584470d0a10c4219818d0fbe04e40848fbb1f3e52443d5877285371adc01b8449088e0a6c755829d2c6e0a7a14ec6b7006e15a43a488a511fa11f434085771e160a7426e88671df91a0601b8749114a220c22484470d023e7c65588438ad2059c09d47498d6e00dcb3e82348d03042401b8569046a227c4528105110604e409b86b106ce1a0419146b1831a12c42568e811d9e3f2a340c749105e078422586810b2219ec2f58d8e8d03059c7e6429b8ad208d475a8ea11d7204241a1826f046e39bc45242518b2e021c35b8037010215a42d486811d6a3a840848343048a3b5c12893f7053509163a38343021208d4b3282448d03165c04086811d4e16ac22484471ea91a167558e971dc51a063408eab1ae63de2340ceab274d0c866ea8ee906b63eea14fc29f1e220d0c7dc429f853e0afc771429f86860afc7b5429d9e1613d4788429b8892112c223823704d610cc3be83ca84a315a4224844b088e04e40c6829a810f02042b485970b523e9c7608ef5010e3aac7b98251057e401a14dc4350efa0f32128c109068608d4753900d0e8e5a2412240879f4e08d477a808706ce3f0c1a180331fae094469386b1200e591c15d8f7284a33f5c7d38ef502120d0c01985690896111c44f88a51146246c441894f027204dc0cb900104a240341e686b50e8e59d2128c1090ad216447fe87491085021e11a968900660d0c084823505360942040c597053e02040434251853a227c11b86830d020c8c4558250853b22a4082868485373aacb3c40879d8216a47d38ef5068611340438d451d563dccb3b8234848b00cc35a829b046d021e77a85850afe40342bb900081030a7c2cb85a9010e3a842c185a91d6a0a74756810906861adc01b846b046a1124225844d1b1636646a28321048208dc44f88a70101090e10f8243048a21b214ec1090686160c11a8449089611346c58d99053a3512043c0870af6021c2c18f0b0aee160478a429983fe5472043ceab010e3b8c7558f6b06860a6214dc449088e22944518883129e04e4a8c8770853311342238da51a8a0c1c7b440878532021c7748fbb06b63df411a844d05ca351214cc0871d2e375414c808705663e7214cc1090d6e00dc2358235043e112422687471da608dc6a68243048a)) (q (ReplayFast.packedGroup 6 0x38725d6c53f0a662eb2767c0b90a6e143272bcecf1cae17946464ecf8bba17ac63f4ebd841e03140fb4eb99d720d0c1ad93429d7347cc1a291d29d6b3ad41a2834323dd3ad68e7835b26693ab69b7834526553a9e147942a9d4308d4138826d1cf53a5e0f581e91d0b55e41984e6f8cde03240fb49ed93d627b43544e6d83fe08241028b449cc71eacaf195e49c6708341028c8a9bab080c1038bd29b434eb464593ad0b9e396a1b0c31b06c1367638580950c9213426cdc7290d51365e41988ac9b2b0864ad24d93811a0aba6c8c82b106620320c1c66b0305362e10b85450201361e10884629ae705b40f3952c9aa705d46a6c201033d34f61d183a11915349e1ad83471e4932be3a88784995b32b479283551f4932b61a1833f1e5932ae3638599090d227e336866f113d3086363939c97d7001c2434be5836e55424a8c10b0ae23bb2493c5790edd248e1fe84329243589411b491f806604da48ec1b90ca9246e34e868f0e35246604682ac8d5f1abc19b83491f491abe7e0833d1f4115ce2b984dd0d5d240e1bc832c91f71b0c9f946cb8d96520a464c61b1cc512462c88490918f044c0a048c38d9652f2457c80b0cb1195e0dd86690cd6167432b48a98e020aba247c593091d227e78d94e11e6920163a8859d10092276404878a88db246428742b188da0ac408688689137016403d487f8cda19bc7b394e1203117d61648f98856317d4158486f900e1a12435c0f50a8d21a6490886890cf03ec2a3484388ca0f4a41bc1bd101d1d9e336866f053d1d2643588fa8e871a2cb3746f78d86540237ac7df0f09195e40486568d9b1d4419846ad8ba230ba344c04b11851a1e40b86748c131b24a4145f38cda19ac2464577991a30bc3b28c8a849b09342bb8c850c6a32222bbc61f0c5232322b0d43f2779157e06095708a9b19b43358e2d0c3a38ca261c0c10e3e513a260c7c912f2565225fd56b0fd1123e336866b091d12463a7855e891f04542b0448d88ee518a1bdc35b046d0c8e362956485431bfc265429f80b6126214dc84b0f8a55b2128d3a91b21093e0329532849b2f945f58be683872154a09419382121d1c1a3813728d20c92099c1db2a610266099803f0096012482a85772a0602640c9835320de0d6483888fd1cea39dc35e800b001215242d281c320ee133c26886090c8e181c322824d05361c6c83e424d865610d41be837b08b611740fb851d1089070e01f804b009241540c9835320de0d6483888fd02161d1435e80250016001c23780850386249448f89211192240c74d907d0d5a1bdc0cb824d043e0884833906906f220dc195424d8a0a001412786888387012c01f804920aa064c1ac907102161d1435e800b053e1a5c44f8e9b20f9064e025803f0092415408587450ad20024003819320fa070c491886f0a9a152c2f985ad09a241dc0cb85af0a0a22a20e1c04b007e064c83e86ad0092415408587450ad200944ab876f049a070a127c6cd0922210a126c925110a17bc09b4193809600fc0249055021639d473b87450ad21af40228025001a0024238819320ee133c26885f30a9a249444293fb026e065483d863f0c0e059c392906f20d61cec9fe94650daa41e407f86a901be1e7c123d6551799064e025803f0092415408587450ad20094260907b048e41c40c9887f1236070a123c6bd1d35070e2a5829f0b5e1b5c83a413385ae093401281330aee540c2b4824705a60d6c04c87450d7a00fc00481c30d6a255c3b887df0e3625443a490c683871d142b488831246070a126c025026615dc35a95030ad2091c1ad80990e8a1af401f804900120b5c15e824d0ede254c4ab891b1106070e0e1854a849b1ad42b482d306b61d142a485a50496231c4ab87710fbe093438d832512a20f54157424da15e42e43a1908e8497220c4919681026d091e01f80490592416210ec6f30e4a5192099c0990012012401f810b021a416c16982bd20be1d2482b4099807e012c0248099021604ca04cc03f0096012404c8133a0aa0b5c83182bd0e02415a04cd5030aee094434a86f50e8a15a435e803f00960094003846f0132088c1a3813320ee021414f8925123e248448d8885119200144818953026e0c8c0b3906f043a1ab483e873b20f2136c43384be843b1a5437a86890ede093c3d595cd20cd04ce16b803f057a0b24855803f0e02423204cc03f049604cc169821d0132431c15e87012125087609986b5009600fc125821d0dea1d142b4846f124a22742a5848f000e1a542d6849d007e435438082bd2129026601281330d6a15a41ad804b007e092c10e86f50e8a11bc44288a727f604dc11b8195057a0b2404c8005048e1a244a789212d05091e13586950d7a00fc003824702ce093424687010542437a246d08f04924202150c7432155093686090910e86430a099c04b007e092c10e82510d2a1bd43a28569004a002c003846f20fa41dc8368701010a41a414f8925123a247c4918885115e00144938903032641c4610907b0d0e04cc44d824d20de0d4c776424d8d3a1bd4198832f07aa0de4150824d20cd04ce40586fd1cea39dc34e8569091a17cc099816720de0cbc1be93fc826704dc0998767031a17c43388658891b1a5437a84c30a0a126c246907498430214272951a853f15a401f804b000e1a1c2a5421d843a088483e870120d1) (q (ReplayFast.packedGroup 6 0x6846a68b7d096a2d6c098816d16c2184c3228b5699b71e4c2604977908e1d9431e87150fde25864b889610f6123661da8d671a9e355466d814f1e0223646c187150f8e25dc423969299bb027c04d8c9c99b7353c18d8d5499231c5431e81a12a4e1fba5c6c12919b52df642684230e2a1d9431887ee96e3544c0714b6f8e4e2dbc5b5cb7d16d60c441828b8096d72df45b5830716e12df61898315061233725b7c07d0e4e1a344158b6d16de0c4c1178305169201bc5c18b7d278251cc1558b8d0e2a1ae4a98909728b20adc8284b7d97062d940578129014240fca54903c96df1c94393868d105632445b58b7519ca4f04a3982ab16de2df414b8b730a5a1c5435c8737258554760ae839299cb1c9c6488b6b0e4a2dd40608b4716da01f438e8b63084204a40fd80af16e614b40508ce528ee54745be8715295e413c39a9050aa3b2dac346871908560aac5b793b7052e54aca5490e6a95f0284296863d0e2a068c445889112222434288914b894a140a672c72716da1c942a3915d0d761ccc35f914b2afd32463938b6d0e4a20cc38e830917da3384101806b0a6a02e4a8e8c912aee51cc2f58ce719be027c07188771222143c25a84b7295e3392a8ec0b9040620cc38e8421013604a4071887710f22444a25850f0346066425a861702da05d43098ce4a95f190cb284cdb884a58a25b6cb6d06260c145bf4b6d96da0c2466d4b7d99d60c245be51838c6602748c151ef8c6a1f0421294ae8e5747bc39544c188861302a66d4cd0ce9488e91182b722253ae675c9275233e0d1c92248fd91fa547288dd69722020acc88d569785920adc9095695856e4412a5ed4bd03ed5a4e3b287e692f325e41ee569182ae1592b47cc590bde3842b40c5eb2d015a360f28392ad17053c78054ef8402103ca7755e190a250c447b4eb59d6a5782b1dc14d2c755a263208612ad0f04a40d056858bd63582b41d2b703ed5a062f48c5a88fb00dc23e43ef87de07da31bc6370fdd59fe08d81f6acfb128c869567982ba0e42b3bc4a522e959d601b8236acdf20cc4159667885a204a9e9d3d301c559960ee93e6acbf46941a291a8acbb046ca5e565583fe107c21f536d82ea528cace50d5a176435425190cea17712c4255936ca0cb12c49ac48fd845a23f48328343217551d6a3a8d52aca3546430941a18342072c0d156478a564f9a8a5c2cb276e0b24b2383e3231a0d148a556478d1e1a3416593b705920abc8c68019068a0cc48a5563b89121712b1bc96b0fcd58a631a87c1289a068a446c8491119589e24d80cf05f55896ab580650e623b4ab10c2b9242558760c0878cab2300e4ac8803905620bea5c7d61d171e2d2c1ce8b4c971f0ea41da8b8eac3b2e7405a839b16bd57d60308266a0cf09fc1399066aaa7175c2f18c76aa5754acaa955e5868e4642af0d26f233a0d1c9205571aae2499aaecd219057249b29d3c08b274d575ea048392ab83570493355c3a4ce44442709270ab830b4488255a585a249b2acbc0392685564606580acaaff49cc168910a85170a2ca1555718572485a839d571096612b48395571a4ca12c483c556d83120ff2ab5c06504c94e560309394aac74254a0380aeaaa7488415b9110aa9f49cca8d82d11b26442a8f7c0cb23dd54ce48c9531a0fa54b615c9068aa570b4415c90faaa3b23f483f551ba4e60ae490d50af906620ac85752b783ce4adc17d5519831205fc21c54bd87ca0cc2a34c5eb2bc1223e467888ea8c712dc8bf544f8bda02d2731ce631ca90d8e096876906c5504e15694058012004403d53fba7ca07da9fbc1a7279b001ca9553ad868e48029d4c1bd1b294e9e0d380a89e0b0104782539d800e4d0a9cac37f04cd49869309073094641d2930c4ab096249829a1c08b034e02c2995c06511554ade1f480930e554a2e1f482aea3f306ec0a251ef811a0bea870c42b0661437ea1f90db842202ba85cc1ed01f542be325880ca1330854a1f4f05836e3c140a05095837a02ba848c1190acd145628a8110a11f016c4555081896241c283bc4b124cd417e06382faa073031c81ac20f02054086810926309ce4412810c4f909be4422158c08d0159021604282b0a01b076c0f380faa00341f47fec0f51fdb00e40564fe580b6126a7f0cfe1059e0b348884fe1a2060b4492e4c939a32109c6494fdf818e3f7610780fa9f9b457416893669f973f2c16782b525853f2e9b382b9256d0ac611182b085bb0c1c16e4fc39066570212bc0cf04ad3eee104954e9f731874aeb4fb3840257d27d7c2092aa53e9e31d91f8911b10344464fa3ac424e5279dc34725153a5e1848f3a9b43046c74b45cd8b9a36826a9c61f1aa5070e22481c29f3f1114b284f7b818255fa7bcc1772ac53dc6431943e9ed7084cae141c5842607123e0c2010f8125fe42b898288d711ac4bf48f790a223da7acc0c92c393d5633593cc9e972a142998a8e9e870b1c15992b69e7f0c1c1828a349e770c144c84f3782fa0ff2791c00d001e531a78ec60309a13c5639582a89e231e9cac84f0b8da61b544224eed8c8e3bb2780c79306e53bf635f82929deb023404482fe9de319d4acb85109ddb153c774c17f0c211d7641c88330eba531a771c06309313b6e0f281dd03813b5e148807c9da71b6c24d4e1d908220e4336815b0b8a2ece02f81f6975b2ef45d68bb30a6a) (ReplayFast.packedGroup 6 0x5b3e1008675127a24ec46a944b06ea07446a6551b8c8e546a551c9dd07522a8a4cec99d0752262ab66c5ed13155b2e1e7943ead9333a42e35209900e1e2a844d08904f64822b62ceb911fa12a475a56c183fe105c22a542f844e089414950afa15e1cd433b51a985ca46a23aec1dd0b85180625b81770f9250bc300854906321d72b5fc19d033213c4272957cad7715647aa5457a8ae4f7401e80fe84cb0e3c1c6815904c95ad60c282acad5f07b4081569783da0402b48c5510b852f76ab0848917b958de0ed84648c7718ecb6055df906620ac328877910195746113822b071956ae3828918aae30f0484c4d9b8e5a366aaa3c00f003a02c2a8dc5551dd143e6098809d21f153c62a894758b8616fc0ad849aa0bf11dc23985be9f270c641fc4dbd82ba0e4c67493f89a5b520c07f4ce9845611dc3ad86a892c70f047c9825512c5337e01c807a99b7018c1c94c578452089c82f4c1790121e1a5eec5510b7d25e6b5d951a92bf5a4c1848d60919734fc1848b9081ab03540fb435f86361e4c1af895f119607445ee495f86be232c46688dd12be0f7c40a87b092c3583c6c047e78f8e25843f3490f863625e2281c7150a5a18f405087ef12ea245c48795610946140a5ffc7c72c321c54b1b4bdd91a23c025b7cb6f06260c145c54b6f99d20c245bd48d98ed21d9469640e58e4a1c9c419882b19be1ae446c94f12d2e1e04407880d07fe185c322865116de5ac4b578bff060e31446278bdd18ae3dec10080e497ff30346078bd9182e214410680a128e92dbe46c94f10d7220cc4158781101a191430b880f2d2e337c39287270e3a10ac5b78c711832319c6428c49018212dc2968f791b7a143a5b7c8d90d7220cc41594f10f02203c2158b6f042a426440686510c8a185c1ff8cdf0e4a1c9c345871d107219849c79547088a0c145ff95f90782336c9c685e92bbe38742e28c73190e08040ba814d018212dc2364cdb8cc231a461b8c25188a31944268cda97ff2fdc5eb8bf317fe574414b95aaaa8f30446078bd9182e302c05081751ef2551c6a654f196de583c66f87272ae25ac4a7883070bba314aa78c72719be55c4a7896b0aae32dbc66f87272ae231ec60c8305180257e4aecc5e3191555c65b78cdf0e4e53c418295712bf251a2ab8c5dd17f553c62ee8c1291b3337c46c8727183a0c143768c04a97b17a46464cdf8dda337a072c0a102ea03944895169875a02d26b2c5c52d2216fa6a0c0910559337e6b287191a822dbc39287270d1a337c18383051a1e52f42a296971a1a344435e86bf2d89337e6b287191a822dbc39287270d1a52f42a296972d6a5afc35e86bf08f645a466f852d0622356aa5ec7271a825a126b2cd4111b21c9c3768ceb99d60c1c1828d1899d735941888cea9a832dbcb0786eb0e6e35045b7943d042a1c94393868f0d1655c437694f1297a0c14aee95e2abaf3de46de8f7aaae323642f585ef1cc9553e30a81e50b8d469612091a4aa6717942f585ef1ca935065b7960f1a8152f610a882b213220e421583cf02ba52f4aeb85c69a831afc37687330d7a2dbca1e88d90e4a1c9c346954f2d9610ac66f8d41055608bcab8806f094254cc84795d8aa9f1a343938b6f287a1ccc35f87372d9210acaa756bb85965aeab64c72711b25b22b65cd710a66360ab64c5eb1b055b1e2f68d84ad8b14b423d9168a57b04b40958c9891b32dbcb0788d8a4cb1d8c3b28c28a2d3499415982c922d24af2b61c7c502ea5b063f49527aa4e06728b4c91922d15afe6ae831119c535166a28d772d7b1dac05a56bba5860acc93956b99ad214b46b74cdf99c214b466f4d419a8614b46a04d458eca1d8c6a256afad5e0c1c628852f189d5abe608852f181d236637586ed11b14e3e29c853318bd236646c8727271e5a7e600830518314e3e46c87370e4a1c9c35d87330d7e5a7c1828c0317f214cc9c7876517dd5a7e6088c1b0a664e3c3b28c0691b31bac46c96ae99cf339c182969e99cf35841888ce6ad6f1f1c1ee443f883a0eec21f56b59ab20c4466f48d98dd62dbc39b85eb11b20c143768c918bde34d246cc7271a8e1c9c3928d6d0cce3604423882b21320e54a1e83ff042a1a2c38e88390eca359c38a8c9111b232941e093c129e2339c6aa822f0f8e1f9c4b8896b119e58641af8791063254746bc538fa71e0b2c93a56b3840e17b46b7852f296a1f1c6ab93c12d3a329aaa7c2ab2a9e0acc16592c2ad6330641838c58ad5f1c9c2f585ef1c220c1c6c056ad896e1f14b55d59d2c0e25d2b54c5e918d15a1e0509686ad4f0a5cb52c4b7258123663ef8d8111b2211c3b293c119223292b51c5ef1c755a86b508311060a3032b50cbed060e2fd2b42d6a106220c14b4256a18bd6339cb4fc3071a295a760508b8cad375a6c18883051ac55a6e67483071a2d5a661da83bb19dd52f6420883f107255ac24d83930026017ca5e553b855a024407d4e1d9fca125c24d800700be38749a180faa9e354eca784b6f8dda2dbaa99d53327d1425e15990968c6f211c3b18636aa57179c5d253b7a76e54aab4bc781215d5a4e5d495c7860e2e22a98cb49060e2d42a18c851040a18c4a1895c8aa270c2469f54af8c9254da6a7d5c71769221e05081fb0c7a52bc4434c91814204a46484ce5909a080405084210c6619d449c893b1222512c4aa957d1ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x355c0fd812902e635a405081991116237449588cf1aee1de43008d7f0c8a061a467c6391ef235fc2f08d810c82522a39ac5ef01b204b4a1e83ff0e421c9439380e51056361438d8d690e2a1cd465380b51a8a5acc6c0888f8c9a522a39ac5ef0e4e361407280d9025a35a4390871b1056426410a87230e4a028439a8d810a8a1bccad996b9051a25e239ac1fb0e6910fe296897886c71c6c21c951906520ff49db8ce92da90ca61458d2c825b0364393812d0bd62582096c43f0e4a036439380e5106620ac194888f109e08141dd85ed121e0d8c22a812d11e623ac31388e911ba29ac6b68a6d194a531c328951b0ef235f44088601085a35521b1c4151932221c6a3412d87760814427845511de233c0968887257904b648787210e4a327c6528ca1042e1514a4595b30c82132c65184b7193204b41b18145056646c2487cc9d110e359a447c329193617b46b088878c9e522a194c0e503f6221c42783bb0836115447988930bda223c3138a6b14da0ca4a6346278c96522a194c41b0e421c944198d670652359c30b86271afa061e2aa81872dc5223eb0792bc910f17b4b078d60887f1c8439280d90e4e039421f969b1b0a358c20e8887194e083c38d8d692d721c542f58d810a8a522caa681bd26cd221e6c28d63040a35a405089610e6b1c946b7852f16fd18de0ee9696887f1c8439280d90e4e039439a871b087e33ac6b58d711952083c29696c71b061514a4595b32a9a06f47e5443f8e42039438d87350e4a0364393882b108e17b44438205083a10fc47689550c6e583c4198d67194a29ac5368715298e546c6be86252b3918de20e80d90e4e583c6b38d750e2a18da443cd5b1ac2356464d82170a8a522c38a8f6b2b66132c6af84b725820ad415b9363037a45fa39ac0d90e4e17b4b0781fb1ac2360c20d843f11e6224c6b3863d06535a1c6a340d98e4e03640bc873506122d7c194947316962d144438b5d28ee10ac0578b53169e5b7cb6d80a1052e2d5c0a2813121cd221ea398b450e4a2d544198b530a5e3392194c73501b20c2407289891316531c1828b4716be1c9c0bc8329168a221c5ae925308ce0e545a68b4b0f262d84213897716a50ca65b088470e4a2d54333844510561c749e09577169e0ffc5a583290f8e0a5c5a68793121d221e06c873506122d7c5a9872516aa20cc2978ce516951cd639380d902f2039460d8b4906262fb42f48c1928ee494c23383ff072a3024603873528e610ac5ec8cdd181607f4b6d888f18251cd62338c090f26301ca3b83ff0e4a304433389cb139a531c390872310561c7441c8c1d108e1d9439a8bd92782302c5ff8c0e8e6b301c60e87651692026c0c68c1d181e1c6c0578715231a175c3a79475182905e6a988309062a303206cc72701ca210441f882b0e3a036439a85ef16de1c943908b6506122efc5ea80c1170208642338b9d016a221c5b493c12dbe2e7c38d8bb5052e0c6c38a92ab065600640098179022e0352443c467173a053c92980b5072a51dc1ff812917aa221c5da4b8181b21c9c39a85ef16ca0c245c08bd4970f4efcb0a4b8197a621246ea872510562ed46a786310e2a19d449d895517022da49e09577173e0ffcb0a4b81976a2f4c3928d4f1baa02845bfcb8d01692d9639380d90e6a17bc5c5872716ca51dc39280e514de29c4a638d850e421c8c41c871b1ad21c546a294f10bb235ea5b2c7271b021c9c6c288490e4a35bc29b82032b1a35a4318809f0cea24fc43d806b01c51cd62f7848881b31c9c07280d909122f1c5b283150e6a17b44af47359a7e295452b94c70e6a4bb464d47359ab2027c0c68421025202bc39a81451aba43bc3b490f90c72202487a473590561cd25b2cbc70e4e036424480e517022d942f6969296cb0eec102884f13262654a638b7f082a1154479889317062e1c9768b64970f04a405096870332185c313863902da2e1ca1a8b84978f1c9c06c848901ca0c2418385ed175226844d194c7105654ac39ac7790c9642ba288c735271112262448b8b062a358a244c309060e2eaa06cc72710561c7441c94730bde1c948fd8dd5016a2f1c6538b8b1ade360404d842102525634333853701b23dc423081dd0856355c22081730332222c48888710a2205440a784891af63544a0194090b8d03665c587251ade14dc333882b16de02d4a398ca70252108404d80e514de29c4a638833072a0f046a8814f01b217846ab8d7708561de440780af0e6a45725e3c0e50bde0c244de89bf298e47eca398b6908421c945df8bd30e3a20e46a785e1178e2ed4319968711162f344888bdca3f71c9c2f796db2dca0c248fd56e58bca2f1a964c0e525915a9614b87152d490ca641583c1065250fc230821108710ca6415883907820ca4a1f81dd071d338e5c2831319c534ee1d48d3aadc35b848c856e3899e1832b70c2b923414af62f38d74a3f717946bb4d45816a1c9c6c280e5105635dc6a28787025a4af48fd93c1036e5594b6f93b6a5934b2415982b724fe520c8c656df8e0a0aaa95ec145257a47ea704c5e51c115b762eb8c2a911f05cc3b4813106c2223c0cc4e558bca3952a31c09b28c543de16582c921ed518e38a9462adb7192c6ca56d9a8e62712b6bc07b00720402b6ad4430c295b4e15c9214a75f4ebca4c56d185924532af4d5eb2bd146d616582b32369) (ReplayFast.packedGroup 6 0x16148df4deb8082164ca7540bb801602ea6eac7450ee133861838ce09b5b42ac6c2d06b057e4232460c4b1118136066be8d7f896612b48504d7da14a12c497b4d7ba6220afc9514d4596ee0ca40818e6f0aed10162028d44887f10fc2eb85e91a5d324664885e90bd6300a648cc91180135de82082bf207d251e828894720f935d617a85029ae3441425291069adf4b7496f84a5213935b697d9303094a42aa6b5d57f05964614164957e9ad348c46b1c2d7226d355e97d930b09c244ea6a4cd571a91358626c84eb25e9357e94f82bf2455357691682bf2541356e38295b29aaf4e5c95282bb246d355694e82c525dd353e16093992549352694e92ef057e48a26a2c173053134f6006801b0161337641c86db28ea2e7a5f3cd3d19ba0eec61e4aa395462f9a69fd4692a66576463d4bff87460eec61b4aa397fe0eec5514d3187760e8c4e94d2da9965ad4a5640fd83ba07b407e4cef8f8e05cca9387ea99d711dc0078471004233960a085a29217242c49d4ce381b6196266ecd3d1bd52f9e5f389f699b319642d54cbf9e0207441ef4ca98c8a2032650c20b194126068b59375130213ec27b9376994f14aca9f4ca38a5e269a650c09d0c66530a64fc4b722f1326ea04818e84a7014c12941a38252068a64cd3d30ce932367f2829298e317bc5ae4bab9fa6505a10dc1b104352e465c88c7117560ed45a84c71875a0ebc5af4b91816a2e441dd8b4a973b00e403b4b9b973a593c1dd83a917352e765d58b5f07422e72626c8491de131260ed867c983b4f3424d4c159e220f32608c00d003602aa606c8331072553a605d38f18e214b46334bff95460e8c4ea4be795d60e845584bdd8bd230ba0c2c1852c392f561c78285072523264648bd4823708ac08d878c97b3213c22a4bd599b23992464ccd91c7a33644644bcd979a17642f785e51c9d2f36aa98c7d0b96320a5e3cf1116c92e7e36d8496971b077485c4b8bad46319a5c0cb6520be57ba5bfcad70a5a2b4a5bbc1dd2d5d2da62e28b65a71a579a487c5cd28d2398a0d1c4172d82508c0d148e58e06133a467c08b011207da420c841107e0bd417b9682911f338c1848b768fcf210441f96df1a82502a39acb790a662dd2391c3e5065515de02f849a8a23425c83e45038e0a0ab2260c275241a0ae48fe443f9a6a17446984363a8e61c6a096c09303ed039616592b881b30364b07812d0e4e03941b185e92d3d0d8e60d830518050396393812d01ca0d8c46785e92d610d8e60d830718b5039609680d90e4e20aca1e957107fe0394a39842b119e0d8c61f8c1b016a2fa46258c6919160284319829702e60c6ca7794a107b50d8e096882b01b255c4a1e83ff01ca10ac3939099072a51cc46785e90e4a1c7441c8c71183230f46178c6717ce3124296829702e60c6c1ed88e111ca235448b81531e025584b1d8c8081cb20ac072872701b255c4a1e83ff21320e543908725025a20cc1b189f513ee30fc60d8c73016a323ca63843f191614cc634871b0e2a13042818be92782546c62596df190e132cb5345038c621c5442482010f8202848f79629296a24ec1ad881b11660b7c17296ce898351a4645443f825a039439380d9042a0d8c3928c730e42151448795b318d21c6c21f43639056039406c9571287a0ffc392812d10661c741b188cf0a064f042888c75186627e44fd8c8d1882313433394c7109a1e4ca8d84c119111446a1e83ff105642641ca85e9108e15dc61e8c6718921e4c38a87e68a07233c39380d9025a52f4a1e83ff0e4a1c742f4884718e230642bb8be70a06319a1b1c82b01ca1c9c39088cf06c64f04b6f871b1cae1e1c0969265259251a438a8c6686c7233c32e8e570f0e04b4a34814518f62f9c7d38c2e8653076c6a441878e06510a096c1870bde1c84392812d060e03640728833065251cc4438aeb1c0e2ba470894c716ca1944a8d95df1c02132c2888e0e865317bc06c8187025a0c1c1948363111e1cd21b1c5ef025a0c1c704832981ca1c840c380d90e4e20aca1e93c12dbe0d8c38d83292aca06dc9db43298e42039438d8727030e20ac9e096df01b250f41948f230f0a4f5448285ab037a4eda194c0d90e4a061c39080e50e3620ac84c872727825b7c19485ef025a20cca8d84cb0bd639947248e3b1bf25a9472f46278b4616ac3a7878486c7039406c8721105642640c3872727825b7c1949532830f03940c387230de5061e2f78b65025a0c1c06c81870c4e1cdc1b146278c4e1cd62f58e1086c703645b281870c4e1c8c392882b1072085484c943d1c3a0a4408181ed0b8a4e34af141878bde02d43908725025a0c1c06c872701ca0d8c65f843b1c2a061c0fd8b690e6a1514700969d1c211cd6487896124b62464164915c86c71cdc06c943d087220ac84c821516ca1c8439187250e4e0394419890f2b66583c38d8363276e196414893f30206079c39a83fd19d216825b4ce070a5a38025b2c5ef119e17ac72a4b6196c214e42998dfa96c338142968dfe969f2b9c569852f15ad2d161da8cee92ef002415649619e86496c15a921a921f4f54a41807301fd233eb0780d88e6b523c3c24329a9161514a1e81bd06521c6c9db4601845208ac570956d156d061e21084271b5904b606c872701ca20cc3928721025a50f41ff85ef14e229bc6b794c70e6a51cc2158ca7016a)) (q (ReplayFast.packedGroup 6 0x240a1f3c06f00da2d2a12bc7a30b8901363939253088e19a4a3b8219291e19fc39d8d952c1e425471d94df16f651944318f0b2c3e0f9ca61898304ae585c4608291050e1bb49f681ed192e10a421582a51a420134a8085930b822f8c9308e1527d20b2c85d404d83da01342c785c1196252bc05a4d21aa0647e40264c97a4a61c9c223866928ee0864a47867f0e763654b0790951c76537c5bd94651182218c14883e72c3e530c4c18c9723f232c405a85e30bde30a2658d27f11f9325ea14864b08712dee1f595a29183111c334821924a61c9ca3b948f0cfe1cec6ca960f212a38eca6f961f0222218c1f394c31306095ca6c82af07aa10a421583e907d64fec78581ed05e61bcc35e88c10c7e32c45bd85ef1aae2fba5bdcc971a7234845bd8d2528c634ca6abc5ef0eca3012658c569196202d42f785d71aae164c2e08c2a9aaf355c01285f9004d355e6ab8d9f094637140c9914305924b3a6e2d0f7237d367e6cf819321ee47026cfd14505924b426abcd57094649040c9919c9aaf466c0c9923e996308bc9308d9f1d6a128c46cd19b068e48fa460c8d9118232c46cf8d571d6a08bc25193d724ce0b449154d57816a178c8898dc517261c541898d569963498411780b527d2178c70a9113014232c246cd2a111b2178c67a4ed78e4e4fb476b82fca9bf032c04993faa9b31a5434686f287cf53641f183e705fa0bfc7858287019e0922a6cd5791d0a240c196801905fa0df415787091089428eabc832c8abb128c851404d83da079c02694d90cb61da4a6f86a90aba0482a6ccdef0b4e537c2ab86a8a95f17bcb6e527f89563ad2888d02122211da693f8b2316861da454e527fa4fe2c843b28a88a7f74fec9f653878022032c13393eca4ff1d8cb5e518ba62a4c242739138a3031d5c3a98844a2df1e7c42287570b8d444e7158db10eca38a24c1d2530e4e08643348863088e52f43dc86bb1305438e2c787ec8ae746048c5916f0ae6461a76bc0cb055d095e889825724a6218ca5794190a821514a61938724fe129476b90e2a4ff4e0ca7d86bd231a241402582c924fd444e12b88630e1e50642a29112a98722ac36b857700ca4fb2889d47724a6086416882cb291e444c84a867aa91f0a340a553058db2099a97ec1fb03fa2d4a961c6d929420f0c133425790c652bca0c854504ae1afc35d923926323654a47864d015e4ec212bc86324a61c9c10c8669088e095c3dc94bd13071e144c1878884af218ca5794190a82494c393931925fa0a3414886f10dce48e4856825709364c149d894fb25854bf643194af2832151497e807d21594bf6a5788632832150425892fd120a001c45584ab260952f63a6874b108952be39d867ea9430a1ca64548fa8ee494c43194190a82523c60bc7b9182d523ea8192fd0962128c856908f260951a60fe84270136067a364c6c90f1550d63e883fca83f0c5c10485352a6923de1cb831b11ee56e41ee540b90b65062177c0c105dd4fbe38f824112f54f4e3cc87970d514ed610493b4a77f192c33b53b983da149a9dad41f01d14e8e429880ca06b10bca1e455b841e150c064855b02013666af292108c93202c0e04597803613422add0350a8603247ac84730e4a22b43378855110e083c04b80a5014e51cc9e2874127e61c5cb1a86d71d4e4e8c7aa86490f9e3d5c9c78eed2d76156cae281f727d64a942cb8081036e36649ccc6f11a7d366611a8d991e7e09b45144d999f123e5c7c2857b1b3140d62a180c920694e5e0e0809701014e3e2dc806309394e363cd85c49a97218c392854301924f143a08d4b11594e2e0638d8aa6eb004c24d536da62e15ec97e52df8dfe134a964c6df1089236646c92a0a587129497e52c1849e0c043988b9ea57b217433d52a5ac2e008ca6f805906014a8605a8d2b0ed634e2903c00d002a01e26f6c20908ad36666f68415080636626f6cded1b4947f62e58b20a3f71a5c2bb4e499c924be498b858d2389015603c805500b6149a02fc49d00be22b28fbc05b00f147be0fe842701364db225fc419109612fcae451b1845e483a8c2c833104e1d028bfc6eb0dca51228bcc55f2afa245c45f413b8dce1bb4a24413590ba4f9a000c13b000204d28b5cf7121f3077c9f64ef188e63bc2747c20d1d1d38ee9db8e3a9bd706e46f550f58f3e5a42873c7cf2d1142e61d4968aa15f1c7cab050978fa6546a846c7cf295d3f4e3d396789f971b8cab54fa7885a56ba236c66708d9092e085824a843b19bc10e4f6b8dca4fba7a1c4ed1c113c8e01c80f51e451b7636e96249e4751c40584ef18db61aa2769d38b1cab395427584f309b2459a704ce091de23b4c7004ef187720ef46274ed3876e31a2732c00b002601ea731c0c101420b7272bc4e909ae4bd271dd3b51c1e4ee415e913a835706ac71d9185057a49ca6fccdf90b02160c8e44e559caa136c27693769cab45b426a917e9c9f003400a807a8273016c76940a3a40e53642c1856d23ed000e0ca81390006028a724ce492392161c8df4e498b16162497e4e3d8e6e03fa71dc1ab2585387636e82629c2b410c25891308357385415f81aa9c2b442c162921a99ff2fdc68683a119fd383e9da82bf277135de6bb82c505ae41a2436c2bb2081014e029886c9a3b34742ea8bf69c132fdc69083bb1a19381613e90829bf709dc8ff4df9a5fa) (q (ReplayFast.packedGroup 6 0x3884578879b0eba18142ac94c7108930366cf8e9d02b631bc2958e710cee3034301919d1c893b0e26c84eb1fed2f065e08763177d3a46745908f1c0537ae34b869b0926365a5dccc6f10c214ac63786670cca50346f58bb90a7638626f5cc6f02b614ac33b863f281a19946f592d11c4537ae637852b27ce077c0ad86770c7e3a746cf847f1c8a4e7a606cc0d1bd63fda738c86118dd01267228569090e01242be91130c0616142b78f069c8b16042be856f2006180c7ff4c6f9d3a31bc745963d094e12cc7484c6f8dae31bc74e849b1fca39126cbcd9b0a42149c26281ed04ae1aa2637cc6f02b6365c2a78e9d1ce211fc745c4a7095a3fca738cc6f02b6365c2ac854f08ee3a746cf8661092639c4262860308fe1aa457f8b1d08f6466a738cd9718de056c2a78e9d08fe14ac6cb849318de16dc0ad854f08ee3a742568e030e4a22b40648e690cbe34fc42d86f1108a481c3e94e478dae3d5c7014d978cca19845938c6f08ee4e2c72386951ce131be0ad86650cc231bc5948b271b2e13149c58e471ce31a5c0438b649c8f3a7424e8f571c8b001c4828e03896612b47454d9798de056c2958d970c2a079c77f88ac9b2f14ac332866118de20cc80e4c7183ca07b46cb861498df056c2958bc918de20e441985192c12170a637c52b1792124c239815b1d3a198463781ed115a31c430387d3001a27c448285a10bca2c72638c52b179231bc2de865f03de21140ad81ed115a131c0ab849508e6380c0118e9d0cbe07bc42286610a5639149f9963d01fa216c5c5853b18e22f4a722c85b0cc2386e39c8b8b095a3b0a701c66113e2216c2f78b3898df14ac5e4815b0b8620c426488ad0a562f2474e85c302b613143cd84730cc2488c59c86610aa317bc4f844c983ce146c30a415b8cce198c33085511c861324a31815a899319842a886630cce1c94721415b8cc21544331852b0992199472c86671c862f24249815b165e2cc474e88ad1c06170c414879f18de1aa2701c6630cc22cc459786651cb2199c72184930cbe07bc2de9467199d2f262e085bf03da20e4293415b9b3e154433186611cc22f240ad8e5f0eca372a6f4c6630cc2333e72f85ef1909056e33085510cc6199472c84c91d3a1e6c2e1815b0246169c33086630a5638d49f9963d0a7603f45e7415b9d3a12cc0ad84832c7a39c20adc6610aa2198c25684b30992199472c879b190a170c0ad93f91bd2169c745803b00ee01ecafc82911c1a0e847e24bc98cc61984a6f45518aa22eee43086630cca14aca068bc88ebb04d43cd875c8aa3154429584c90b860774a3645518aa214ac33f882910721e6c33b940d2a7e4f9c30b81df199e22b45dd4ccf899214ac41493e703ba170423987a30f3e20e474e859718df1bfc3a04bbb8cce198c0ea81cf1032380c6678bbb1c3631bc7228e470776107c729d613284611522cbc5970d5138de632853b16b538b671b853b17a1154629584c91d3a367c3318e3f28e2215ca0693e703ba38b42a885c308e620e43cf879b0f4611fc7648c790bde394a764d34724fe4fac3a04e2d8cc619945e4cbc90a7638b271fc857277d154633386630aa207740ef85c5271a20e42938e3f1c8a179c6374551826a4f9c414882b10ae17149dc85508993132443084c91d9214ac23b8e9d0cc6197c332940d27ce07848738725230222b4293947b0a7638b457d9432a8f7197c8c084770cc619944da8bc9286716dc24994331089439e33386631c3614ec5dd4ec98a56077ca3645518cce198c7648e3e8993199c33186611c86518ca7586630cc2199472c947b0b6e199c7218493092a2cbc23b8e9d1b3e14ac4568e350a762f3c2a886a90dfe13248738e510aa6008c2568ec327e658f407f4ec3a01212cc2798e8b00723b0a873c56908f652e423f85851ded154633186611c6a199472c865f0aa21d5ca808e5108fe397c23d885b21cd540633186610cca39642a885e31ca153ae33186610cca396459786671c8611dc74e8d9b0aa2537e72894af8bca3212a3dc6610cc6199c721852b28f61984331866728c6390aa52c8ad28c703245e7853b1c694d1e9a38fff0b1a3c1a9a3c575268d51160f38614a68f15e477b45238a42148c4199346a7af18343078833294946fe0c4955ca1cf39a4422501f937214ec57f501d915a03245e5853b1c5d3bfe33286610cce1c947204c4990ae3122764c6670cc646fa624c6411892439a6f5c4d920113036274857509da13542c6901f1d923bfc6f5901c8faf303429047d38fa61f5c354539f8e4a22b29c5c6670cca19847178e410a763d645e552d18a762f0a950c8390a32171a93fc00d003e050a911c6d50f3e1aa28e0c8550e81388671087631c3d46fe72287631c8d46762c2856f2a023c1a8cdc57d2005451624185a4a253217433b51138b0a3c3285dc6ff0d513a7635e8e9ca01f06e4aa84f318b1a0d6c0004f23811e008a74ec4ad0d7e3cc435c900905963e2a6e2c089011e22b26cfcd9f095a403a6cfcf4f09663a726abc8610ced34e602d807a9a6721642304d25841a5782690c44b0f3a2112658c78f10720dd411f8300992f2184a8a8545271650649e294451dea3c8c342443d812a10f25f1c543018e4cac9f640878dd6021a4c1d22305920acc8944903801a006c05648d9a73e09a2460c8d906b60d148e64593aaf2) (ReplayFast.packedGroup 6 0x1d3c3a58493092a31c42e144958092198c3308e510eee37a2249c04902b61d3c5ad865f0a56303428c8bc882b73a742958b5b0926146c0ad875d0606012432f8661092a003458e854f0b322f247018d390de2154228dc47708ea11cc3eb44959b3637ac6cb87d30d52131445681f318e62112249c15b16b61d7418180490cc619842958b311ca22cbc2c88bc909263a746cd93f10ab252920adcb5b0eba0124331865f0cc214ac24a8b2f02b6146c2498519181a15649f8451b96b60124295851b0e9e2f2228dc52b0cc61d74330849516622cbc5ad83031ca23a746cd852703da056c0248bc904ae16542ac86031c69056e3ae84950cc60c0c3308e510092056c3bb8cce82b71d7424a815b0cc2198c5978b311b36146a0adc6630cc2056c71a451b8cc212543ae86630a56529224acb5b0eba0c0c02486610a5612549eb85230e9e153c2db8b1d0a36182c456451b80921ca435d8ef0892b2d6c3ae83030092197c330849503ce07cc28e851b297a182c41887a30c22153c58e8c6f1c4d12562628b5b0eba0124330852b092a2eec41888330e9a1f3c5e1800d0d262bfc482871b17712f0e23a80490d761aa25ddc65f00922d6c5e1852b092a131423a875d060619845e58bc50d521b1c5dd86031c4d2f163ae83030cc22f125e5c65f00922d6c5e1852b092a1d7418186610ab22f165dd8b1c97871d3c30881e503d24a84a5e4bbb96b6012432f854f0c2207940f492a1297a21143cd86bb16b614ac24a84c508ea1d743308bb78d5215462a88b3896b71d7418180490cc61994330852b1cb22ca45938e4d176e2d6c72e87790f9e1e046cd94f7098a1aa45dd86d70a4d2eee33086650eba2ca459383031c9a01245ad8e5d0f021de43318e590a562edc3e78d9b29ee146c9c54b5b976e0c0c3ae86610cca39343318e5900922d6c6698b29164e1aec84b817f17761f7c372878497830f0c6c34bbb8fa61aa4262861296b71f7c5db875d0cc219940c68bbb16b610e433286611fce18f47174b5b8cc21994024875d0cc639643ef8725031a2d6c35d8bb7164e2ca4a979427098a4f4c3c24bb786061d7433086651c9a198c72c86450c8e39746698bb7177710946e34bb780921d7418186610cca39343318e590c8a191c3928b5b19a638bc72e85990c2e2c9c3af881f03aa073c40c87e912ea224cb09819f179613b427984db1eb240247fb86d70ab12d6e332866119a639743318e590cbe1d2ca5e8dc7284e111c21284351ccd1d76aaf875d16b618fc5dd4b5b8eba0c0c332852b16b650345e14b5b8cca0c0c3ae8e2301ae4b423aec52b27ce077c24a81e116b6557c18180490cbe14ec3ae8bc115ee2bd439286bb176d2f06aaf8b5b0eba14ec18186631c491d7606b80490cc614ac2c8863f0eba38dc2f78e2c96b7557c02486630a562f042c8863f0eba50345e885ef16b52f0618180490cc6197c29593e7281a07740ef81e1178a1aec5e04c7580923c4c27984eb1d463d4c77b41a3875a068a181c3030ad201243028e471d15147e36b8f568607147c1818c750cc61984a314c758606077cb23451f8606077c29593e7060607cc32f80490a3e52f406486610a56182c639852108ea407c74e8d9698df11d4024852b18de365a639c8310b6e1322305c0c903e607b432f852b108a182c23984930092198480f86bb0fa5182e2e3860b0a41147e18181ed1072147c2e24c6f8ab21b1c301c60318dd2ee632f8603177221143038c6fa00613ac8184bb99cd213ac735460389d213bc80444958e5a124c29343038092198c330852b0606180c41c84950e9e170c0ee93e7295d125641c905f0e5215a40248d65092a2ee43638487001a3bc25dcc04917721aec6cd46038606012432f852b115a149c6068493009215a430286030e1e14ac9f84bb98cc61984295800d165e380ca0680768c0b1b1c23f460388ea012430186c10dfe165a301c5692012160c2b68f13297240b22acc4750d8242ea181c5690092197c330852b0e4a22b42938475098a124c74e847f177218142ac8c0d0d5252fc113830308f63dd47ad860314d60b947c546038cee180c3ae9630981b52f43a78c6e8c0b1c942958e9d0ad211fc5dc804909d618125dcc52b0a4e125424988ad098a11d4024865f0cc22ee460686a9176e31be3a581ef0b853036330800d15fe583c03b8e02977311d43a786030d5219dc57f4605915a149c2b4847f0cbe39a43028fff0b6e182c42246058cbe39a4a5e85690ad6400c30388450f361e222acd0090ada15ec81686032061056e02486c10d8e3b0c81184d5201101262958d9f1d3a056c6378e7127ce077c302855900924e7a2acc60518de14ac73893e703c2077c0ee815b0cee18fca068bb91d3a197c5e0853b15ee2bd42ac4bc1935e26b42accdeb176e20e46cd85590b852ede3e98845115a1e7c26286a88c0b31bc0ad852b1ce219dc31f940d0cce18145db853b1c2d1816637852b1ce24f9c0ee815b0cee190430b953f281a2ee433f8d9f0cce1814788938d178238846068e4b0bce31d2606c66703aa073c40c87631c0e33446398de5083e0e8472946059b3e3a740ad8c6f0a5639c433b8641281a2ee433384731c8a181429d8bc08c0b31bc2958e7127ce07840ad86770c7e2ee474e865f0f361d74302847f27fa3032722d3e703c219dc32086670cbe)))) (q (q (ReplayFast.packedGroup 6 0x31f409d82ed108a1e8c3cf93eb291e0cb418d929925560b2c6cc835e85db1c7406c82ec85e3074c63f885921320e5461c8c29287a10ac623831b01d62f840b983ff07b6238446a815318ee19b447188bd13ce27a43c7879318fa57e45fd82f11ed6304a1eec0eb17c218f463041d38fbe03ac431943d2132074c1ee95f9087205146148c7d0f0e1d948e492a707c64b641a1881887bb2fec1ee822f18510f765fd81d310c630e410a80eb17c20f7460982410aa2529c94091ff1ab654e43a045518a56150c2a28c6d18f6157ca8b87c087bb50f41ff80eb17c201341ee8c7b0a561f04630893b01421c54a4342f184820dbc1b881d710420bc20e9cc29287a0ffc0758be105b6031c02681d318f62fec42482010c6a08bc1ee852b0cea318449d80a10e2a22cc16f43dd8e4e031c180950b288d0b6e4318c13060a2fecafc8d3f0a8a50320e9d5f910c634fc2a2855081d70844a398c7f01d631f442f8c292be250fca1c93c129ca2fec1ca8c39188e0ffc18d87c703a6304c16d831316ae0134a8a8c6118f60a5438a863110921d2a16dd47318fe03ac63e82112be22fec42f943f072a50e461c93c1188e53941ff8c290636074c609822f088e0b6c14a83dd2b2a31e4335872705fe0bf406782670b261a2c11c922487bb0b6c14a80eb18fa30a442f93c1188e0844a1c8c39063650fc1ca88e111aa054c63b947318fe57c45fd94e507fe074c609872705fe0bf40f693c327190b6ea398c7f01d631f410895f117f6217ca1c8c392782311ca7283ff18520c6c3e3822f07ba238c45a82db05d71c5463041d38f8e0c14120829703a60f7441088e3117a0baa075d47318fe30a40758c390992311c214957681d703ac40fc2111ee103aea398c7f1852108c93287ab0f0e0f045fd822f2aee10a462387c710320c4c1828b5718260134a8a8c7b052a31846a5863116fa1c54636896b0a5e2374075924e9033523c91c44c9881a1322174c85f1781074e20887c7052e0ba40e981d707c257cc1ba412d8552024409642e988220a5c3e382e9117622e446a88df2b420dd23f1c26f04e242723ebce05250d1f0e5698ad100451ec64f089df00451bbe377916918d11bbe1d783bb1849147637f84d086170c2c28e46e98dd21bbc354477f8d421a4c38d4771845238ea3b7c22d11824cbc1a191ec8ebb02d42f78c248e972e1c1ee47299e223f2c7e94665889a2184393884482ab112c0aa967f0cbf1e741c746498d7a5422308c5411ba5182e30590071f120b4415c8df51d81182e7c4860b1cf20ad47b9460b9f123f5c73c8f7305663cbc22481e103d2111c191843308621f8c32446038a26133a2fac6d7051e1afc37985f390b61d022acc03b028d154610a87c3213114761cf8241250d04162a89005020a3d14753851c843f1afcab24053843e014a2a8c1050d123d12291c66d0cde036a28ec51d1d310c9634693fe820b154419281050d823e64163886f1fd11476336866f094a036c80a451b8cd219bc4354105820a0c967bb82b31f31041608285f51da104160828f99059623ec8194105811a148c80281051f6e0f8c4548550820b156481b851b0a3a15442c6835b00661ad445483d5064a231408288a312a608dc3b8876f04d61f7c3d58743299d15662918f0f1f320b242ac45cd8d6a24846ea45599da202340208ff08aa340cc1658f988a473fa41638f988a37042c084851a8a3b1d1c3a2851b9f6e17cc8154519809a151a264c39d06361e4c3e388470eca13244ae87b08993234446e8cbe898f3f2c069932a898b0774a1f44358f3616fa181c77f0eee1aa20ead04520a60d1481f40db8dae125a024c3030092036c0adc5990c09036e2958d5701b504ce42b86410ced03f601c8f2281b70c0c0ea866102b6199c74e86651c82198c72180490a56153c2cc8bad2c7a4fcc07e81332b12036a181c15b1d2107563028048839f528c3f4415b9d3a14ac0ad8829086a417c0e78deb0606075441588270092198442d84c70a9e124c2628bb6898f216c42a8782886b056c42a815b086a075442d8785009110d618181cf0092199433086c70d8238bc30184350b3a191c6e38c7519a604a4640443586061994330815b1c9a216c2e641cf82b621843308663086a073c64286610cc60ed46e54495842a117a0e7c435098e0c0c0ad8663039e198442a88631cc2125470644c780921d7c41188190f6112564b288f52c36372a21ac30302b620bc41588270092198c32f866127ea397a181c86102b507560ad88610cc20754331852b02b620ac024874f0cca396434e8e350a762f3c06488ad286e20a429586370b850756024874f02b6209c41486650cc20754b0286111dd2076c0f28303086a12542e18e4d19a618e481485710ada3c34a7c9002892b10d40ad882700921d3c0ea861103ca20a433286610b8638ba21ac15b0a56209c024874f03aa18440ed8678860714ac33c80490ef21d4441486650cc243d472e8e2f19a6371c6fb863d084a3ed47f3831b086a379c22e838e83ab14ac0ad8827105601243a78493098e1a9435186610c2e1fec181863f0b32191c3bb81d521ea386c9e841d5903e07540e786650cc239747178cd31b8e396c212949d12ea224c050819e8927148426488ac8607056c02487fb105e20ac413865f27ea1e1a0adc0490a560c0c3ae8b5b02b6) (q (ReplayFast.packedGroup 6 0x42d21b8c3752a060f842c784fb09ce13cc1b89339099e144c255933087c313ec27384f306ea0dc499d84cf0a260dda1bac6bd09e6139c27d837526764d04267963d0a2642dc1bbc4ab26650dd6279868906ea0b5c9224375aa06166434486bd120a026425584e705ae490c301924086e34d0499b8f1d267d0dbe1a2835706b6472a175c2eb06860d5499442eba3ce0cf48eb42df84aa0c0214ac14f112e42e20cfc1730826067a12ccc9b28050746a448784839b020422484470909035e06b8727089a27dc4fa885503a2316c18a831116be300c64b94d72a2a09640e687d1054a1bb4354823196ca075e3369580839b074462d831516be535c1888c032a2a0a543938c970399074606b885528e62fa40e88dc329ae545484c83ff085602d414a8ddf189605cc11882df1806075c1e7822f04be0bacae6868d0d7a31a46c980a122210bae42a8727089a1c5c3fb8c691b2621140508ea885bf0a1ca6b4231872a08fc3c78381187e0c6c1ed95f306e1074606b9473009a322c42a872716be0c4c601896303a210ac118941916be0c4c601872701ae51cc0269497016a2fa421081d10856312c0b98b5f191631a42a3863305d605bca778815052a22c44454231987e02d4625831b292e2fa442a8727089a202c63480af0c66452408290a283a334ccaba81df050e0c020e5c6970d1e1bca06bc0d718b6072c18a8b5e839b312c3c380b4839720846458c690a72323c4108c8b0fde035c62d841d1042322c06b8c5b018e1c9c1808d250622548c601418396ca43d469f40d7991e20846458727089a27dc4fa80d716be031c10a830105fe08c40c187bf0f8e1f146258c87054619ac0c481f703962fa43e0852b0202342408141cb80c20854063844d0852117c1fc837f022e0f3c0af82851d6607220c1c727018e0bfc14a80b5060208546478c8b0846206c0c18be906ee25c44b588d511ba07442958823047e07340e583e1189610a49e0845f105a4e941ca95c506320e141b78c3e83a31c9c0638301042a11344fb89f50202040c77a80a700b251445b2418388461c9c06382ff052a0c0411f8849089a27dc4fa86350f821fac295897112ea25cc080810311aa224c45a80971dea00e402c8fb31aa6068416f802303a2321c1a1834f06de060c9e78c3e8463035c5af88211916323c49e893b11aa25541188be906ea0dde05a8c8f1092108c40d87ef0fd50dd63df87c7189605f42148f9306ed08c649d89551272237449e88d50e4e035c5af80c705fe0a5405a8c8f1042322c424863504621094625881b2b3a1fac643818906ea0dda40dc71518d10dde39380c7060208fc10a844d10361f14643866b03ee05341bb886a86eb323c39380d716be031c05a84251042322c31a893b28960c0410a8849089a219440d87c5190e19ac0fb8375034202846344375829a24f446a823f06720dd4435cc3f06fe0a2a432c42512aa512c3f587e905a20d1c0d040d79042322c1058c8f0626300c29f80d717d255dc21483ff18961f1c411d4b518d1035e29f8c8f031a1f04a268c8f17d2109c31a80d7292e258c43187271aa653bc0d08c871896509c05a813118fa219441186e70f51208e33586350e4e11348c0882290cb18d42a78823a37e12d4634853d0f82242c9e4482190322d7c18a804d18b50cceabc833290331c9c64b4787991608fc12a8787187d1fbe3188c688f0f0c6c2008e3310a24eec47b8455103623bc46a83708e97113c05a94912c351c76430953e8d5716ac78e85a68bff05743d39403072609541e945938e8a042c35545518afe15f48e443dd846a39d413a8f1e86bf186c25b82f18cea54942ff415389be4f6a075c15316ae03ac5fd831300fa01b4614814b05c308bc83540eb81d61bc463e40eb85c2054c5ab80eb17c2026c0fe80af18c20bc40268c1306120cb443b88b712220d7c5fd8467226e15046368f7b0abe55f463c8295052e12d462387db237e0624aa4435f82a62d5c0758be101360bc40268c13061202bc1358b5700fa01b4821432d861202dc07342e18a56054c5ab867f05c231ea178c7ab1a7d0bb6431846085d714f465042e18a7a31820e9d32b1e21054e0a982952a2a074a16dc3472471074ea1e815318260a5c623842b18fe0b6c175842b18fe0f74170878718fa49941ff82ed21324c5c6a5884702a603ac5f087ef12e622d40e980eb028a472461482bd045e0d0c89e8bfb25b202ec1e094210cb60cbc8df869d28850bb64328d3e85c30b8463f8153052a50f4a8a842b18260a5c62342e181d62f8461484250fbe57e45fd8153052a0854117951505b650e46098c390482352c63682ef117222cc0e9cc6101421c541704153842a054ca1c81d28517218c84c41d383a631f43c381d318fe499410a8f7118520bb460981d318fe054c0758be107822fec182822f24720a2ca2c855101fd0bb60e98c7f02a608544b1943918fa1e1c9328f7117f630a41178c7f07ba03ac0eb927d009a19720e9c15303a60854a1c804d1a7d075e14594590391074e0a982152872054c42c957117f6304c182943d213230a4215822f291e483ca6c82aa82a708540758be1088e279c4f48c3903a631fc42c943d2132051461483ff08560e54623817306360f6c47088e311aa22f40a98c770cda0bc41b9837103ae053411f94d7182604b41208bfb2bf2) (ReplayFast.packedGroup 6 0x1a1c57191bf157213f40cd8aef10921f1c33a893b2896255427f850912122bac6068a0d0c8e2b6c3c187630fca137c9b74c0d813a067a484c4fd0e622b5c27f85090ce2268c5698531002e003c23986f10a8e28dc03c806d21a513fe5f4861713461cc456b8ad30a62082c0cd8aef109219d449c847708ea1a1c57191bf157202e43338c4d2c3213fc287c48b15bd13fe3c7905e833711dc23a868715c646fc55c866b17d2185c4d1873115ae2b4c298844d10aa3d543e78645141a211456d809d02e613fc575884d033604ac4ee44ff8f36172456f44fd8d0e2b8c5f486171346082c3988ad715a614c405c801d001e11d423b850f09fa13fc6068849121130364d1873115ae2b4c2988be90c2e02e4105850f09fa13fc33a8c99127224442528ece92132bbc7aa864501562b6c2b6917a89fb1cc456b89a301722b4c298820b17d2185c287868715c619c42388475012e0274506864715b613f43878c0c89fb11ec27e468797d2185c4d1820b0e622b5c5698531017212dc609870f278e143e484890d122224fc343850e98271cc4569867108e211d42638c0d8a8e3b4a5f4c6710e622b5c2a389a315a614c400e800f08ea4e245718975141a02ac8c1463b82621dac31d4be195c629fc2128d5297a32b4c4d1801d001e11d4a388c49141a02ac571809d193d190e3218974979f2b9c5e785e915d52f3e2e88bbb15bd2f2e2099614978b080c4ee4bc38042005c00e800f096e1f0a398c73108e611d4069852897771e6c82f4bb78e4a14824bac17f2af525ce4d1830914ad2576238847513022bda3b3d2972ace157a39ec5ed0baa1cf4590879b16311cf62ea905f163119969d294e4898f007400780ac87e7138457b422d87861182110c3c30f3a0e3c0ee943880631d9c018844d12ea1cf4116885b108a0884263422d80b600c44ba807d17760fcca6b93c300f600f401f8be3265625cc2fa820f0cca2d5c42a88632a8608b41e9940307c6257464982cd08a244024aed10324b6492c7a192548e7b1b7c4f08fe5278655ba116c031045a131a371c95d16f117fe431957511c650fa116c22d00622eec9e1897507e64cac4b986e3058e0b2416585ff1786550a2ffc39528060f8ca679160845b25d4018844d0ece4f0c4f08221108a218c5dd85ff12ea00c42268767278627841108845265625cc11683f317762edc39e95e8976f500caa183e3058e5b42332c975178a00c4226876727862784110884510b6218c3328311176e5a3a110c97507e61c241104bc9a042570a5e2c031098f55bc847422192ea0fcc5dd9617089a1d9c239822087e7503c26382fe8443131c37193c302ba50141578fc307e608822ffd45b0bfd2f0e5f1807c97832f0469a85e31a512f062f485dd1a552eee127956f053d0bae5dd835705d52eee5dd91a3068246525ddc33f06b249225dcccf90bd62fba5dbc5eb0bd2035a3ffc5ab1a7d1fd63ff87f510892e1e05a8b7d8bde2f7232ecce30cb92d6e10a9438806300c403e4565a30215921f6d51907da51f25abc7410dae533a58ec861280d28fe4f0839093cf0f3c84c49e18dbe1e9c7ab497d8402187ca664757880e58522fac0c90a860402018c75700b61b5c84794cf12ea150c2fa8cdf0192501454a93b6805f00bc884803124c500be017803722cd1d5e3ab8543211d1d5e02d847310b625d43a086d7211e3d5c064875692eb1c9409c47578f0e1bfc3ab48c1947e28e43158a448eaf216c66f8e4f0c6e0404043876f03c21d5c0eb437191820dc24b9c05b19bd25c610b813492cb0eb41cd8cfc8df71bec37e884492bb0c5468a40d5919e0352411c82308c9254e3d38dbc87df0bcc75788a8870b0e141f7493d82f6083c0fb8101014a4f3a490c79d2c05242e37d87012a3d23960dc8dd2918b55bc47288c491ef134445648ef8d1a59a2471cb7b08ba2112470c11f27f1231608882fc91772174a9f48b58aa622ce0ab876e91631d3c2b2477b8eea1dec354489798ba1034621486f87363542435d56f02212196415951e848b216412247ef8e021fba411c1df0601208677a80ac903703ac629424b8ae2092a3f7c8a90556024418047eb818e0c023c3c0c90e4a150c456476f8f36170a301c2010c3e19d22a5c7011b251216b0f854103be22b437f93f088df0ffca4c91271a9d0f861ff83e1058e3f821f0c97d246e0b4c89d43778f4e54721bad2d9068647221b8c76f24d108860fb80f900f9014602884f905a24b3a092c7070c0e1342085c6eb27a5020e02c828900f50146028810b0956020a085d6331e9e416a041c05109e6139c27d810b024a020c9a094e323a504968e794e32665042e99d94e323a1020e0928513120a001c004965b09350146028800927b10146a8184f309ce13ec1b8869506ea01442c7933b2682042c1bb405186e21a5427383e100a24ce40419331021711bc9ef408389560dd2028c37506e21a3434a950309ce13ec0288905000e12ac041849b0a264cec2cc933c81074ccc2cc933480a30dd408583712a0615a401684e70e8a0b5c24286892486490438592110442020c02844858d1a1a543448905248611be003851309350f8627982d70d124912028c46f00a216bc00289250a950dd6a8184fb06e21a341ba858f0b3258f485a809912090dd6b1e90b686e3540c27d86bd06ea58f41b890b70b1e))) (q (ReplayFast.packedGroup 6 0xffc0a8822d0e622b5c00e869f08ea11dc27e82af237e10b45718aef0f8a1c9c64b8ad315ce2d3c38a8625096e2124b5544fdaa2a0542116c6a30042007434f822d065e199417c422d803a1a7c4b1822d08520be61579514845b031c00e95f7041e005c34f869908ca117c41582492a3e1994157415182a208b427e82f90a11199621486648c4702a471d42f986ca013417c8623144227fc4e285ed0de2288a311c8630d3e08449e08f711dae188c35342f990c6005c34f869904d6099c3f280170d3209ac13393ed03be3dc4348800f27ba1a8c010832f05f228144e294b7079e050403487b911f9142627e8151045a1a4400e869f001e142448489c5103e25740de8429055e4f544d349758702099a4aec6a30d22003c9ea89d512c60f0c4fd89d1139227dc3c284230eca08bc92f4909adb2142617c89090a122664a5b8975131e0f0c4ae498f8d22003c9ee80210ae628140a089ff00d20ec482e906f06aa0d6c85e8809218925d6a398a228a132424239847712ba063ca39850892bb51cc503490985f21a8c348800f27aa25d44c787ab0f0a25744848963140e55dc348801d0d3e06f421482af134f1c6c71d4909876a1eac348800f27aa52dc4848a2f079e01a4117906e921311cc23b818f134e01a448449a78eca1a4400793d50d46008483f8423045e43244ff81bb08520cc447e495d88e611dc55a818f12b9263e4c7899992c6281c55882112be1263e4ba82f9296e263c03494c1133227fa4c7c98f13fe29244ccca2f042250e24c7c691001e4f5418982e092eb11cc23b8a0514f208440c78a8b0bb650e405a495d8bb62cb2284c5db143113f60a8822d09fa1422484c5db14811a1e33389e48a13063400e800f01520be4398804d0a1253743438a472b5a08bc5484687a9ba063400e800f0152185c3438a3d2b5a08bc5434687813607f4348869f08e211d429b8687062644d489895a9160e1c6c26f913a8d0f11d423b8a4d084e1f0449d944b033e354c51991bf1485142602682f90136063400e800f01521cc4343850911bb17ac4f2468793e6005c238800f08e601dc035904b09464132284c1fd0a12109c05c809b0c2e11d423b853710921f0464c893b2896067c6a9806b13de46fc4ec4509809a2cfc37885e9168513f60a8822d031a13f227fd5051aa513f600e869f09fa3dc417681df08560abca8844fd8d46008434f84ff12c60cbc27e862289ff216400e869f08ea11dc27f846508561fe41578687288a544227fc727089a077c0f1850927da21141c086a685f30be402689ba85f3218c17c801d0d3e003c05484ff055e54440ef8465287e21b4405843890db523c71d44ff85f219c400b869908ea11dc8df886d12762374aba82ed03be4fb427f824909fa196227fc2ed078e13fa46ec2f9131e1cc44d5842b1386328c3e0486d85f2263c46e847708ea46fc4db81750c2e512c43648dd88422662436cd4d0142269a17cc2f92d9a26fa17cc2f904221a7c42f95f10d4e1f969e08ed685f3084417c9439137d0be62398477031e174c4d9422d82a20be411684ff937e013427f422d90c61c9c226801d045a1f941e386a727da503c0ef81f50f6a238c23247e5845a005c34c8f7103be4fb43788266845b218c393844d0d46008434f83c30f3a50e411681db03ba077c0f1957b0cbe544442290e107c61f7227fd6cd13750be60a884ff28e61f9410895f10ec60be23f2c81f12ea11343518017003a1a7c34c872710c64f0415787dd1dae0bfc133838129d11d8e351869108e211dc3c285a08ae7084421794aa85f315cc4ba82110d46005c00e869f0d3251cc3938863278250fc15787dd1dae4e5417f826703ce07d417c457392ea0844a3995f10ae5188e1438ed68ae71a8c3488783003a1a7c238800f08ea11dc056871b12ba260457e8b071606188c3b193930ae60b4498b44ff82a2007400780ab09fd1ac641384648c9f4124436903e8b8f17544e2450fa5aa4c5c1a292348a13007434f88330fa20abc17f44ff8a1e13fc2e3864f10b2005c34c85090d0e10ac27e82ed2aea092487c46878042005c00e869f0d323b5c157818b04ce54440ef81f503da50fc17cc38105f1142600e869f0fa21fdc15785092ae9193e23a84770d61171e348869f0e35143e2388475130213fc5088a3b29ba56b41178a8289ff1cc427f89630d460084348801d0d3e1c6c19784fd055e3b5ca8881df050e3dc2284c1df2a2113fe393851912d113f642c842b2c6e52b20a8c7270e622b5c4d1847508ee2b4c0a88ab9237e2b8c25b84c7013e066e238847308ea45c4251916682a3066c57389a30e622b5c569853102a213f45778bd1098e11c423a873b130113f60a8819b15ce268c3988ad715a6007400784750f8e2c7450680ab03fa027431e8413181a45f444584b711ba35ccabd8ae282a3066c57389a30e622b5c569844115de2f140a8444193462b4c00e8471001e11d432786410c9628340558ae315b6027425b847b22cd054630b84410e622b5c05c866708e611d423b87c709fa28340b98413181a222c46e892b10e23de40a68ae31ae6185441885c715be05444ee44fd8c2e11043988ad70a6202e4333847308ee190c57184b71ef205dc4988935113224540a6850d0b82143a0cdc9a30e622b5c56985310d461a44238847308ea11dc1058be90c2e) (q (ReplayFast.packedGroup 6 0x14ac3c7818f17761a9c0a6889d06e6234447588d7122e23a40f68475107214a40f288310c2a185c4d189ef13f6263c4f249a388e611d429484770c2a07ec44889a3134e59544d5d47701c5269e58b8f7b166d268e53a8a5f14d2263e25b946a913b11cc23b8bbb031e27542f78ab08d4f0e543534217928223a410b4295908e11cc23b85c103da11d482f88390a5207944188615031e17b45108aad16622c440fd8175088642e41d48663052a234406088eb14da22460a8841b17b1211e5dd89f70bd227ca3b4cbbb0ed21fa62f285e313ed1da65dd8b210bde27a2198c61708e211cc23a847707fe22744488331031e417c2e08bbb1062079448686150ed220242d38aa7164227a458d90b90e7a235c58f889325da285c0ba959e8ed31a8c348847108ee1e142d38aa7164227a458d8b230ed242e43e288470fd225544694331913a0cc458c85d913d1222e3ce87bc86630084007888b0661067623a847729a2067456191bf1649260613d826d210906760ff817503390cc619886a30d2237bc40489738f721e12490c1292349131e5138b2d025224ea25fc6a30d221a7c34c89ed164a2cb43e284be8663224435186910d3e1a64490897313da1a8c010833107c611cc4c78809098e26044d189a7057a45441a790f0934f4abc1a791ae93031a4434f84770b5e26044d3910d243a0b1438d9276934f11dc1a790f3057a46ca4c7c6a300420cc41f18477131e269c2d7918724f20af496249a788e645dc93782bd257d263e239898f13460d448a882bd255d268e2399219220e0adc916498f8d221a7c23b85af13020d44886921d058a3a6c93b498188e211dc251934c92e722442398477131e26044ae859d13320d444b9499988e611dc9a285af2669263e49086a30d221a7c34c89ec930311cc23b893b12ba0d3c4b9d31f0b5e4c8a4aec47308ee491c2d7924092431a8c348890d1bde1d7c40487850bb2248249dc47308ee47542d791ce924322441ff86170d46008423a847712760cbc1988921237e2cb459287c5097e038c2148a19025207ecb61884924a62ca249dc89108e224ec91f931d265e0d3c26391cc927722441ff893b143257fc0dd864716522be459282070ca22cb44ae913f21d60d3c87f495d89da13e47dc493b8042003c239818d0252050425191ce91232244486c1bb0c752246486889d11210a6618a809b05312436351869110121e145dd8a8b121317644e8489d8ad20084238800f08ee2274b3680a2913b15a43518691113922466f78a88911706ec0a044c78b3a131a432c6b72ce91f963ce838c8da305f41fa46a788c62a8a31dc021001e0502284c1410b4d13f609487b0898f0084007966c88f7217c23044418b4e20242d143859062209c3de42538da2094a17cc831101d0a163878e0e8503186caeb40e381c62f3a10bc967102a180a071c0e315de085c0108017003a003c3e18bcf0502038c577822d08822b5a140c4c702a211c423a897304a1067e0dd85a6833711cc23a8bb681c72f3c0718a0d03361934140419b81c62c7450640e3833e038cb0789a281c711dc23a819f033608b456b8285237e2ae40a88a5701821c3c569863d03fa02742988c0d11162244488887b121a42bc8a580e2833f066c3878ad30c7a11cc23a847715ce067c42482011eb2268c04e853d288219d455c893b237e512c5f0419b88e6066c17c8f59033f2b9c100884915a618f40a88a5708ea11dc56b8b4f0cea24e449d8911289625547bd957d15c646fc55c819f09ce2f2a17cc19b15ce08044248ad30c7a06343ef801d08e2003c23a8477134602ac29e89810cea196449d91bf2896303455c428595c62b4c31e815114ae141425b946b126224545bf8f7a83372b4c0c6801d08e2003c23a819b1da6583c055419b82a2295c1168ad701822b4c31e818d003a11c4007847308ea11dc2958545134602ac0fe809d1302066c25b8ae3237e18fc55c8adb181a11ec448916510f612ac071422d88e611d439285410a4105460a8822d070a0a1453f838502a208b4142873115ae13f4573853302a208b41c28285141a11dc23a82f9237e2b8c0ba8aef0f8a13f45738849084a080431d8adb0c525334ac781230ebe37ba27ec81902a10be617c8150850b085428489630e4e547c27e80c7089a0a1422f83e90d4d0a1628480c70e4e0a1418046a78042085400b943f105220b435381f68a13031c3938301001e226c28446a7a0be057a27ec215003a1a7c21c82af10ca11921c2c15109fa0e12142c2850a13551c0e444fd9b8610ac17cc01d0d3e0be21c2cbcf02a2085e42b82170cf6192c140cadb0bca2772116c73102a208b456b80c70d22007434f847508ee0a041c28aef0e4e545416f8c97055e2b4c38d94dd15ce2d3c8df87150a1218c44248ae307fe5ab21c2c151018e08b423a908d15c60a043988ad7041e113400e869f15a612dc39394d72a2a0b7c1578a3729ba3e9c53f8385045e3ce2140c151045a1cc456b8691003a1a7c238847308ea11dc27e94d72a2a1a9c1578ad3237e2b8c25b87e515de1c6c38a8509270a4ddc14084a521b11f960a8801d0d3e545415786a300420cbc7d34509803a1a7c23a84771212142492e936305661f9495c450988ea11dc163841124e2142455c4909803a1a7c23a84771a924c2c3f2c2af0a1346fc5e18ae289fb) (ReplayFast.packedGroup 6 0x27da14ac47320be20e423a84770b8207b429481e51062185444e8443029a1e3c5dd8617052a27cc4e289e913ee27bc4f28687109a194429784b713f61f14b0388d7129a1c7c4e68151074632c214ac47308ee17040f2905f106222745dd83190d461a4423882950bda288458f86510f0a2a442d3831b03760fe4564429588e6417c41c847508ee17040f6852903ca20c430a8bbb031e2c8459d8a2316662c4c1038651134614bc25b8b431272251448888f52afa29c43a58150842f2eec42385eb0bde2cea0e7cbbb033a073c2f789c50c9a27a20e7cb210c9a288a0cecbbb0fd1066e2e3819b033a2cb41ff8617039e2ca4326863f14322be4592822d02ea2c3425b946b126a583c44a96131365073e0cd819d165a0ffc35186910d3e11c434c847513da081c4868a8b1bde1d7c0e78a190c8e2be438d8b250e2a39547dc41cf840e212430b847508ee04a4b618b25237e2b0c57c81730f8e223467784f3039d06762388477101224342d3419b83360674596419b8336085c50c81af06322be43ef8b2b0d461a44238847515161e14212876522824d6c2709364833b066c59586a30d221a7c34c864b1211066e10b8a190c2e1eac17480e3033a2cb4325864516522c9414a8b0d098e066a0cec6a30d221a7c34c841f151627b409495c9284606721f9c41f2b3e508cae443318a162ca2174c50b28ee2ca210bc1af0c2e14243268647165a2ca457c8b25042e2a2c2e784750832066c586852f096e349419b9258842f2ca435186910d3e1a6417441af8d461a4434f86990662085c1f984fd1432171c3268b29035e0ba63b48b2a835f171c57c864d1652142459686170d461a4434f84710d3211dc545863b0b4e06bc4f682e90832066ca18852f16190ba63518021002e11c434c847502a2038c53282e910be118c554832f04d20f1c520824125224a4c27091148c772a2c32386170ebe12fc2e7c0e310be53922e3cb190d461a4434f86990bca27b2284c6a30d221a7c34c865125da269a27ec3f30c7613f40108017003a003c58085d50f6113f61f9863b0b9e248419883f30c7614242e3892d0baa27a419883f30c7614242e389210bae24b42ea89f712420cc41f9863b0a12171c4e886a3004213f419782e901c610644fd44fd92ba13f41ab859d133124b659f8a91083255dc071492187e618ec2e386511385171e2e38a208c7718ec468c5d90b9627a2353c5cb163518ee32685d913890fce1f985d70c75142628486a709c2234231dc3f3042e0cc435186910d3e1a6431d890996521da62f689ec8c771a8c348869f0d3218ec596864b1632179c4f6463b9242242457c809d08e211cc8ac84a322ad0fce10b833108ea1da41f98b2b0c762c64325863f15f22cb45928909045a2c3425b915b013a2486b0789b292131094545463b831a1a8c01080170d221a7c34c800f0ad218ec263815101c62994a3c83c7078627b40a18a4104ce2a2c554832f124118ee2b4802108e2003c49689c902924772263c41715150fce3b4833107e6131c31d841b01c518ee0c686a30042003ca3c8909029213f419783c323f913f649d835512b9131e1f98769031a085c198864b0836038ca3c84c7084a2422263c6a30042003c5a183c313f62a740a0832f098d0fce1988021002e007400785090d4e234427083f30c76167454184fd08e611dc4ee43f3831a23444e483f30a1127768ef85af23c52726010800f08ee15a4496856d0292478a4e1c5cf163e26de39e89e88b9f17242e789f2934f2c6459485e113d924b623884770ae2160c9ab4913a6e616bc9b4463b88e211dc2d3818d0c752346238847308ee4d5c2d793548ed3085c3b48b290e6317644f9419b88ea066c3c389b283371cc4532830f153214ac0cd4769842e16c2353c47308ee45642d7915e8b631744285c6a30d221a7c34c85eb13d91426239847508ee4d742d79360852b05d410082950d46008400b8691003a1a7c34c800f13da1ec425b852f0a1227340a888510cea0bc449c881d122224ac28585af0bf5142625b84451ef61c7c060891308da24b42d885fa852b06340108471001e11dc2ea8b2b0efa142210bc3310c2e11cc23a8477031e417c2e08bbb0f1e20a44188839029a07940ee81ed0c2a14a4353889d06e6235c46888eb052a27dc5998b13134e288c0fd81751f3e29c40a8965516861da45818b3b096e14bc10b49a7977611cc23b85c103da11d482f88390a522c4c0f288310c2a2ccc4fb878f029a22741b988d71282268c59d864d0bca2c824d1c5e1040e1cf43288b03168614bcafd4295866211cc23b818f20be17040ee81ed08ea20e429481e5106218543518021002e007400789a3136e17b42ef89ef13ca27a414a89c5037e1ec42ce832f134e274214ac18d052926de19889a320be11cc23b818f0b8207740f68475107214a40f288310c2a27cc5988b110bce2c7c14a86a3004211d40df8b010b3a0cbc54889a7896e4cf499383572485268e82f847308ee17040ee847503ca20c430a8021001e1da44d189a70cb6051c0df49a78c9a17bc4e249a3a0be20a423984770b8207743c7818f17761a9c0a6889d06e6234447588d703ca11d4418861503da20e44d1847308ea14a40108017003a003c3d88afd15e607ec0ba88911f3e296a3b4c64b0ed1268e82f882908e611dc2e081dd27ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8941cc822f24750dbe514822f024a294c1158015044a089c00683c314a20c6c900922504ea01ec836431f84860c76a398a008487293c4e5818d0ebe08ac00f8225045200340948141029a090c8c982b71a7a4392121c22904561d7c112814d068a0acc8dc41eb87ea076c35883f6824b08ac11480e31402293c092812913950496115822901c61014a6583f503b6079c0f583f7104e118c1218a7306de089c0f28831072629445008a4f084a062453386290249090e223800d27c5049652789870d4a08ac11286930036089c00691e523ce472c8cc91a7024a1e14655831f063a29648f083c723ba12e425d8a29006e1adc121436f9402293c212822b003e089400689cb028204a41b79198880b08ac11480e3085608941148d3d042f1dfc71d41898312085a08dca5914d6280452986330809022e00280c9089605743d38bd51cde046c04581008427084c32681c088e31b6414494b288db0fe41fa8709123111a60be80e307f61d64413832f0782361a221c0c91e310ba62a891c4807f00fc03c429585d20a54256967c8833106472b930909aa4be220cd307261e137497b4401800a1f543ec80868663292c03689c085d30a5486584a721990a5625584b309624daa140c5810ade4dea116c57d0af615ac9be4217845608a43ed83fc840f07fc0fe89a0840b44d497a84f92615073e7368452835f026c14b911883471f8c3eb419d9aee251a0cdc8db1141063e98a8153261105462978280829b46448d58345236d038e21486d08157446c00e402fa536489c15f92e280430ec41de80b4803b4a6c91382bd2259003e43085450e8100160108471001e11dc002802f01c626dc2d18123028211dc0028471005e02ac07189b70b462eec00e876281c700bc0558bbb05d100760558bbb08e611dc0c780050d460084238800f028e0cbc2d08fa70ebe00741ca857329210076017847308ee02ac2e081dd000a417c414867b107211d40f68529003a20c4306814d0f1e2eec0c780e313ee2ac459980b5159a081c0bb831b06e6235c4698f9f119a29c41b0840102a1038e017847308ee02ac2e081dd000a417c414867b107211d40f68529003a199c418860d029a1e3c0c785ed109a27544f789d113b2110c3e4831b1e02234c46a88cd12960d8438f8401035d00be2398477015617040ee800520be20a433d814d1776063c0108471001e27cc59d8aad0bce0ea401785a10b461d7c09193ab03362cfc0a08a911f4e2b2418d8f0111a623341b0840128e6038a0cdc00508ee11c405584730b82077482f88290cf627cc5dd8b3b0bce00bc2d086a30d221bd205fd1f523d615c49bd40ab800a1a8c348869f0d3216c405589ed165202fc97695fd0ec62cac2f38b18817f00140108471001e11dc67285b10156286434f86990d221a8c4f68005004211c400784771632050c09591f523d602f62b591e8815700140558ceb11a102ae00280ab052a4bb43b1820481570014afe8730800b073c0d185d1000a073c39881a2803b23745884005800a583c00e80bd017d007600e800f0c9a02aa05fc1cf033a068a05ec1cf0346172cb078861045a001404b801d001e02ac0c681bd03661934321953f2aea02f405f89af0a56038c25b80b9091608240cd850d09622dc2102c5d723f9073e102818d039e085a0d1c1a3040b551c00241a3866200140de89ab000a1a8c348869f0d3227b40d181b9040a10642f28b188833185c3238def15161d7c25f42058a12068e2348b2d0346106459441a394321a7c34c86910d4627b41028005012e185c42881a288d3286434f86990d221a8c4f68205000a025c30b884b0347068c5454419800a4bb4aa342e98bc20ba2002c0050d22003c9ea42958bae2cea00bc84b2769001614a8005002e1cc214ac5d10009088e24590ae835f05444e64017802e00120cec5cb15ed066e238847308ea11dc489410d894645d205fcb0b0c9a285205eca1d0c9a1a9a00bc47308ea08b4b0788d10c9a18fc00b85d9138a27bc4f2898b091612dc04e9170802f008400b801d001e17643d84005833600140108017003a003c3d88bbb0bde2c0a017c73d163d0016239819b20be20e423a84770b8207b429481e51062185444e844303ba05344148bbb031e06bc30b8295017a4f9cb07852b033a00bc4f789e5131607f4002402f833611cc23b85c103ba02f40ce905f10524f9c295960f035e0a5444e8443029a2eec0c7861703f602fc002847308ee17040f2847520be20c430a8bbb0bde2cca002c47108ea12dc0178004817f11cc82f883908ea11dc2e081ed0a522eec2f78b12800b05d43318469000a24c449a891511ea2264abe80b9132a26fc4ce8890817b06bc0cd8295031a11cc82f883908ea11dc2e081ed0a5207944188615113a110c0a68bbb0c2e11a423886550ad210640fd80bd16762ccc589852f096e00bc00289311256245449c957d0cea29c44288150817b053423884750bda2cc458884b7005e02f429585310c6e26ea05ec1750cc607ec2218469000a24bc498893511aa245444c95ed2afa02e411f8a6d29ae26ea002c1750446259c2fd881d021a3d742368925017a02fc0024419844611a4238847513e627dc4f789e50d0e213410081750a5e12dc301802f127224ac43885fb017a02fc08688691eb90a565dd81cf052a17944f982e98bbe) (ReplayFast.packedGroup 6 0x6c3508309060e51cc4d083f515ca156c56884cf15aa42340a88ae08817103c1b589030815103e115822901c6532c55d836b05ce039400d86a1110e156c81a8ac7099e103c55b908d060e2b1430d8a98881f2b1c55e852f1575102606488ac87eb038c42a82e701ca006c35094710a822b4429584cf15aa423457095d70c4250a456c43c58a8251c21d1d119057643f21b5c2e701c651cc1b5822b0452038ca6583a3082a29ea1d1c40306d708ac11480e329962adc2048a7c86d334c41d18aae86cf007c006814083b322fc45e81d906d62092173c22b0452038ca65840f1a7a102a128c09f141d07fe072830706122682071c0e501c60a5c0ff82290efe0b9c95c40e384a2038c072822504522adc183877f1a910b9e114822503fe039414b921505960d9a14dc2e70c6a0a6a1b3c70f1a910b9e50d861d143d0a6e3148b2e84a30944115822907ea05f469e4251881607fe0ff80e3045608a420e842704a21b4450541ff81c608ac1148aed03fe100c20d8acf0da228920ffc0e501c62bb4183822903fe292c173824115660a6cac38ace85cf03940718aed060e11ca0ffc0e50d4a08ac112869304522a6c0ff8acf052e4aa490a831b068a2acc95d83c50f0907fe07280e315da0c1c114929d06ce0e540718aed01ca0c1c115822907ea05f451281ff08a623cc0c48b350cc60a6c559816d01c62bb451281ff15360394222801f044e00344fc8141029e04a40ec82e7234d0d9e07280e315da0c1c115822906ce0a5c567818907ea0a6c0be8b3502da2acc512866303fe2a6c1cb836911e6114a1b3c0e315da08ac113822925064aa4956836715660f145a083bb13f10fde3df87c50f8e18021b4c0e5088a08ac1138229072e4c6c94a92ad06d20b9c0ec43c78f7e1f143e38eed15890db647588b711e6111405b820912f60db40ec43a387420e8c4fa43c58456089c1e287e485d7132453e419d8456089c0ce429b8456089c11483f707ea20c4b4640e3a87a038c14d80e30d4a08ac1128693264a11ec3c2429ba8f22a3c230885f0535038e20880e30d4a1a4c1e3878505d655dc50184270a110bae115801f044a0034abb814105d61422208c0e313f20cc45a094770bda2cf2198c3c708f506761e187e481c70674071833100da142c2844331863a2642071c19d001a005403c80e51d2e08ac112801b04520cc407180a90c9e07ac504809b133d038e115822901c6003400a8079044a0cc451882e114f50cc6072822908220a5c849419d801a005403c833112061dfc0ce450b845608a421384111462038c4fe450980360034abb80a90815103e207840908422822207ca7b081e280a27ec225003608a40068622898f16cc4d844c5aa7a28e225fc9890bda26f214dd44f139d04963ab829b024912eea1a843086df2b944ed85d515b90d86922924d0672467a18fc22b04523cda0cec2250452067218ec06d00de2622128caed08222ada04ec9a9013a284a092c9b50312267a072c0e50237089c114940e81cb29641b7812514aa046c18e80e514d62a6431986310c56186c5008a7314c2299ca908a630baa272a072ca5906c2264c04f831d063e046c07284bb097e202c89b801b0d4200342a093e1099e094225fc31f06bd12ee1b08993063e046c52c812514aa08941148a730efe37340d580b90a8229721b0c31f02360394112822906c229ac2a2948b0356202c3bf4361863a046c52c836f024a295400d86a1153218cc318861b06c2280218ec31f14b203940928a55044a08a418a93b713261dfc405948b14d60c7450080a10c664494159910e863b049452a831513260894114831f276e03943bf880b291629ac08d8a5906de006c350855b149e133c18e908d1a4a186c533431f823603941b7812514aa34f448181bd291629ac25d831f1a4912ee0728d3d037a240ca458a6b14b2006c35086310c360d865398a670ab6133c846411b800a2964072836f024a295435282250d261a8434d82290a56046c69e8903037a374c535820d0a5e29743c3855b0b2e29cc3bf81890e2a18c4963927b14a60acc1b0411b94b20894114811b276e12ec29c8a6a8237001452c812514aa1a9434986a10d360d7c3bf84bb14d6214429e852f132629743c3855b0b2e28040c480a1023512ee072877f10162154aaf44b990a202e47dd435f844a1dc2072c36f044a08a4205835f1a9212e415980e4897308941148477ada64972205c2250452102c2068475a2060adc90a440d85660b2488e440b844a08a4aa5436f824a295420a8a4e86bf049452a822b00361a841b78a0114b21dfc4818d2d110e156c5298a6b14ba133c428820d0a5e423453381770f920d7a1b7c18d1a790d863e39370863f293c18ec12514aa0eb44e542438c662a62092ca4f06de102c52889cb063e29bc1d4831d04860494529831b099242e453988d3085e2334500812906c10dbe2058a51063a0494529822b044a08a4527831b247a4aa415992cc863f0c7c3788a28863f102c528812514a60dbc18f8a4e86df1034135836f149d11ce1139288881b09ac2058a51024a294c52783cf063d102e4e5822b044e0ddc531840b0786176c537440b8456089c202c38d071620a4262431f8636101218ec12514a6293c205840d063a29ca121ca4f063e29cc3b28a6f04860f1c1b742438486207c50044058456)) (q (ReplayFast.packedGroup 6 0x82c07183ff01ca026c27f832c80a705c403381ab01c60ffc0728445131a26a44c289b9133e080433380c10e3e06244da81750c3e05fc21589c1132e1f044248fb90f8a3134ac7893905e225f4389871112921d842bd84bd025e049c367805282ff038c1ff81ff153226820b8c1ab03f205c20b9c30901c905c60b880670356038c1ff80e5131a26a44dc820102e60a5c8bc855f096a22fc45c8941122e3e7c46f90af2a1a20543df87c90cea26d430b862f0b6a18344d6854f136105c603381ab01ca05c45878a1f052e07f404d855f2ace0cb20b8c01b00ce0034054817101ca08a40d78a1282e3039414b876701360942033c1ab01c6039410b8067085210bc0b889c1159e2c5459e82970ece027c582417181c6019c2148217035603941ff822b044e05c40bf8b0f158e2a3c14b855f1172237cb5b831b15560ddc0ce8b2713e2176c59c417f81c610a4072822b044a089c0ec8abd14f6088c5608377153e094c0bf879315961bc45188241045e47fa129c3c7157e17844eb422381c610a40ec8abd0d4a007c00d86a10b5a088c0bf87bf0f8a2b1426795370642191c2b142238f221e54565819d153d05fe072871f1092082c33084451292253443b817e83b3082c07183ff0f8e0764a5a8af083b303940ec88bf052e157a0ecc0e5041621f40bfc91705ba50ea0b8c0e307fe0394222822b044e26a44dc899f132e199c38f88490f8e0a5c2af88bf117222f448b88df104a42bcb5b831b13360ddc2634067842e06ac07183ff01ca019c4d489b91342199c38f88512b622a6447988eb0c2e245cabe90af096a05c44e0862d0c3a26b44da817f0312183c4cf854f098e58620b8c0e301ca10b4846899f1d1e26d2033c0e301ca019c0b881d9167a2c3c2168ac7052e45e42af84b51172423446f95bb165d076607280b701c60ffc42881d92a7a2bc20ecc0e501c60ffcad888f310fa24cc48b82dc82e3038c1ff80e515aa2bb42168ab7052e45e42af84b51172423446f817115c1019e0ec822300ce2a84113822b06ee0dba033c84901c60ffc07295b115323ebc47988eb0c62187443e8917116e24cc5788067012e03941128227045255f4857855f05de1be4483887306ce094a111c0e307fe0394115822715ca2c3c555884b06ee37b459388f3122e088a0ecc0e307fe039422281d915ca2c3c42586670e3e3ebc6f688f311d623b448b88b712aa55f42af8427148a0bac563831f03121efc59782c5129256742fb836c85d758643c986f11671076607280e307fe0764ad88a9911e618c443e891712662bc416ec4ab215d076610580e307fe039456a81d9156e062457095fb1f7224e449f88b710f6157c162929683b3039438f83f71092082c33080b7088a08ac113822905d62ba43788a350482109c940928507b2076210bc1ab03f3039420a86f1061212fc4dc41ab842e0c3411482250e96006c00680a903561d2c00d800d0152218407180e50456007c00a86a104521c3c3fb880b099e19f4a878c4903f2076c1fe875715e2269450787c31576030404d82dc8eaf03943ab898d1352267c73189a08eaf038c1ff80e50452027c8918297157a2adc0738ac48e971cec27e436781661cec71d430d842e03941138367132e1d2c3ab819d0de229dc9038a2b04820c3403690828eaf10ec071474b816a17bc4e7436786ce038c1b5925308750d9e1b3822b044a005434d849b1d6a0034349890506e201dc25288fc842f0894114890325da085a39ec1e903c24e5a360c6c124111cc635d878a8e5f018c5d946298c5247ba2aac7790aaa168237ac09b062a3eea04ac0950e160ab2073c0b9062a082404f953d096e039c40b8c3110ed1ba6aee92ed1a5d00fe02d803e85e305d410082f08db71bfc36186d7120a001c004849d09a2198c34393fc84770a3411d46d18b7e3c443cf832e8d631a6c34986f284b309649958fd28d531f340cc46a78db2089c35d87b727ea52f4351c70903311a7e36d92c88847108ca4e4005800a24f234cc0050ef51a5e002958a821700140854691800a1ba2181c005060503f600280fc8d0f00143e94663800a488a32ac0052549193e0028eb282f700140bd413b800a04ea326c00522fd190e00293d2810f00140434185800a061231dc0051b35043e002810e8c4b00143974623800a3f0a301c00527d517ee00294c68bcf001466a45df800a25ba2e7c00528cd172e002945087b70014a244373800a4f3a1aec00527a107ee002878c804700140114199800a1aa20a7c173025207ec3c9814f06360dcc46b88d31126233446f819906ba0af41ed45c78b8e0accab945c7a4360adc88545978b2e4eca2d9c00527ea1c2418145b185920b2c8b6459785920b2c8c642db85b648922bdc22b044a089c1ad93ac8ae708ac11282272cbe463a2b5c0e5044a089c120839924051436555899b0a6e2a92285c50b13a60ec453b450b874a0e644e742818afa0a02284c625131d11ce13687e288c31f3c65444538172507a213c30d27dd103e420840e88171e7c20543dd9d420f7216fc72705bd10764319418882b3a5c07244139e7e0392016c08d16f5000e01680028823104c677440f8e0a1f9a205c69729e10fd60d191ff244e09dc835436b8d4a1a4c4b942e79af648c20a8c0e5052e29ea071c0e504520dac2058297253a039420582e701c6) (q (ReplayFast.packedGroup 6 0x224c0338a030862026c37a8189286a14ac546816d03b6354c14c8a8f0c2e215c33e406781ca02dc07183ff078a2a3c540853d2a79014e48187df0249005600a920700a60c744c8806b138d014e00a8053082a01d200ac6f10029007e27d92fa802b04c40958049002a00340a183cd00ee049c0a4801f0bd227c42a0867e803f01ac0a1805301ca08ac00f822504520034033809d02822634094814d05ca15ca04ec0e3085210bc04e414980a6038c072822b003e0894114800d11fa01d40a0842f036e0c244c187651381049e006801500ee014c07289f5024e26f20a1c015001a050a098c131044e08ac1bb8015001a01dc0298049029226f42f789888293052403589f50bae27aa0a4c0e301ca08ac00f8225001a23f403a814103760c3c3088ae915ba174c5724131802a00341e081428257014c0728015001a266c4e98077024f01ac184807481831e6c3de4067872a038c1ff83c11336262403389c1085610bc4cf814f1319019e029822b003e089400684c90eca267c91c866500cd02764e084c9133d01e687e912b068a44f203ac22b044a049a02ac22b044a4b9491383452595014e029805500ea12fc0298131082901d60b9805280ab012402a80e5061226e202ac5410255014e02480e30d4a1a4c029872500aa04c4a408785018201e42a089b9013a01d4572407981c61a9402a813129021a4c3c2805300f202742f48ae8813b038c21784fc80f3214407183ff01ca1a941128229290212fc7d780971c7501d607280b701c60ffc2a08b3915fe213ca9e40558d62015403c8991002a00340ce8a2d00ea271c1cd87b900d6427203cc015044a089c00686b100f206743dc81a30a16489a02ac22b002a089c00681490d6201e43dc809d0fca0154550409d813a1ee435841498092014c4c88a350292292c42580e501c60ffc05b84c48293038c1ff88070ffa4fc42a08a450d622a643be88c0828701dca174131802a0894113800d00ee1ee414940538a561a94349805302621e2471f87848263038c42e867f0cee22ec404843a825f2174b06412b81c61a9400d86a10e4a218406093f10d8219dc09a863f03be23da029c52b0092014c39286f10181015607282271731014e2958049044a089c006872501821ee402a805307ea14fc4c8409d844a089c0d183ab244d014e0248725148a014c04e83ab15c9030607186a50d2652048e08784813b29144dc8049001a0154358806d0f724272029ca4500921c9407186a5044e003443193f1100e52041b5819d155601540d1856a8093014c024809d018204aa093d06b2b36426a060c52b018219fc56a40c1803614ac00f8015001a14c433f87c2813b027402480530a56240c095947102490276024805302560124072830f024e0304029801f001a3044097813102862bc404e89e3028204a4874414390c214ac00f80150036003429887b11c7e19dc58286170c7e0fcc0ba8afa82632bd42988b08825f0394187801f001a15a409881490d4a08ac112919323720cdc1a291bb06ea1ee4b1f41278092049c029412b82562bc429b8afe825714c429e8b0e818301240608052824f284c2988a0e824b1dfc1af40c1950a14c45404049932e03044c6814313820394352822b003e089434982270452003402486f1137a1e144c481410eca04a409391a90299012602480e51352014c1158015044a006c35082270d362644092899f0312134c20a822f245e47fc2838241245a266c1bb849e824b0494097899a824b2644072822b002a0894113800d04820c6c942920100ea2602060c04901c6039411282290852267c4cb8297018210548d889908183030402480e3132e10a44cf82110286270402986f11ee226f41e084c90a1903060248863194e014a024c0491342050c4e089a900a614ac060820d0e3a26e2060c9a1109605fc4cf8189063e26d441388330182185c30e8dd3137103064d0884b03fe038c1ff845711da2554b0581248093263410389a1034226340a189c1109603944d480c100a6012407183ff088a006c35084cf134a14bc4dc8989025626b431f89b50a1205d44988935122a225447a88992d7e058422a412b9822269430b898d13821a4c00685690256121c32d8e5503121c3c208899e834326a4029852b134a14bc6ab89b8828726a4029852b028626b471f89b90a5e26920a1c9a900a614ac071801f0d26006c350800d0ad2133c4d284870a5e26e4a388c49131a30440a189b5131204ac31c8e55096e202c8f8417f81c60ffc07281ff052e130c22b41718a9e1702097c22b044e0ddc0ce89b11312176c4de41278456089409480e7a39246e41a2919280cf05041ba405381ca014c05b817100ce06ac07183ff025e039c0938a0b10a254f450741278416038c1ff80e5024e0c2404d832d10f624fc47887c12b622bb455b87d10c01039e07183ff161e2b1c5728189165e039c57f412f80a605c403381ab01c603940978ac7143e026c0c4842b03fa0cb45978b3d10f205d414d944b28d104be00d8067001a02a4072805302e2038c1ff82250452082c0978a09061206242158a1b144a0a147dc412f84160394093830901360cb443b887910f62444a25893f0f8204bc55e8acf158a1d9cabe8151096a05fc3198aba82ff1f3c07183ff1a9a06840b681310c26191455f412f81c606242158b34824f) (ReplayFast.packedGroup 6 0x54609581050376195c18c834523f2166c80881f102a2505c00981ff094640620f8c12b020a195c0dd86690cd6196440582d72075068609581050cd219ac457419d828a3f0477981a1033a014c79641a19de605147e0812b020a19a4336859d0f72243a0a2c12b020a06840a28ea703e239f40fe8f7f0ea2011c773834b1f0e2024364859909623e32023c0470b3a556a0fec1f1034204ac0828339066a3b9c32b8f8683e320b40f18395287e051475381f503e220ec0fe821701f6088c1c782071ce63a94105816901ba0e5c5a6420783e20e5441d838f034205147538339040e39fc06e8163169a0e5c5a84223828a1afc11182830471088e0d0875103c605140f88395105a50fc35f883b07224ef4197800b0de24f7210bc1a10c120512105ce7303c60e54416943f03ea19a43368ea501f603745d48ba70baa2d420fec82d03c60e54a1f81a1028a3a9c095810503ea19a433680470b3a556c0fe833508a239fc10580fb1d6e03745d28ba90b922e9a105c12b020a1674334866b123907f6ac2812b020a16741ca883b03e20e4432b94fd1d4e19a4335891d1d0e20b40f18395287e07d407d8ebf01ba1bc45cd41f9872e50fc5fa41a183c607c41ca883b034208fc1c8882d287e1ef49de41a1828a1afc0a5956505063d9c1a98ee0828b04ac08281a1092205141ca81f10cda20ec33781f903fa085c11183490416195c7f183910b5e53847ed4223825604140d0849103f205140fe8217069e19b4337823b29c23c242d78efa83fb19bc13b826f1e8239dc2d7908f1e6907e60a283ab07620e54416866d03c650fc62a41a1844606840fc803b072a05141d883ab076620ec41687bd03fa231a10bcf410b5e227a0fec12b020a20b40f181bb08c6316a0fcc14503f239dc13b889f02560414111848f1e820ecc1d88395105a19b441d87bd2ca507e61a8827d1d3d05160a28223025604140fc8f4d069a3cb40dd8217113e123c7a081a1072a20b4336883b0f7a16bc3d781fd1cee05a464141f9828a088c0958105042e0e54416883b06a221fc3de81f90b36128c80841fd8076231a0fcc6690cda243a0d0c1f903fa3ef20a2c21702560414248839503e219b441d8251071e0e443a8814502460d3c1008f41113e20240b385af0e622ff42cc8289034105161ca883b03e209441c7812b020a051476e859d0cae044c4028f2d27363d2416c8ea8828b19b43378395107607c4128839129c20e3c3a8812b020a0d2412981450e6216742cc8efb09463be20a2c12b020a1244336880904023f6c7f1859d0b5e1ba40a24253869219b43378395107607c4128839129c20e3c09581050512094c4048e8709563f6a129c75102560414398859d0b3206bc77d4251842e19b4337820b0476538423882511df612ac7394251842e082c11d8471069e227c120c4ab1ced08ee770834f1e35085e1ca812b020a07c441d823f0722085c1008223101208ec1a783371dd61aec3a8878b065e16640098ef903fe128c77d423b872a20ec0f8823f0722085c100812b020a088c4048edd06723c943a8832f00261cc42cc8f33044f07fc112c4a31e69088e1118f4d06a63b72111c34f06a23c5a10bc395107607c411f8391041620b43de8395107607c411f8391072a20b40f18560841b04ac082859b2022128c291901884170e5409581052756195c3578f25066a3cb2103c6091d6d080610082071dde0d247794207869e0d547e042019e523b741a58f2c83ff19b4337849883fb0d4479241f986760cdc7a6417f8d6e0d3c0bf41d9873637720a0c03b028106760ce8fef067a3ef20d7c4ab09463a320d5c4ab094e3a520d0c89f1cee1294799419d868a0d5c7d241898cd619b4098848d02863c220bfc47d11fe21920bac8650d6e23fc23e417382ca059c741416d9f6216bc7d541519db20d1475b412b8cd204ac0a88c6702560544336866902c3176471741578dde380462783b51b45054609586170cd219b43358673023a055c0a88835105a19b441d866b0cde580c3be86eb0dca523c40684970e76404c79e902702c20d141ad8fad1e06123424185a082c319b43378db3091636ba0abd46118c6178471141498292333430e8cc682a315342ea814f98d6187463241498c3e18d471c4143a05e0d6c7a0413182623c5c76e83451dd504c66938fbd06863d32095c1490cde19ac09584cb026253ec0a18ff9204a13a439d901a826304c4765873b09e2406a0a4c66f0cd604ac26584d709ca138c26e81490e7604c4a7d900a829320fc41681510e8104ae0958149029e135c27284dd02a33fec47d8ecc829f04ac37f8149203613c476584e911f63fe20a6c0072c99052639d812b825604c4a7d8143204a1374805414389ea138c7fc413182623b542729024826313ec2718eca82571a34335866f28aa13349ff812b201613ec762412b89ea13dc76a41298bba17946334127801251ba092c0390bf102a62238863230102761ca828b074d01d636986bd173e126c87a8bea80cf06c403f40538d7e08ea024c6b30b0e13d43f0874912d9006e36881570b81005600a899700a6005402480e3003608a400681731536019c53e842b085e054450180a901364462033c0e300361a842278067109e214405a8a8f0e4a0f142a08431025e06242684067889e039405b80e307fe08ac1148ded11e6)))) (q (q (ReplayFast.packedGroup 6 0xd3c91844c3816a34ec60342a7864e0a9c01144bfa4724ec498c44bd9ad635a498844b7a21e575491a449f8fee081a24cc1e103e604021b4c36915d2276c1d48aa082bf20a441c8740822f045c0af4491869e0d4c93a437586b60dd2247c2cb0572487a227c4a707de113c24683051a8614cc6a3448d9aba4c0a23ed5e908f10dee35a803306f511e6af592e288c7369c61583a11b190c0e1ae85c0828b0c0c0a24455855a1154a6c4457ad0a5a8222ad5b50a0617ca227ccf30a6633e2173c97905cd1116aac80970b8e48c415e92a2882b0804197418b8f9e062a208c44908020542185cc59187a30041858c1887ef17642f58d791bce34bc1858e0a87e7111c431820686af0d541ab91c8866f0fcc1a7833723a50fce8ec834326410fbe75a84a71d710f6639a85350a7e348a1e3c5bd0ea90f1633c867703ba58421c0c5950c090dbe1d083bb1bc50db610595ce86cf44c497b84db25e90d7ea7d8f4f01fd0d366dc8d612616135497d43498a864fc21a3c6bd0de50d061f19408823f018402e81488193047c3ad81908117032404596d6866b1b6423887390c4606643d08150865b111c10a828b018e0cb412043338fee1c6a196d515051650f4393844707d2024c14c82af0f6a5362190c44707020dfc14c831f81260522110c4470442083410086a2815302a40b48165232d02a6837816720a9011e02380a8863b011c3974125808e049218cc0470d4d0c3e023869e861b011c35442f1808e1b6a177c0470b650bae02390a285cb011c1f740d5808e035216ec0470df50a7e02385648537011c3fa4299808e238a14bc0470bfd00160238004825b011c0964285808e0cca0aac04702a9094e023916e84a3011c7424241808e4fea11dc047119d089e0239180844b011ca5e4223808e236210bc0470bf108360238d208417011c75e4207808e3c2a0e1c04703850806023957883ff011cae2410f808e043a08cc047023107de0238daa80af011c02b41f5808e4f2a0f8c0470f99078e02394b0835f011c7d141ab808e51920d0c0470b9d062602393f482e7011c9fe416d808e50b20a8c0471089052602381f6828f011c8c09090828b190c3de4143808e1cbc24d4131808e1c142d9412b99ae0522082c0391135011e02384ad008e128c082866f211e404c3378105211e04ac763873b1f1e0b4480b412b8a360412029c05905125512023c0471e9e0412023c105008e19b4337829f1fea014c089c5d10bd630aa082c11302563a34291810503563a4a095c4790946050a082c1f50cd2078c3378104822707d433481e30cde12ac25981430a46404c082d4fb10cd014e02386690cda19bc6dd848b1b8d011e023948f028a014c2918f3480a7014c0a2852302623bec1ad901880a7014c0a28113025604148fc859b028505160a28053025604140d784ab2a06166c0988e9f06b639ca0a2c0530481050e2918e9309623fd2029c15102860514098805303123c5c2b78f4f0b4e051a029c11300a604ac082866d0cde06ec01d91f9118e166c7d484a3053e3eaa0a8c1450226014c09581050cda19bc0a881bb0076231c0fe849902d905460a181310cde06242d7908f1df5050e0a281310cde048c0a1908f1e9e169c0a885af20320d6c79a4151826205140a18571028f19b43348e4d0bd631da098c131008d044e023811302631ee4334866d16c9044e0988053025604140a38f4d1f7a3fbc1aa8f17022605442ac8e9f0962538c8084151828e04c47a68fef06aa083478b414782a2014c7d281311e5a0d6c77981130256041433781730076423c7ed81470b36128c7ec417382a204c4796835b1de604ac082817329c63f620b9c15109623a1a0a8c13106ae0544799866f02e6423c112417386ae04c473b815109623cca0a8c35706b258cc76e4145825604142a48491091e0622098d48f008f05140238fd502623f041ab83591e52087c7774131828a05cc7e881511ede04c41628eba826305140988f2900a63e840238fd506b650547774173828a04ac08280471faa04c4794835b1dde06ec0d04151828a011c7ea81311e520d6c77780531f420f8c0958105037620b40f1943f086104c60a280531f4220fc0fa86bf02620f8c0a593d50506002418082a88263051435f94831ede051475d82b71f05037600c82ae808f051409581050cde011c2cc8fc701ba423c2518fc881bb12c47414047828a19ac33680531f4212347e780471dde15c435d875102560414334878b10120804753817318f6174463b4047828a014c7d0812b020a044c40280470b3a4e6c7e88f2905ae3aea029c14500a60d0419f833d02620374777823d1e5104c60f88f1681bb1ee41ff882d03c60374146884281bb1ee409581050cd219b476e859d121d014e18c814500a60d1c06e8fc1195a3fbc3dc828d105a078c42140dd80a60d0c0a280dd1e5205147538e830a4612ac7e440dd80a6523c1a18123063204ac082813110121ee435d878502a207fc75487b903ea19a433681e31cee059479080fb01ba06765ae8b590ba62d7a0a8c12b020a2024334866b037a1962029c319028a04ac082819d00a63bbca4781311012305c3dc86bb0b321e1477c815103ff0a440e54151896239ca029c14502a2014c10f8f2880a704ac08281510376014c8fc859b1e66089c0fec0072a5107c67ea80531e99) (ReplayFast.packedGroup 6 0xacc01592b9059245842048181022f12c48634061811a07d40d68061021d00ae03f80e3022e1c04393802b0a961ae439c817d27da079c286417d8e761ce435c854b0e4e1c0422680e30db20cd40cc81f7065205f4057402b80fe1c9c08b870105920b1c071802b29ae3b5c9f6956f222e0a8c0f381df04da55d435c87390e76096c0fb81990daa1b5ca1392df0a462dd418a8d0e805701fc39381170e020b24163844d01c61ae439c86d903320894100822722c645048af871b0fbe177c0b988110f4211c4824802b04f617342ba857922ae538c877446d8d721c0439d8289066a1036a0282ae8573075c301416b8c86068208bc2b3058e01fc0b7840d11f64acca07932b256a1cec2508960808b0114056407f822e05ac15c8447287a55d4431957703b6146c7f085072b56246404682a900fe05b4236800b06fa105228dc2b92aea076c43180e30d721ccc2838701055614360fb81990daa070c38d4507857250f4abb816b015e11d21bac8ab0a0e050a15cc2b9059e0dd40b581171fc20ad491089190d2a1a34ad58f470e1206ac379829109e341f425894fb24cd0ae60b5811706ea3f8492e82b9242a246434a868d2b563cac38481ab0de60a442af44cda9f649521bac16b022e1cec1ba95b711f62584266850d056a146c27844fd81c613f228dc2910062128490c450d82d60dd447d95b7099a1cec4b0850d095e41c2286c16b06ea56dc47d84cd0e76258408b82910062146a1bac16b08ea56d429781fb001200441ba8b6a8a170114158450782fa573a271c2b5059e488223ac475056a0b3487d44cda4aa0ad490b42a797420c1c5c1416b822e0b1c15982cb059205ac1534409a9f64d620b5c2c702d61024adb82b311f64acc39d84ad12c11026163840d2b6a14bc004801103f60dd603d815482d70b2416582b3058e045c0b582a7a5723fac8b095ab12321a54346870903561bcc1488531218d05ae153816b28ee0b24163840d012a56d42978091222e09b439d873303f6457445683d8854f0acc163811716d60a4414381fb081a424c47d850d256507ee39995b50e021fbc049825a82d755dc057416383fe573a08bc1fb022e058c0b5855e83f705ac08b82a702aa3f820b5c4e3012a058c08b9259054e1254266837503f656ac48c80f508121a5492d8fe524ae141c28586f102d507ee27181170a9a3f8208bc4e302c60b2c08b81fb2b6e431cadb853083f7045c16482cb054e058c8b081558e7603fa08bc2cb054e1254271809502c613341ba80e30ac23aacadb95ab1232023407980f501da4d8c204869505524d9c7f2935f0a0e142c038816b03f606140aa811908da052445981168ac30b2416584e302c645842a6d5b50e0200240088093055601ec26bc73304b50a9e2718163054e135c149854d0a5e3f842afd07129f6156625892548a9b14bc16582c922c2431c2978531a9f64192297c6d901c656d438086b90022024c155819926961f541fc42a789c6060429784d709c60a9c7f0452f89c614bc0c0c0390561016601c8059030114be0b184e305960b2426b9161054f56d4380809305561bc41534523a2b64564283915c8a17338468741819232023434a81810551138e2858163242a0adc88182b924ba23ec92a908102c6142c90a82b72206138c07a925b0572497447d84ad24a9138e2858163242a0adc88182b924ba23ec92a84e30a1a41c2271c50b02c6485415b91030572497447d92550e661cec92d84e30a37128492b450b82c60acc165840d257223ec959850b0962424a285c50b02c60acc20682cb257203d44b088fb095a4aca285c1630566103416592b911f64acc28590930a1b1cec25789608a170b2c0b182b32572103447d92b30e661cec4b084e309424ad2284c3ad076a3b7a27ec62307f5058e16382b5059e0b340b1922121f613f447d92170a1203d425890688a1323ec90b84ad243513f626b86f109f913fe0f1826889fb0b3415a82c702c643ec167922101b21cec90d88fb242e128490c84e309e312bc83444e38072423c6e280ac88a3526c057416381c6058c73c87010556114426987d10e32190c0b944d38d721c6a228c1630e020aacada809301b2038c35c871b10aa070c0fb86d50c050a9e06c825b81c61b9c35c873903ee06620b1c2cf06ea114416383e11e8e138cad589190e12058c26b849509a6216cb07815119ce1e6c2e88d1282c70f8404682a912321a54ad58375058e0b3c04a86f102c612540b5829320fa096c022907684b70b3c163927107c211440c080c504b60194030852924da0a9c1a5c1ff01610a9e07b92730a0e381c6ec83a918a10606071802304d20604193846c82d70234154891901c600e4038818502d611b20b1c3e1011a3fb40b1416b854e52420b1c16b07c2023415489190d2a0b3c1638f4706ea038c149907d069605e40b191a12aa201040d2846d023e0a9c111434b87c2023416782c71e8e11440ee81df03ea46841a588ca82d70f8404682cf058e0dd4a4d955102d6468483e834b02c62d2c1848c0689c709cc13f920d00a641f226bc2ed16d5134e269837586ea0b1c15a82cf059a484c92895b72201134e24a969b2d325a82266c37504f209cc13f920500a641c21bad24b05660b2c16492ad269256dc8a642db86ea0b6a265c6ad08c5131e1ed880c86a70d3c1a99238898b)) (q (ReplayFast.packedGroup 6 0x1bc406c863d001e01c437880d905121fac753863d276e02543c388ab052257a432acbc70a1118f6b07873b0c6e1bc406c82890fd60a4475386ed0c7a423c51f8787012a1424055463d8e761264753802b1e9e188c114862f0e0205cc3318b648c470acc26684a10889187e04b94010c3e2f94040461f80724e9ca0086551739142628496810a5d1816b078b64860f04ac302861f0c460c1c31e8cbc8cc3174462a465b88763d8c052864e8caf0e74604462f8e1218ba32ac95b00ad18e67e98b64823300e404780fd06ba04642e14185830a0d740a4448f8fb655b2159c48f05660b2489046358c6a4ac415992508c6b0b2cb1046339b4a0c545c9412580724e9c092423b847602c2316c2252b4d17b62f6862c899b133415982c9223d18be1f582aa891312242f781788bdb12242f681788c5b257c18a95c68c4737fc1838d668c3f384c1838d828c3b07840f980fa87fb10e43a1858d07f9158621d84310ac21c5c12381c28c27215421d461185520aac004868d27a9183e42f820c8c1b0894a4242b7856e415a302c12b194a359c31e8d828c030c7424e45ff800e4e9c08f45f9823e09822e7c02d07d2173a2fbc2c92b491786003801115264f522e9c20f0381173e0f182228a231444165952c8adf1fe42b742e381ee03bc0a4419d887e0c4c0ce41af90aa03943fb81ae81cb1c9c17180e5089a1c5c42a87190fee173612381508b931b8c18883131751017602e82668107004404145c7aade034c190c45b064116d642c96ca807b1c9c226802b07a20e9caf494d5007a4adc18094d703be085a2d9c0bb282d16c65f78cf90baa33da2d7c72705c60394226885b0c8605422ced40501f503e6a5980f9071205222cdc3a11a15162e3558d3e8b13078c133401ba842006a266d695242d123e88382b724310386070858b0b124e0c165926881c3123c266939281bf037c070903f056641020eccda903b231622c6c6fd0b0f1f540cc4083800e020a2bdc1d70f4606622abc8fb290216aa2a9c3eb086514be6ee852f1c210a8e2d38d3e82430b8c072844d05460fac01181510242154c2ab87a88aeb05a40b390628ae746240b3903c8ae3010c158456f900605422b5c3a905a2476a1d4d189208d0dbe1b783a91bad15962b2949302ca0adc8234565a1da0adc8d64563861e126a2b0c4310876200420a9434848f1e943d08198833b091c0ce455fa36a5b822a6c70702a102160428b648a4716c4ae0451ba92257a2283c1d7297d135e05a8c290bda3702267d0f721ca0b448d044cd8b1a162c9bf4477a2a60b24926445f8fde0bf2167c70103310b36405843a810b0b8c072844d055e0d7404242c787d2024c454408587d20522015c02b010a052a15ac0431041021601586890abe021415a93af0d7e3a9c141828d27aa0b1c003800900160ab434a8709059a146c26684a50a9a148c455849d0a2e3f4c26781db08be1022166c55f056a00ac7538689059e0b348b684b120a10ad6042855f00561a2436293d5001200f4ada82b50a0e12c423b42b58abe021401586c527aa0024ada803d0d120ad416690410962447a042c55f00561a242b084d70a361afc753828327aa1334ab7800711561294291404f809e02122b0c55f00561a2416782cd09ae45b435f8ea705064f54828956f000e22acb3b44d780561b149ea80090506503c9f687011152079c26b455f8056156635f94828a9b00ac75384cd1f9a12bc344851a8a6304ec409452f87523162291d35f05a2456228dd35905a2455a286d047229e12948a843c780c60f1a081c1e103e6040a285c2dd0e351426183967b1aa20e8460d4507a2ae0adc95944f186ba3b8a271c71b0f96066214dc2dd05361c6a267cf15055a0fe434e832e84670c0434b81ed012208cc15744cda18e0b448244477a1260adc82444758dc225d2204c6f129210b1e16382cf059a45521c3c48902f22e441dd85092a250b9611f823504020e1c16e8198854f0a9c18a83091ab10b1e8a682d1269107de04784cf01621a54a298117847e08d40a48373044501fe429880e805700ac08b82c703ee023403f8409059e0b947fe907085cb00ac08b82c703ee0b9420482cf0a161562204c11700fe0b1c0fb808d005640040158117058e07dc172850b20ed05ee133817b06e60522172c11700fe03d4015855f022e01fc07a82c700560b3c278407f822e0b1c0fb808d05ca00e403f80ac8107004c32a407f80fe020ca6b42f5a9b20aba041c11705ca00e404142e5858e045c01582e5059e41c492d84af09990b9683e84b324e50b1e08b807f05ca535cac8873b058d0b9639d811700fe0b1c3938ef51fda545407981f4858f045c47d802b20e5096e0d981a9029107de01584e308ed018604680612aa107d63938ef50072195422680e305ca0dcc238417d8922467a08bc02b1fc21cec08b82cd00563f8403f844d01c6442c0be91051e9e40fc254910729860bc4292417d8056045c166910b02fa12bc81f417d8056045c166910b1fc211d403f844d01c61c9c236956f211e1284883411780563f8439d802b00fe05f4ab7925b03ea045c83841f5a11e3d3c92b84a124a905f601584751fc201fc22680e305ea11b4838873b022f00ac259925a805701fc0be94d702fa0b2c163802b05924584204811701ea0a249b3803109424d7a0bec2cb058e) (q (ReplayFast.packedGroup 6 0x9ec26040e184f609d490540c580560094070844d018e315ca6b9515011a1b6406293e50282083c0d380a7041605ea0a0c0e1089a0314393802b2a2a00b40d594d70db2031c01295cf04ce0c841e940eb888e0234ad5829881c3031401294590056038435c87390e6603ac3da88fb028206f40db873d066606aa0a0c0970b66020422740eb81c21ce4012802b01d6111c0e440eb8c6a0312070c0c5004a51640158413028253ec07a873f0e6e1444333844706e61ee43da844f037a06dc2d5855f01c20594075444f8dca1bac69e8411034210e21b9c667088e0504062802500561ac422780a5034e029c1718373079d113e0a08025039615145b28667088e03bc07b80c50056573caa283cf02ba0ddcb2e81488283104c062802528b200ac4bc8667088e085422e83492c1e05040db81a71816157c0b2851100ae337a0a0c413004a5164062866712d20364b0787b916b60854015845d0692111c4bc866f19be00c4732814100ae1c8c227466f88260094a2c897909661442333c0252c1e115a31ac02507a5104e0628025005600b475589192b5606aca6c40c585160314063844d004a104c01586670c6a083c05281a7014e535c336c6d9023e05ea333c0c70d72242c39983012a3e532401685ae8c6b0314012802b0aeb1134a8a94d70e4e00b404686d92b9e099c2ba873f02a208341c494d925160b8a2bac6132831127e3728411034210da062c025005603140db80410162023c3c395cf29f65014455849f0ac31cec14a449f805603140db95cf004a0104058808f0f0e22aca0294fb28b2174a062c025005603140de948b08ad03160128413005602ec062873b0e661ae4adb835d088710c4224856086bb565c19441c98d725364379849f0e35031601296a1018a51642af81670c69031601296a128b2023405880390bbd00963378025042a0d7414880fb018a40342238b8d1cde03fc0e4828d0dda1cec45584830cd90d7601581c9036e16ca168c57305a215d20e4c35d004a57e406c8215088e00ac37386ed10c60a2cab8828d0522072407f8b8d201a03ec39d854501864fa49db84cf045218bc04a82ad025a1a7421584290cd21e14aab85970cb20594333824d06b612da1fec2270fb90dae35d82250f090d7601295f901b219bc015845d088e0ff4a3981bd29f6522c1ae862d0ffd0d7601295f901b219bc01583fd037a522ca7d80a7034e0294a39844712d22d94171835d06d61ffa1fec6ed004a57e406c866f050e1fac1e0802b08ba0a4422384430a8a522c00783292b6e202c1fe466797ba02d2221c02b004a57e43338439088623ec403880b0ffd110e012866f0522085422186e7051a53ecae7849b0ba5199e0158025085619bc14886ed2bf2036414387eb0782117422386670e7656dc19483fd817634f420a83fc8ccf00ac012842b0cde085437686e72bf2036414387eb07821174223896929f603bc05d8d3d082a07441518b650cce23bc33142a39a7a074448c83e90d3a23bc0a486690b760a8a337c28b004919b62fb93e88cd71b64111466983321ea40f881d10871195611282270b4d193e0b284b1099e120c29145df81520b2c2ba91da8ba7498416590d48b1b20e441587bc8b0f2384a0142b98dae095a0e8c44902a2022e0b68586804b1bc4b078b650572174c01294fb005606dc0de873d014a074407680f300e2022cb0786f10c9e1a942abc5571a7d0ae6378960f16ca1b9c0e880250de20364045873b00e602c46e28fe50572142641e81ef0b890ae60e88073004a022c05d8d3d0de2036414487eb2b6e00ac9a186ed0ac10746045873b004a53ec37381030572074437880d9050e1facadb873b0652040c376802b1a7a02ec2b042b981161cec081802529f6174c37880d90dce00aca17829301fa07461078d45052903f639d832902062ddc1b694fb0dce03f424e829481fb1ce437686e701fa10e42ef82b881fb163433481728117583c01285d30de2036437686e703a20a24148807100e603cc07a80ed0fd61d048c2882901fa0294045865481fb036469e80bb016203f4046870d16ca18d44a9850883a3583c01294fb0ba61bc4373802b03a219ac5b28431041e06f40db81a708861cf40a18c148cd7583c01285d30dce1bc4015942f052608fc11a866b041e029c05281a70886047c4558b65041e08fc11a8f110b96031c134466b805610c40e8d60f004a53ec2e986f10dda1b9c01581d11a7a573c21d866b10aa0a4c1a483cd11562f1a0e8c02b037a06dc21681d10ffd19ae06c802b2b9e10ec0e18b650cd3198c3d38269054a5452333c48f19b234fa332c58d03ad195632a8b81045218d2045d08f0a3e022c54a85090c6918f683982cb0c7a433c25690dc8c7b12c425993788ba71bb4a4180248a370db4455433385ba0cca012c6f10c7a03fc39d8025018e535c16f8283050e146a012c63d01fe150c39d86ed0cca4fa401288ab000e2414183c4b10a45009631e80ff0e7e1bc406c861d00561cec33293b70c5e05442a28d3f0ad24fa48068b8d0dda17dc48280090906009415484cf07aa0f8c0b28b65095617040b885950b1e165ca5d85d303260c1c99945f78a4612942fb8523094a35c416591748ccb18f407f85430dda1994b3888aa8ccb18f407f8689291e151439d86f10caa143628682d1269e430c25293508c7b) (ReplayFast.packedGroup 6 0xa520bcc02b004a00c43998093089a1b9c378873b212a355c39c86b9002a1c0401682310331024e37880310e76009401590951aae024a0a0c1ed27ca0c02075c6eb10b61b943da81a1082210ca062c0250b920f6429f853306222e8a018c0c502f2217c0a0844d01d600c401280150056013439386eb0dca01f40a593b727d208849c38b7b03560544af4879b02d209fc0c0d5db180105e60758181276e03640628141006200ac0268179033a086c1e74267855e3b5c36c93868437171ca618f10833b03ac0c08025006203140a0807d27d20134af4827f19210606018814a82f300940ce40c581d600c40128213030201f406281788303031401880eb03020f4c23e4181818a050401280310e4e084c07583a702d2059c44493e9298a133a062c031042603ac062414181d600c40128125028201f4018814b02f34fa4375864e828300c40128b6f0bde0496012821b06260c145a440eb8062049407581410302516401287272a22503c03e94fb03ce077c0bc418180561134016872703550506018802500560494075814110be50fc033c1df10be005437586e50e4e54449f6822100ce001c982414181d600c4a2c80250056084c393807d1dea2f942ef40eb824a00c4a2c802500562dac03e81810f6a3c141e180eb0abe529c288814102ca086e0128bed06122d1a092c1250532013406c8ef50056099c22d84470062009410d85ff260a11d414b816f29862f1a10dc0d90056099c14c845d0e820494012821a824b00ac1338299004a00c4223845b024a5164a6c89190a2202bc9d48320853300c41e9826781b200c4a2c8025005606042268ef517ca099c2ef817b0425099e4ad81248427084c18a831317e9084e0128b5106222d1a0c0c031004a2dac0bdc86321bd043647e84b129f60dc2080c44d035600b417e40c5a91e1afc75380c481af0f3415283e3048e0e4a062d56505a101de1498efd290500c601882911d4e0314080886128320a249f680cb1ffa57a437381df22d6503c01592b70de21bb433d80d901063a9c2268025002a00ac03b803b099e059c06b87af0b2e089440481990f060a9410984368203031401882892ade3a9c080802502f50406a078025030100c6062844d0de20364018886100560404143940f27da032c5bd8151009a1bb40128015021a091c152843125da10ca086c1010de20314018804d0799040608080c50062013408682932bd20954204410d80622184062844d0de20364376802b05064fb4a0781ed021a0e2c1f193d500160942086c031018a2184a0c85410d120404a61804d08121432080c025006221840578101005500c60628025021a10740188287043755bc28c4031821a03148b58283006257a49f489630de205a406b85e9187a0e745be4031821a207c018417b8a8e00945d68d6a821b031437386f1021a0a1c9f6956f16ca15dc60a410d821a031437886ed02f60b44ab2833327d105ee01280d70bd2316418a8b5c821b031408682872ade1b9c9f685770de22f1c1e6410d8de21bb4062810d052600ac012821b01b200c40d393f302f3113401585d30c7a530c127873f01a605bc0a4802d0b7a0542086c0250de2036415a80c58de2036401280c502f23a9c14893b72bd20254133817b10c21d042a08f4f054e423c2918bc905960b24086426785220a2437880250056500415483e3080a0a620bcc0c502f24fa413386ed0de20c84430942908fe0c1a0bcc267018a1bb4012948f2aca207c168817884cf031413393e90de20364376802500560cd419088610e8215043278179088e365422d83c1095612c429189052a06120c0ad8007001618fc4bf85971156105475a80b5186630b45a58bdb184a1eb438a8628864300941b983210bd22d7c1848c1a8643009419043738bde01ac2f58bd2866b00ac06293b70c5e1bc406c80252bd20a4c1c382992c86218c92981510f4e2d92199c1692bd10a660128b8f0612130c19983b510dd099e34480c50056523c376956505a2099c7b881db0de20364431874124a6111c3738025002a4f540038335093a22ac28982991a7e19540cc83730c1a33621b9c13b085618443864335804a14345e38b8f0612130c199c65718350b46168856a86432d741848c1885331a1c30a85b702a1099e37880250911082e7538f4f0c3d0316012802b018a218cab186f101b2031443194fb088e00ac01881bd036e51cc1b587fe835f1bb437388310276074421b40c5818a1cfc012802b2ac605ee378809282034254a0340c58de203643a08861012700942f64031815e00960628025005605ec22680c718ae535c39380310d721cec48594ff01fe040419a81af041e10da018c03110b605eca6b86d90e4e5454012802b012652cca028b7b0419024e0bd803128162f8c012832d10b61bac39394d718ae031c22680c500563f7424f879d29a64c149f48007120a17da01ec093055d00c60bd8819018a0094196820b007a00c45e3420b818a05eca6b86d9004a1bcc35f86bd01fe4fa45f185f682f703140bd86b90e7603fc7a78025018a03fc0189457280a1154311417b82f6216c37580c5004a00ac105873704ce111c145814b035618bc9db4267804a03140bd86eb10b6082c2a28456841703fc3a09457280a140c9db417b81b2003c062802529b2115c10a814b276e0ab46a0859c8283))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec222908f178e031e5b08c0b07420eec051852d1bc90216012941a80cf021407f8545001e38eca4782830516019a042c00f1d4e38ea033c0670c725242033c02525364b8c162912c801f019c00795b729ae2064042872704521cec81c80fc810b56dc063808d0e0201cc0798084819f0e3c069882910724f12033c00f0e0239e411486ed0dce1cec39c8733033203fc14487eb0c5e35040eb8d8b16c9003e00794d7050e003ca6b80c705be1bb4145806705120094a4880cf283240e430940cfa7e62f8c6b74067801e535c143800f018e0b7ca6b828b29220a0c23e400f80ce111c10a828b10c60f0406795ab123258b400789690d2a1a34214842b01de4fcc2d982a2819f019c14583c110c6085422380950f0e18bc11480250dda1b9c1488e3d171a403407d800f025a050c6a0842908561a7433495570cb2033c32c8b8b0256020e98084ab2151019e06b962d07d256ac7558067052202543c3862f01be2ddc3a0851b0105037e39f82e302a20e0c1e640d780ce0a4430e862f1c7a03fc39f81510a8a2d943d383cc819f462c062c8c90bde0932028d12b00a24b5a051d66101462ffc62740a386de5962033c0950f0e009403380a308fa5244067908f1e9e055c062834c819f0a4c07f932b018b15145e340a380ce08a475595ab011a58b400780a300e603cc07680a9830a2d92051d62d07c60fa475586e70dda0a4c051882910aa1cfc21d8b77041e0e3c33540a3ac8608a4ad5962d07d21d040e880f705c60e242e74083ac1e20a439f8b7716d1019e37680950f0e00947538283290617843088689171a22ac1f1838b292235ba023c16702d24162018c17d09220d448f9402b896212ac75640258062009403380a30e763a9c22284ad1e9e1332012c0470152028c03380310e76523c22280df0056020c22d80a300621ae406280310e721cec9f38024818b5444a0780cf2585009601281250bd62e241828b788153011c01280a300621ce4041943f03be5444092925300ce1ccc39d86b9002a02a437280d70646111406285e5028a067206bc047014600c439c8083287e077ca88812500ce1594105816702d20ada054c0250bde2dba023c0a301520a1ca07806700621cec015948f088a020c1e0845b0dce1bc422387330e72009400a93e706422d9469f84ad094e133415982f1170e035c02390f50f3e51d40f688ac81af1bc435c948109062414aaa88fc8153028c0188739010650fc0ef844700ce1ccc39d8025002a02a41418445095a129c26682b305e222b499540a98106494c37882930c7202a2062c6ff115a2eb2054c0310e72020ca1f81dd24a61b9c37886b9004a00540548183033102a601883230e72020ca1f81db103e494c37386f1088e1cec34e86fd0e2e1bfc16e87a90d12555c32c8d3f052a16dc2d140a38062020c35c802b088e031405482c708b6090404880a31151031605480310e02020c22387330e721ae401280151ee207740ef93ed0db2066410080c501a7091c1c740c5810602a47b8802b004a005401881df27da1b640ee86b90e02066406280a304cd03169f686d90106013422380310e661ce401280150de2034c1298b64815300c401580830d72536c051c42b0d09020e018802b01460c8c08080670e721cec04180a902de544422294c303be031431186f70cf902a635c870102f21fdc34240838062028c191810100ce1cec01286f10106503c22282870512095406b4083804a00c408080a30e6602a404195988153009400a803102021b9c35c87010332034c051873b09060a52051c0a30202019c01887390e7600ac054817b28fe05bca88844503be4f9c06240a9820200940518f4f00ce00c439d86f10152503c141828704aa111406bd11b01be2e6a054c02b004a005401881010d721ccc37880a9050e050406b845e815300ac01280150062040405181210e761b9c35c87010332034cadf8739089a1ccc11282010de23d3c033829301520954a4896c508ee2d2c29a8c2682431ce4399844d0d721b9c380819904020b1c378948f0506012c461845f27da08cc0f680cf024102a605482c9041715cc1d440a38202019c01887330e721cec35c8025002a00ac051817b02de5444a0794c303da033c36c94c9260a0b94311948f0cbd05ee38081790fee154a0bcc44d0e721ae42d78207299d028e080806700621cec0bd80a302de530c31140a3804a005401881010dce1ae4380819901a61ce42268733044e0894100817b0e761954051817881a7113439987390e761ae4a6180d32a861994960417b82023a9c141956f29861584018417987de18ca080c02516d61bc42444093835e075a033c0310e660094015809302f205ec03386b9299e53241f9802d281d019e22380671ee250e408085ff260906764478313060a2e120bdc179004a00c447d94590056024c22387330e721cec00a807d052a2d5c78290db287e50e43dc87b516da1044175810c82f300ac0128f05006200ac012820b11f61cec14a802b012605e422d86e7004a00c435c819d088e1ccc39d801502f622b40f381ed0c02084c0cc8663008e170a109c031004a00ac84a873b0de2355c34e8556833b1bfc1b180ae82f7050c9fb88aa82f300940bd809380560094049803104261cec84a8d570bd61722049c02b004a00c4049820b11f61cec0bc816f2986) (ReplayFast.packedGroup 6 0xb497384b1213d00b6007819d0e6e01cc0468eab045253ec07780f701ea216c2a28005004a00b40d5815105161e6c0c294d70aea029c0d3866c830b529c0c241f591564e740a1419d800a052c0ce4185830a35ba0cece3b033a0014007885b0dca52cca6b801d03ea060c2a185450e6e3d3c0c481ab02a20a2c3cd847d004a12fc08881f707ee132c18583ab0cc107de0e98bc906a216c20facb7b270e18ba0e9cd1d1a3d06760078543000a0094375819d2986535c9828007120a35b493082d7035f44cc2559042833b1cdc0c1801d001e216c3728545000a098c31781ab02a20a2c23e879b030b0fdc18585d10cc22ff41cf8c3a830700947588f9b05ae3c7a0bec1d306ed05ee5f78bf5075e300a0bcc2ab064a0aa20b1c02525364b8c16192da824b44b497182d925b5003e0078005029500be23780251aaa5262007c00f0a8a001401281cb024a3524a8a80f9005e2d940ae87a705c659749a18393000e5512017c73f000a150c2a2800f024a279c01780f9004a35245b283d302ba500c12c83e505c5049600294d901de03dc2a280731232364ca6b8bc70db24c14afa8162819f033c97d4121804a36b2039c08d045203bc07b854317c601cc15680070d2a126a07dc025091a35b406784a51b0903e60128f691f360afc78f40f18daa1ea2017c3a707a200ba007c00529b238ec0078545000a2d94078832d042a54ea078ce3b003a0f4c076847d07c6500ca4840ed88623f7c155400f800a50ac07a801d1c76003c22483eb07d203c4002873f0e6e5364103815101f2535ca09400f81ea38ec002800e80874e1c155400fa9b21032002c00500860014007828f01fd003e39d800e80e70234b1684f10695003e039800f00860012007c54317c6003c002846f0bc2126c345869512ee4f52063c855101d01ce0028043018e0014007868901da009403940ed804a03b482184a5226503b601282d91ad901ce89882d925f5003e0398005001e009406380ff01da1b2c97340ed801e0094063909f00e612bc97540c79d4e0012039c00f000a1a242a186ed0dce0a3c0399671093501ce012807280e346f41ad92f0800b031c39d807101da0a1ca6b95b7001e001447d80fb025600946bf40c78dda01c49f980c7004a00146c040c781da0a1ca6b800f004a352404a878700e258b475586e7000a03dca7d8375018d03b6038800501da1cec07ec8fb00cd03ee01292eb01f6427a076c0050dda01c407693f300cd03ee25792e681db001403894fb0526150c9958025001e031e03980a9804a35b416a906b245a12949154073a5d2427c25292e680e3001400780fb01fd0016378800480b307d402c4005824203b407980fd00e601c4007943d01c6009437686e705220a24a6b80a92b6e23ec063844b000a3f4c08b823b0a3e079427e81250256050465c960f18160eec5b04125a5d6046497340c78152048414494d72b6e0a4437680fd00e2003c092812b02820514b0780c6828b00947b482bb1e3d031ea1e86ed00e2038c08b80c68283009491382bb253504ae012923105764a8a092c8fb01c600949758f8525ce045c847811989424ba208bc0ed01e63d643c381170232147a054c28929ae048407680f300e6003c07180251a923aac046962d2c1e02a2090c00f003a040414494d703f50406012810102420b4c160920e824300941d141179eb21e1c28f86ff0cc5024e73c809282030094aa540fd801e03d407dc73b0039037e01292db225a0b4c91340558e2e1c641ed85cc803b00941f09229225e0b5c977400f8de20074007804380861bb49ea400f80aa003c052c35f00cf00946c0400f80ce1b9c376801d001e1cec2a185450e6e53ec39f8b651a7e029422380df06d603ec0de81b70b5503ee1e08447017610e42d98415091e336206fc4471a7e2d94a398d3d0b660f6c0eb81990e1a51542a786450b45033e0128d5e814b03dc07780a5079a10ec219815d03fd029639f8737050e0f34225815d0f4e0ddc17181c31b41019e02a806716ee0ca4149823f046a50bc14586e70dda0074007951506da09a405287390e660b941c780cf10621c5c49140a580aa0a4c373800f2a2a09a40338b77047e08d4a17801d230a181414586e70dda1e9ca0180df0876500c05280a700460c9c21940df90aa07c41a485632d91019e02a8293285e0a2c37386ed003a003ca8a873b0a86151407780f70e6e1cfc5b28067035e02940d380a7022d019e11f823502a2198c3d3870d09fe001c0fb40559d4e583c148800f2a2a014c31c801d00ce1ccc39c829105161b9c37680f5004a015438d86ff0f0e037c7c080c71f21037e38d86fd0d3a1dfc00e80ed01e601c40a8865b0f51015603387330e72007447d82910dce1bb407a8025100e1fdc06f828b004a34f41b480550ab63d2c97040df8e2e06641188f91095a182a033c291001e5454029801d01da03d4079807300e2583c01782e705162d947e98369018e1c941a48dc5105e172c058402f804a00ba00ec06702aa0074aa0806681a7095c13440c398d631142648c36812700947b495bd1d610076033800f2a2a009439d829100a61114145801d01263d3c0698d8b01860094340815701af0d9c27684d52269024e148828b0dce1cec31b84990e661ce43768f590f0e17d428f8a3f0dfe083c1b480930331034e0128291003a)) (q (ReplayFast.packedGroup 6 0xa6606f80e5070a1634173950305d203dc012829885cf0e1449b82e685d3216c10642e7803a040438084d2817f18ec29040bda3ea02fc2bf80bc85c7387c70c85db18bd0b7e69f817116c90b6e34594e6830b06148c942d397e20e5c5fa42d18bd62f5c5f78bf3111a3012165c3b112c90b265cb8b4b0baa2e5215dc2bb184a0edc6d142b38566489c8dd835b25c90b1e1cc8c3e840b0d54102401f858e44c400f92f8858f0b1c27a84f722750b1e98a84f922710b1608881c885871c2c0e442c19c760f8c00e420586864b320e4c1c904090afe1d883ab073230d215dc3b10756313a15bd22723760d0c96542b58e061532159c35323260d448e4418586b248e20bdc4c523850396072817b030a2d1468b4123841a1622038c0712451039e09180e6855b0acc15a82ad22750ad627984d922690ace89b930709ce4c42156c4db26150aa61db839f188107260e495832275072626f84e72261067e0e480fc82c3067c0b08c66854f04a410942a3812a38ea0e9cbf91a020e8468740f781ee074c6ed83a51035078e0f18cfe85334db42c0857d25f10a5e2a882e90b0a4c5a145c63b0a4d09de5a98bb50bb62ec2139c5ab0b4e18fc2b342719b6636dc2ea8c2480c3590c030426f90b61042133c597097d097620d86f484b319142aa42418e4209020ebc0251a91046e08d85e68163075c05842578e321c5c0028015033100b611f802c84a715e42c94247885211a2120c861090908ee6868bf7075a33c206bc0d706ce4c1c2709136846748ac97d82d7226108c60129193238e0b5c87442219c4e385c29b8bae8437001403e403180624d4a0f1d41d03c5084e71385eb18c1083e27a930e8417082c89d94ed226d082e10592f709f24c42105c4f309da4bea0ffd0bf04f649320fdcb8b0bd65aa20fbc2270b85030e0618c6883eb2f9c29741d983b207d46178397187907d61d083ad1b1d03de07b8bfa83c7313c1cf8c3683af08d413782731e3d074e1db839f187102c6058823481fb03f462e41c98b3630120e1cc590bb2382a070c0e121524a3c13892348347111c1e5419f8ba217ac631419d8e32215430183db03ad06161dd916882fb15ec0a8416b8c9a06aa091c12305b5055608c922720de09d490141398e4e3872095cdfb20d504660d1847304f609e484340b19f0209b479340a5814a02c2070c0e1211609b483d4117844a58fa082c7d1018d040e419881281e712ec21d4059846a016413b826f1ce9016611a8e8104e23c9a029c23f04c600b611a81e2801f3f2c36b8cdb09390016007802d000a54e2016c00f004a00b402988fb00af1cec6c04053801e014c38c871710aa00b402b943d01c6001401280f500b223ec081814502561ccc0798f592cd601ec36a829b291610645b08403038637cc2998df080f705aca674053805a003c012873b00a623ec6c04053800a00b40818059028a03cc7ac951500a6003c47d87330e721ae439d80250e861c6ca6786fd05ba06ac3cd960f00f5040e016800f11f61cec02b80251f0a4b9c975811901e7003c35c802d00ae038c847805b022d016601680f300ae003cadb805929ad00b60078155001e015c08087010126038c002873b0d721ce4399846d29ae1fbc05d802c81ff3efc7b682bb1e4d03f668c83a51bc103de68883a11a05039601080e507560ecc62d40e581ca02d2076c659033e194a072c3bd0772308a067d239057a4a9a02bc00f0e76015c07e80fe8177190c208407b80f6074c05885390a5a348a058d2ff09464bda03dc0a524624a3413792e080af01ec079800f11f61cec002835d0072025ca028cdf0162015c0db808080f701ec007873b0d721a141af80ba80f7003c39d849900f61b9439986b90e2e05ac1af82290177033c256844480f701ec00786b9000a536438d407b80f6003c3998739000a1fdc05d8447042a10bc1f98d3d00aa16d205dc00f00f602ec0db873b012e1ce400280e502060722072c7391e9e02040e440bb80f6039400787330e760d7435c8d3d0176110a072c00f000a152cadb842d01ca535cae79304819f0094898922b057a4a7a052c4ad094e4bca03dc00f0e76126439c80050391003e007807b019e1c9409c80a4815302a493584ab20f1033e076800f0be501ee03d800f014901ee076885b000a01eca2c800f004a3d3c3a0940b2b56123417384a1019d03be0128d7a81db0014007807b28b203b4077802505ce048425484af091a192406740ef81da001403d9459001e0b9c7a784ad019f009406740ed800a536403d800f004a2464a6b94c90d7a04146c040a98966129c83a40a78e120aaa04ec70902a101ee007800501fe3a9c71d807b2816501422a407b813a003c07f8ea7003a38ec00294d9005a2064a6b825f04ba2d94a64834700f6501435d803b055e0f8c0be858b0f0d027600780ff1d4e38ec25e8637000a11c4a6b80950f0e423c7a78e55013a583c23e811d07a2171441c8968805b03fca6c9412801f003c016844b0a86001401286e50dd602a407680f501ee53eca2c80a71a9103b611c8e3a815300b40078b5b10b61cdc10686eb000a08a438484011b260aac76b82af04ba00249ee807b01da0072016c02d033a03d4002945929f6150c07b800f0dca00946a480f9014f07d407d4073a5b6489c16a92e2805b067403994fb000a516407a80250152) (q (ReplayFast.packedGroup 6 0x10ac18686110b6e0212063d0f529ea0552042c0850956031a0aac62704ca0552072c02501c904d60e185eb0cc104ae3bc87810331048615c81990cc607da089c27904fe41e2085c1ed0edd03f6089812a80bf017c06d40f7a85202ba072c1632139031e25892f2813342fc0b291d8808f1b0c0904045a08602648534021808e1cec0108045008e031c399925312e204d445d9129002a0784085814b059a0402063c73b12e20392050c3bf033608da023c021008a21740129253018e51fc35e94fb003a11f471d8183045203dcb0083850b1a1e643cd879d0c86090400284972a06120c48281e32bfe011c00381230232074c0508bfd091644ca07bc22910ba07e40ad95fd08761fcc16540c780ce00849298045004a00142a087370dd61b9400a80c705d203f4b0087970f361e743218497033e52a4a2f8df9001609cc07b8d6e833f009423e8e3b0586078a07ec14b1c76060c13e40c7808a1b9401080670e6e1504929885d004a0b641699601070a1e6c3ce80c7092e078c6b6871501fa0aa40cf42d3800a005437286eb0f660744169945928be00bc004964b04f90b4e00e81d71d5609f2095c12b19d9011e023949481cb22ec057404581ca0114010925310c21ceca9f82cd1aad0396177802124a6039416942ef808a0084174c861000a558a169c14b08f9071626e930a82831c243ee40df813644ba039c1b9015d0116002802128f2011403980e501bd01ce01082e9008a0714a3c802505a50116010947900e6527c072802525b642740a0808d008a058e25892dc80e70084a3c80e500e615c40b140dfaa72037a169c01d005e51fc1698125804a049216cc02500e64b6c971945905b244b2174c021015e51e40a582e885a710f40e48e0885a30f1c29442cb840e1a6213ec22904f90b1e002854682171c0442d86eb0dca042c13e87bc857f1b5c300427d85de02a20b8d231214a09f4970415582e2196208cc3f502aa04648334299840e0662050c0a1013e2d8a138c005015d09962d385ab0b6e19720c0c1810bd61764697425f846612c4126d0ab20d60b5c82141f98e0a1c240c441318ee61a0c3b6412b85960b4a089c2bf0226308c1cf8c1e82270edc1d28d8881531edc3d981a1044a1cc2010c0a9192202a45c3822f0152044c072802105d9044e012814b244d02a60898bb9022602a414c858d070a0c2c2f5839b04e2183c683411381520a64095858d070a04c46178309022504c62f583b7074a36a43078d8e825702a47af858d070a0a6442d8151041a0932090c59908fd02a60548bb901520a643db8131000a005412f8c010bba17445fd8bfd0b224fe43b78bf103ba07e2054c6bb0f661edc65982990262001402c8015015209f437282650e9a066416e8709024102a600a8cb300b21aec3d980250dca099405481a10e9a1cc42cc859124c204ac12b824e85330b1c14c83850b1a3d7c1788c010ba20b445fe42f18bd617641688d2e858f009414c83850b1a3d7c0a582c7244e08bc617811305a31e6c42d8150858f0094037909c84af4fe49e185bf0b821b84afa41318262095c65981cb0d761bccb1f86d50dae2d946488b870b7e08bc2ca9260826304c412b8299804a32cc84e84b109664b7497094fb0e7611f2126c79b060904c612b8299000a005465980590f6e1ecc12683e70dca09943a6864d010e1cc416e81310241099637287b30d7601640c485fb0e4e02a43a8811904ca3872126c2570f661edc35d80250532001400a8cb300b20ec41d5822f0dca02a40c4826f03421a1c1639235287e084412642c796a210cc44b806d20e102a635d85fb0e4a1cdc3a78cdd01510a6612b8005002a2ee412f8c01168e17745fd877d0ba22ff445a87770a7e1ecc3db86bb0dca17ec0e886cd05a2500c5f88397291a2fd212fc7b30f6e1aec2f285d90bd60e6c6948d2f1a0e1ddc45a872928063f4c12f862503a21b32138c3ad0bd6345212bc25704e2324469f8b87004a08bc913947f284a517a138c25704e200865b28c91170e0b1c0108399076630fc5e3940327f23f4c995834102dd095e12b814b1ebe0e1414c86b9000a05cc39d80150f36190c38086ff02c2009405588fb08310a6612b814b070a4e8c00282f105320f9c86290c121861f841838c328533009414c82f1870a4e8c178830b980217445fe83098f36216c3de42f18bd62de469b806b218a43043f090c2853308bc9134257800a00541c280251ebe09c414c86b90dca05cc39d87970f36190c12b86ff02c2594420c9503090624142d2800b0acd0a66002858d070a09c41788bb90532217c3de820d0f360c243568c2a861317641d28d8c85334e8c00a843310b60a6413743078bd63742178c58d070a0bc442f87bd041a1e6c18281810bb20e6c682430587620e6461d85d118790bc61c293a3029610cc01282b31e0a0b0413383510676489214cc20d0f360bc2138c29928b209c41828b87004a0c1a182c271053203942288271092a0392138c29929f616341c2945901c6009418280051d121bac42d87bd041a1e5c3cd8643065e4c9413880730e761bfc20c4073804a01ca183d3a125b50c167af858d070a0a64a2c800510b63a2405787bd041a361c20a879b264a0bc623185d909950a660a5829885d3039406f42e7ad025a3a14cc2ed05310b1e5b28c91170e1ca401083b3058d) (ReplayFast.packedGroup 6 0x1400a807b0dce00fc0ce86f10e721ae402f862d00b5017e03d86f10e76355c69f405ba28a1682018c6b90e7600c46ab873927ce077c399805b0a4e017c03d82bd03ba0014a9f80af0cfe0154378803f053602ac34e870101e2170487180a281571ae439d80310e724f9c399807b03ba001401f80150e36048471f82f280bf1bfc15081330e35016e03d873b0062355c15e873927ce077c0ee80550dce1bc401f87330d72001400a829b05da016c37f871b02421904066405ba73e09d4646403180f60af402a807b0dce1bc401f873b0e721ccc35c8005002a03440e6817300b61ea402f8225176e2eb405586b9090600c45c3405b807e001400a86b900f61b9c0e6817301a21cec0aa870100b62edc5d680ab01af23ec22240ab804a029202dc03f000a005435c807b0dce07340b981550e021ce439980d100aa1bc439d813f05263d3c847805b115a077ca1f8b9d0147035c05180aa81a31ae403d803f0e661ce400280150dce1bfc0cc8227044a040439d81cd0e3605f4066825905e5033606880cd0541040637f8483120a1fb438d80090b4a19142684055800a0054399807b0dce015401f873b0e721ae40e6871b02e61bfc38087a700be0af40e984672a7e02bc21d8100857b1a2414741d38de22f1a0e6c6fd09c501ee39d86b903a61c6c01f8005002a01ec36b81cd00fa0a520e9c03f0e72001416e94d90f6a0c0a0e6c03f0e761ae47a781cd1aae1fb432580210e36074ca6c41cd9e9e00fc3f6831f004207345b281d38e721ccc35c8005002a1ed40e941cd9e220f3c01f87390e66001400a87b5035610d4200816b05ba574c1fe4145862e0b2201fc73b089a111c0a281851f221ce40f093e70e6600140e68321095a00fc30541cd889a111c0c28f9103e6149c5d641459cf200947b48323051e3c7c0498145057a07347c2432391f61a24049431f8e76001418f8447089a2dac190ce7b09663e4218fc6d70d721bcc01087b50e721ccc002801503a705ac285413f82de1ce439986b90dae08b40e9824f04ca0a1c9c785b7027e0e3a18ec289043506160028b6a80e301c41ab8184862b047c98243138ea23e9a188c7750d210be641482f885331fec3f8822505310a3e146828e861f0014a64807d00ad085e0358b72838f1f44b3341c18382071a07ac03901ea085a0c5cb7b03160542168c1ed05a10c3621c881f0865066e0a68b9c83231a3c345819b03210c2e0738b8681d7001400a80ea861355bca6142ab8a824fc2124c2ab1c7502ce12480b284830f0c39441ff90c2587c9e2824103fd0c1e10d802081bb38ec16080dd06550aeeae8838d0ea2066211dc2bb0475040e4158102860b1cdc0c48116860701f401042fd82a20df417542f38de22f32147c283051e015a06bc02501ad0186179806085f7016cacc42f7aaa2403ca03425184a213dc26e9146833f17bc0cf42f19156070a177ce290bde31820a0c20102820542176c5b70dbe1d4c3d442e5905620cc4074249849242220d1c44b03450986187849c80574984015826085a71cacb164261a4c2098425182d285b30cdc1b042d3a0ea42cc1a290d6859f255c441891e859b13a497d42cb881e38ea162c65901c10b0e01282c51c75006e788801a84db0cf48dc425584aa55ba102d1bd040a48a2122c26d08290176a88805d05f907fe0ee812082e34bdc2c191c2822705c408981fe8467009411940bb8dd602ea02ac44b00a9060e21582448127024c0c1418b8e0a062a114c229059d08ae002801480f71ccc03d40bb90b602ea02ac85500a904fe11582e4827b04fc09e80228573059c0b49060855321ac04a418b85ee35020a4c149031637020fac0a303ea14f45cd42818c3632220e0d65d038109fe79d92d284fb09e42c783c484f316fc2e088292cc909d6995852503a5045608a830284e70a4410d426d88920caa132c16f2c89070e0e184b10ab9070e85084ab25e505be0b781c283d707ac1fd87d5065d070e0e1932b0d16589a130d0d1068a42c2128d14309ca4cb2124c27504da41e211bc425213d08b60e18fca83f3517418041f7867e081491241d3849e4fe4b2241c382de4cac08d91fb05f506a60f381df037d067e2ec8e30819b149c066851c8337004c1244163845a058a0c5cdbf0c3636c20a4c1491b6a18646db4155905205520b1c281270215b49c84155906220e40be41498c5618846e540d5836606a406a402d84c600b43e8823f046a098c13085f9005a0044009818a81cb0f6c40740db863a05240a180cd0045027e42a809e80ef024418f4057804a015c03b40d181b6127400880d10a3a22b203bc15500ed031e2f285e318d1027e00280150a6101de03b8163000a03940cf80c7013e3f4c5e6409f9736009404f8e14818f156406340d98276504203bc0d900ee058c430819b033e50a42a08025003e07243258111087600ba0cfc16302ae03920cdc07710c2001407b40d982c6066c03b88610e820364105815725c24b74257909c833701dcae5827082c7494c03b40bf915a02fc068849c82830fc40a0415b90b6001400a826f04a105563788020818f0a4c010409d9d5602746c94085acc6141a03bc07700cf1cec033407780421bc403b8b651fa65244072407780421bc469f8b651ee2077487a916b103e0bb422386e71dfa0a4c0028015004a559403b80c70882)))) (q (q (ReplayFast.packedGroup 6 0xc1c002801528e60f241e98853006d000e183947307a6001400a864d00fd00061838031000251cc1e4814b00ce0dfc1e987b510a6000c00280150c9a06a2000c02528e60f240a58067014e0de436c83d310a61eac1b2821b000610b400280150fbe06340da81b1052e009c01880ab1c76099c11884c71bbe04c40ce86bd12b24894895909b04a20002033d47307a6052c0018067036a06c40c888531b2220340488e3a80cf51cc1e983c9000610b43da8147072650249fc806710a6086c0a5802502b206a441987cb0ff236840e081e903dd06a640680fd037a0b2a0acd4730322000a0a3c031029651cc1e4815d02b207b40ee83d310a6086c001842d028e07b47b081a8828f194423085a51b22051a0d4c025035238ec0f7d569038506a60128f150012023476d81ef038506463fb8733025a0f4a053c0e706f20aca048c8310c5e024418040378c9a0832001c03128e60b94113800303520c0417f8025003a1a24a2f8239014e0024346823b055e04940c88fa68007089c1728ef528b20be417281d70006214c01b807e8007000c0eb422785f2089ca2c81d702a22462113c02f152e0072112c63b020907be3288480833307bc32c418b8d76062c0cc422380c6004c02081a5035a036a10ec00505f5081e35d873f020a00fc3794201804a070a0ffc5410e4a2184093404fa3fe48cc87e922f244a013c835407780ee2dea053c01f1b3a0722014c029014d068e01481a280ef00a403b40f5805203d2075c02901d507de014831483e700a413041f180520c120a0c0290281056e014815a824300a409041178052045a0f7c02904b5036e01480da815300a405441e980520afa0f0c0290569048e014812282d700a40b5417d805205f20ecc0290add074e0148654839b00a42fc411f8052047a0a3c029028d050e0148142838b00a418c41bf80520baa0d5c029053d06860148284832b00a4113418b805208920c4c02904450616014821c82d300a41004151805207c2096c029035504ae01481a0820b00a40c440fd80520542072c029000a0054a0881f10255035601480d4811720c404540cb8e4e04b205ac0c31849024e01488630e4e4fb441180cb0315020663480698bd2319a025c0290dce00c4002801510aa07c4072403f8052081a01bc7d10139000e08282f4800306541ad888510ea229c001800100d20dea014c037010208d411f80290126111c014844b0de20f32014c44d088e061401440378d120202014c04b1f02071401487ab01f900a601b8ee51e3e012c7c080291f3a595c7be83430f7202d2014cf1f006e3b941ad86b500963e0422584470b0a00fc1bd88a51146011c441894f1f2a3d447be81092c7200a43d58e7b05220f4207ec04b2c823e02025d67300960e547af404b8896111c07e804b1e3e59cc1ca8081046a08fc0f0844b088e0a4c67d94f90b321df4b248ee51f2e4af40ec834f02ce58aa025d67301021af40f781e1089620f4223804b1e9e595c73d8f7d02d253e42438ee50b32165419c92bd0b86132a049cf4f0525020601281bf046a08fc04081c51d4e015a040c081012e024a0e2c28d2c5d02067588559010106fe10f8037806e024a036c06d00de2d4a0d1c73f0e6e0daa0cec74729e504b64318126814f025409680a72dbe04fc0a8417388961e9c0f840e5813e1bb414c80e482ab22cc14e40479146253c452803306b61d141258046812307cc048409f8062027a087c037021d053e43082aa80bf20e402f413f90720b4205fc63b017d02a635d80a882670ffc0fb40e581c60392093c0310e81046e39282c682034f0405740ff8e4a03e60028bac81e74c4c91892f725c20d440ba40e981d2559c21340f18e5a1b5c29040d7800a053206ac1ab0041034e135821a81a30d6c0ba40cd91860a3a056c041015902c6b2280d280b313d40e24049829e18c4140403f84d6086c1ee40378062016401f8447089a06147ce94a91e3e001404b8f9b29f6182c2d480371efa1d1c1a2804900e63e5a01fc2bd1d5600fc07c4059847a001402c87b901a208d411f94f900ad0166066882f0082068c02c8d390a1202c409382f7087d0346066821a80b303340d1882f03c20164068859f1ea619ec5e040d1846a08fc02b40cd8de232d422593ab1d56112c22380cd292203fa066ceab03d2111c0db80f28157009425b913905ae4c5201ecd93007a06fa048c0910315028e0b2825280cf1df432885a480bf20a41be824480ab217c1e1888a808f1d1449340318e7601ec37880550062028c03d804700b71bc45b2404780f600c4146828700aa1b9c378803f0e761ce439986b9000a005402d8047044e0664114811b0dfe0b7417685bb176e017c03380a38cfe0f32033cbad0889017e0a680d5015d011e02d8733000a005403d86e7007e0674018828d0e761ae4051819904521bfc37e804704f22edc1eb8bad088a23ec039805f0b4d011e00280150d7201ec37380a303321bf437f80310452016c399803f033a0a3402a86f10e761ce40338483120a011c003800b115607fc2498659004a0f3412382fd0615019e03d80310522019a051c733000a005403d86e7007e067448d405b8e76355c3998005002a01ec373803f00620a3414880550de21ce435c805b044e066411486ff05ba0bb45db8bad01ae0a5202fc7330e721bc4316405b8e66) (q (ReplayFast.packedGroup 6 0x95c0b1810d19ea0524070401f807247da007c8310f3607ca005c01f0016216c0028007006201f4a3f800f005e1cdc011803b00520832017c02f209e129c826403b800e003c0118f110302007ca3f800500fa002c372885b002a021c0c5816900aa04d401d84ab220e09ec899403ba08607540a2402f896612ac8b94023800e002c002801500461b9405d801f28fe00c471d802b80860aba011c01f000e51fc002807d001600c401480d4801f007c005800f0096008c7b040298e1238ea011c6eb0046216c00280150f3609bc07e8007278651fc018830927b200246e48e3a8047001400a85fb0e4a22ac0318074801f002c37586e5000e003c39087250dba254c5cf400f8016007c003947f006238ec00280150dca1bac42d820d0d0e1e7409580070e120504043819527f2003c12781f8803f0014003807d004a385200dc6eb000e216c02b87bd038a08b2005c0070016001403e8c91003604640188d3f16ca0f4c1e78863178e4fe46e783770dae502437993c10d76060c06282c4803700c4002807d16ca532435d86bd170e006c00f8fca8037006c015401f970e05bca6486bd0d7601f4010945b00820184086400b800e51fc35f830f0de60f3c36b8bc6800f001c37881fb003e009401786f10062002c0118861000e0064a14814f0dce0a4410081fd0935008e011800b804a001c37880190052011414880310de2001c0fd814f10c250a415e801f0dce14ac39b804f0782365432581a30076002c073875c809f07ec0a78005009e17bc5da806b0499013e5a98c6918be313c5ef884f0172097201dc19f0075011601886f1000e07ec15e801f24a6055c23e403b98d2175c631402fa4a600c415e80070de2055c23c402980621bc400381fb029e21843768005002a00ec09385fb0816009e13b853505c5007e00386f100321bc400381fb10c2001407b81fa8033031c177400b80364dd412240078dda00c415e80250052001c00c84830392002cab782a2801700a400f82bd006200141638bbd0979001e00f86ed0de21b9c00280151a7e2d9400586f1003e34fc0038287052200a401282bd006201149ec8009005e1cfc15688c5004d00be00f86f11a7e001c0228287052200a401282bd00621d04163956f004f34fc2b480271c7608c402d82a302f205941ea82c100a2064c13383810b32462c5c38343009d001e017801f0dda1bc43738005002a2d94003800b907217ec39294f0800f00a400f8025057a1bc401880051c7611f40038127055a12f44318111054609540fa4007857a00a401886f1003e38ec017804527b2002400e8b7b046211f40058007004a3d3c1498b650dda1b9c00280150e7e0b1c0be80fd010a04fc3d380b1054a06840288339170d01160148025057a1bb401886e70416072439f81d3297e38ea017c01f273100a600f86f11a7e1bc437693f3006209c401780450de2007c002814d0dda00c4138802f004a0af400a81d7011a04f45c38071195e00a2022c1bd036e189a00fc0310dda01149f9814f003e00940028073029a02441784045857a00c40a782c30062053c00f8025057a3d3c9ec95030b32163c00388ab008a025c255922d05ae44ca00fc861004a00c40028d57280e1504057801f1e9e4f6400388ab013e020c27d81ae813f42ac04bc4ab260502467a7828905220af4018826b004a024423e8e3b046208cc1548f4f0392160c0bf90fd245e48dc23588f91202065c282908f094648b2048c005033500ee01282bd006209ac0029231012e024414892e1013e00ec07782b10979027e97b923102f605c40ba4097804a00c498882bd246253ec6b14091804a35f203fd31124620b5425e8f0525d5016e012824c8033006414186ed051200c42418041804a097a011c6ed0905006601180052aa20064a0b80238de21bb4a5086e7004606e458e805a804706940d68041000a0054011807f0b0e057406d407f84ca0184b224023835a069408f8005002a3c4401187270311008e0208f1104d23bd408a80228097001c9ec4001a8e60004025821b00421ee41e9404b806200ba01bc7fd0fe603f2017c0250002012c01782bd10aa1b9c0028015031600dc0e3809f0efa51cc9768b8716ca0b9c0b993bb079a06fc23e81b7056d012e017800110aa1bc408b403d9c7606dc0eb4037805e00043fd87f10ca200da017c03d005e59bc36988331072039441c80cd02a21c9c124403d805e1b4c419883901ca00040178725106620ac61081f1020606dc04b83ff004a0004002947325da000c7448187211a22c405e82211c2e37f471384b9175d00be00086bb000a0054a398809005e18240d981b903ae000400280152b561c1401e83130c4900be40486d30d7620e400e802f051a0a0c382812506220aeca484037820a045a014c205026609b48c9400380064c4416693148007000c97b84ef25f1000e275820e800300a400081bb0095000600080290ca2033400180010de200a432892ed2a0600941598df909ad00a60008005002a00c406c400380622154025842d006e000c00092ed00fe52ec0af81b5050e0b1cab780291c7501fe025842d006e000c0008005002a01fc39396df1c7501fe0ec80d88097000401882e505f2012a033d31323864bdc0689230806f00c442a8001000a005406c813b106d000e146800180f6000400181bb1b22) (ReplayFast.packedGroup 6 0x31a43b2800b0002319c01380050852030c2338bf700fa0104117814b20fd002e013800118ce08647b8867f0f72068a000c671000207ec3788c25000a00945fb8cb300fa010417040018ce2009c0028b530002084400540018ce20a9c0028b530002002e01780af0136002a000c0270852311433883ff18d6309400280470c2e191c84a8c6502ee003c2fe854901da00c4006868904ce1d9463495f1078600045fb400f8f8e309449a892b11ce25ac1ef8423001e31a2023c02708520c34a4780270ce210a4612804b00920014782804680935024ac993f900aa0472023cc6b184a009428780790092011c067909704ce1ae4028404b804a16942d594090d12039a023cc25004e1d9463495f117ee010ea1c8000801f009caf88c250636003a013c0070476011c01380432bfe014c0178007000a010403e86e50dd62fdc6278b5313be00940258c25082e073c479887d11d2114c62f87250a8204bc0c2826f225212d43038c450c2e14046324053800e0014020807d0f3a1ed40f1804a808f313c63380570102014c0234057800a2d4c01287250e6e317c29b801e808f00145a9853f0dca1bac42d89df004a04ac07e826f18d61a1c6228049080e2a62021cc610252009c6309503000e0014020807d004a010c11d804a80871ee4a834027989e001c704800516a608240128c6908b223cc43e8bf708a607fc62f400d800e0034012803b003d0036295804704560014006804310c24f9c0ef852b0d7a540c0e5827d0516009a023c00d008b001c324404383f6003601d9503001a44a442e85990f7a00ec018815e801b216c9ec800d2a0658cc7a7803b0d7a1a2402b83810eee017402180f9008e01143838086808b18ec07880448087010c16c8c2480bb05540b0405781820582029c79b02c101463a18228809f1c14384812c8097009484e40478eee089201ac52b176e2eb2019c025003f001c0198f4f004200cc7a790a5003e4c4c3dc86c70956012a019c05123863604019816704360a44970403380a648c46c0805123864bdc01a8171009e4b840bd8033110204dc4a88109261a4b4ca1080a513c2147c2dc831d072100ce45180d310c9007e0238d8101a600cc02392f700a2470c02b85850ebe019c25890a5014a0014148801f0062082a019c04725ee015c91886b500a2470c1ad80330b0a1d7c97087af02ce12c4852805d01e60dec05088a5114602944418929129e147c79881310b5a107c12185f080bb011c97b84b101a64292023cf4f00ae48c402891c306b642940b280470226001c5f7404780a2470c02b9231214a1af40b286b506b6161402e80b309560decb1192ff008e041c08486d7261a4b4c016940919d2017c3dd816c80bb01448e180572462059401986d9050e01743d5803100c20d941bc827e80c3098c20e83ca80bb01448e1816500ae48c435a835b00661614051930d01924b4c08482cf2c71015e34480539d4e3602028c0510d124bdc25192ff09620874852404b80964bfa028c005006201fa027d2f704e612c4852404b8dae00b2022c8ad021602fa021c2b901310106036821717ed00fe34a868d005900f601f802c807700ec35e963d007100ee39d868929f6007435e803d005a1cfc01f89050e76002434494fb007500f639d86bd120a003434494fb0f6a1eec37280130e6e07440bc8e3a80772dec71d4027804e14ec2968bbf0bde2d52016c0070de500ae003821a80271c9c0028015002204b437280070026017438487b504de00aa009c727002200c4a058023000e0f0c0a580eb003900460038306801f50e45f8800180020044135821b0296003c39b867f0059003e135821b0026052c01887b50076217c06a87410c5e003c71d402d8e6e03fc059400184d604e4135885f0022004c22d800103ee01040964001807a0004016404183ce0794419807705fd004e13583068023004442f8465042a077ca72826b029601ec1358013260a4f3400e401383ae0b4c00e401190be11940ed80e3002210041fd401188f61ed4071826f04d6052c42f846503b620cc38283f9002256ac03d80dc802311ec13580110f6a00ea008c47b0f6a217c23281db01c64c14008801303d635d4137403d84c607341f680528077024ca074039800e0082017cbdf0bde00bc2f58bde805f332c0128cc917be00145b3806b005e333401c8cc10a6a02e40038c95007632ec42583b7276900ee01c8cc1000a2d9c29a8bdf00d6080c012943b0bb233140038c9510ee22dc0268c9d0482109c65b403997be21742a0961f0e4a07740ef939f141e1bac2ec8cc50f360784090402f90ba283c0178d57000e00c437286eb0c9a1cdc10384c6805f2f7c32585e5198500a697d815325e9008e378800f801e00c442d8005029a516401486e50dd653ec4a180d5004603ea014c11b0e6e0014181885b05d2516401886e50dd604b40eb8023800a0054418808b0139006eaba83d2801f00140078bab000a003c3728015043e00c40d681a50446050c28b810f0079003e372800f000a006caff85411839006e372800f000a005408d82c70de2145c37594fb003e006c3dc816b025a16ac2d38687271e066200dc85b00ae006c03288310245003e00780051d11003eab4803110b6001400a80d7000e1b943758737115602a4a2c89431ec2003c07e814f02b604ac34381ab0ca6))) (q (ReplayFast.packedGroup 4 0x400e803880071c9400a4001804a09c400794fb002e00c400381bd1c92069c0d885ab163a000400c80270006144c07a81c2800b001401a401b800a010200cc0f9058e00ca005c8330015005e00e87b90d76006c0164001800e346c00b806f0001005e10980191a36086c0008017000a2eba00bc025005237f41db909d15ea07fc70b85350172007c00b80231c5500a610c8042804f063c02c8028802b001400a87b504dd0076a478031003a075c01389190026001400380af2aee0f4a013c1d7009e00fa011c73702d5006e16d86d50da600da007c007001e008c0d681b70035003e002803311ca02b4044808f273e03e2005c827024d00060138001001610bc017800516a6026c0578c25004a003487e822f000e2fda006c0070295002e61280272aee00bc21080272aee00140178b53004a02bc06f4001801631a4000802728ee01a2005c02700020014198804100fa00946358c250016084411b802e80170004aba8026800331ac612802710c600145a980250002319c0268219181e02dc005800d2be22fdc03e8041001e1dac63094290cfe587c02a802f0a56317c61b92fd01d1003e01290ac801b002c0008c6718d630940138863000a2d4c0128c690eca0034017800f08ce02d4080809b2279003e012807d008242b2006cc6b184a) (q (ReplayFast.packedGroup 2 0xc4000803b001651fc00980d50a0638ea006c031000e009400180010392052c00d805a8007003400080311c76004400780070222377c04a800301960f4a007c0150072003c0008007006250ac71d4015801e0004018886c801f04440158ddf087a14547b28007055200842a0801527ca0b7a000c02b0072) (ReplayFast.packedGroup 1 0x2b001a00ec00580330d7a000c0008045007a21840024001801a1af44828009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36970 : (runProg 6 (evenMask 217) (s36970,get4 s36970 0) p36970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h86 h88 h90 h100 h102 h108 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36970 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3218,Z6554,(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4130,Z7175,(R u15 Z762 15)⟩,⟨Z1501,(R Z4933 u76 76),Z1501,Z1501⟩,⟨Z2321,(R Z5723 u102 102),Z2321,Z2321⟩⟩,⟨⟨Z194,Z3417,Z6764,Z194⟩,⟨Z999,(R (R Z4386 u90 90) u102 102),(R Z7293 u88 88),Z999⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5043 u76 76),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2509 49),Z5982,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3661,Z6905,(R Z403 u88 88)⟩,⟨(R Z1180 u88 88),(R Z4608 u102 102),(R Z7535 u88 88),(R Z1180 u88 88)⟩,⟨Z1948,Z5239,Z1948,Z1948⟩,⟨(R u113 Z2733 113),Z6142,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3884,Z7015,(R u79 Z656 79)⟩,⟨Z1376,Z4802,Z7765,Z1376⟩,⟨(R u44 Z2150 44),Z5504,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3008,(R Z6354 u88 88),Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3241 63),Z6622,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4176,Z7200,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u22 Z1517 22),(R (R Z4967 u76 76) u90 90),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2353,(R Z5795 u102 102),Z2353,Z2353⟩⟩,⟨⟨(R u22 Z267 22),Z3489,(R Z6796 u88 88),(R u22 Z267 22)⟩,⟨Z1049,Z4426,(R Z7402 u88 88),Z1049⟩,⟨(R u36 Z1819 36),Z5095,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2536 113),Z6030,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z455,Z3703,Z6937,Z455⟩,⟨Z1248,Z4668,Z7571,Z1248⟩,⟨Z2024,(R Z5283 u102 102),Z2024,Z2024⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z6180 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z696,Z4006,Z7051,Z696⟩,⟨Z1400,(R Z4850 u102 102),Z1400,Z1400⟩,⟨(R Z2183 u108 108),(R Z5531 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3057 127),Z6404,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3261 127),Z6716,(R u65 Z66 65)⟩,⟨Z922,Z4232,Z7218,Z922⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4990 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2377,Z5824,Z2377,Z2377⟩⟩,⟨⟨(R u15 Z320 15),Z3553,Z6825,(R u15 Z320 15)⟩,⟨(R u22 Z1084 22),Z4490,Z7466,(R u22 Z1084 22)⟩,⟨Z1896,(R Z5157 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2572 113),Z6062,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3762,Z6960,(R (R Z506 u76 76) u90 90)⟩,⟨Z1295,Z4730,Z7614,Z1295⟩,⟨(R u120 Z2064 120),(R (R Z5422 u90 90) u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6212,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨Z719,Z4046,(R Z7086 u88 88),Z719⟩,⟨Z1425,Z4882,Z1425,Z1425⟩,⟨(R Z2237 u108 108),(R Z5568 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3125 63),Z6452,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R u120 Z3298 120) 127),Z6741,(R u65 Z128 65)⟩,⟨Z964,Z4342,Z7248,Z964⟩,⟨(R Z1654 u88 88),(R (R Z5022 u76 76) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5865,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z372,Z3593,Z6880,Z372⟩,⟨(R u22 Z1102 22),Z4534,(R Z7505 u88 88),(R u22 Z1102 22)⟩,⟨Z1931,Z5214,Z1931,Z1931⟩,⟨(R u113 Z2635 113),Z6108,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z568,Z3860,Z6990,Z568⟩,⟨Z1311,(R Z4750 u76 76),Z7706,Z1311⟩,⟨Z2131,Z5460,Z2131,Z2131⟩,⟨Z2972,Z6278,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4088 u76 76) u102 102),Z7120,(R u79 Z745 79)⟩,⟨Z1471,(R Z4914 u76 76),Z1471,Z1471⟩,⟨(R u44 Z2255 44),Z5607,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3194,Z6510,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3222,Z6563,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4142,Z7181,(R u15 Z766 15)⟩,⟨(R u22 Z1505 22),(R Z4953 u76 76),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2330,Z5736,Z2330,Z2330⟩⟩,⟨⟨(R u65 Z221 65),Z3434,Z6772,(R u65 Z221 65)⟩,⟨(R u116 Z1006 116),(R Z4396 u90 90),(R Z7309 u88 88),(R u116 Z1006 116)⟩,⟨Z1765,(R Z5050 u76 76),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3671,Z6909,(R u1 Z414 1)⟩,⟨(R u22 Z1185 22),Z4622,(R Z7542 u88 88),(R u22 Z1185 22)⟩,⟨Z1989,Z5245,Z1989,Z1989⟩,⟨(R u113 Z2744 113),Z6148,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z660 79),(R Z3974 u76 76),Z7032,(R u79 Z660 79)⟩,⟨Z1387,Z4809,Z7799,Z1387⟩,⟨Z2154,(R Z5510 u90 90),Z2154,Z2154⟩,⟨(R Z3015 u90 90),(R Z6362 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3249 127),Z6659,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4194,(R Z7204 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1529,(R (R Z4972 u76 76) u90 90),Z1529,Z1529⟩,⟨Z2358,(R Z5800 u102 102),Z2358,Z2358⟩⟩,⟨⟨(R Z294 u86 86),Z3498,(R Z6802 u88 88),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),Z4448,Z7412,(R Z1070 u86 86)⟩,⟨(R u36 Z1825 36),Z5101,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2540 113),Z6036,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z471,Z3730,Z6945,Z471⟩,⟨Z1274,Z4680,Z7587,Z1274⟩,⟨Z2029,Z5294,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6188,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z706,Z4018,Z7067,Z706⟩,⟨Z1404,Z4855,Z1404,Z1404⟩,⟨Z2187,(R Z5538 u90 90),Z2187,Z2187⟩,⟨Z3068,Z6412,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3267 63),Z6720,(R u65 Z70 65)⟩,⟨Z934,Z4248,Z7226,Z934⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4998 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2384,Z5833,Z2384,Z2384⟩⟩,⟨⟨(R u79 Z335 79),Z3561,Z6838,(R u79 Z335 79)⟩,⟨(R u22 Z1088 22),Z4500,Z7488,(R u22 Z1088 22)⟩,⟨Z1913,(R Z5161 u102 102),Z1913,Z1913⟩,⟨(R u113 Z2576 113),Z6071,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3771,Z6967,(R Z510 u90 90)⟩,⟨Z1299,(R Z4736 u76 76),Z7641,Z1299⟩,⟨Z2083,(R Z5429 u90 90),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6228,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z723,(R Z4056 u76 76),(R Z7094 u88 88),Z723⟩,⟨(R (R Z1441 u76 76) u90 90),Z4889,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2243 44),(R Z5575 u90 90),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3140 63),Z6460,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨Z158,Z3323,Z6749,Z158⟩,⟨Z969,Z4352,Z7256,Z969⟩,⟨Z1659,(R (R Z5027 u76 76) u102 102),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5915,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨Z378,Z3613,(R Z6887 u88 88),Z378⟩,⟨Z1150,Z4546,(R Z7513 u88 88),Z1150⟩,⟨Z1935,Z5220,Z1935,Z1935⟩,⟨(R u116 Z2682 116),Z6118,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u44 Z585 44),Z3868,Z6994,(R u44 Z585 44)⟩,⟨Z1355,Z4766,Z7733,Z1355⟩,⟨Z2136,(R Z5479 u102 102),Z2136,Z2136⟩,⟨Z2981,(R Z6294 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z749 79),(R Z4096 u76 76),Z7131,(R u79 Z749 79)⟩,⟨Z1481,(R Z4919 u76 76),Z1481,Z1481⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5643,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3200,Z6520,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3226,Z6568,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),(R Z4156 u102 102),Z7189,(R u79 Z787 79)⟩,⟨(R u22 Z1509 22),(R Z4958 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2344,Z5748,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z232 65),Z3455,Z6781,(R u65 Z232 65)⟩,⟨(R u116 Z1016 116),(R Z4408 u90 90),Z7322,(R u116 Z1016 116)⟩,⟨Z1784,Z5058,Z1784,Z1784⟩,⟨(R u113 Z2528 113),Z5995,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3680,Z6915,(R u65 Z437 65)⟩,⟨(R u22 Z1193 22),Z4636,(R Z7550 u88 88),(R u22 Z1193 22)⟩,⟨Z2002,Z5261,Z2002,Z2002⟩,⟨(R u22 Z2762 22),Z6162,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z683,Z3982,Z7038,Z683⟩,⟨Z1392,(R Z4815 u90 90),Z7839,Z1392⟩,⟨Z2168,(R Z5519 u90 90),Z2168,Z2168⟩,⟨(R u63 Z3024 63),(R Z6374 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3253 127),Z6695,(R u1 Z42 1)⟩,⟨(R u22 Z876 22),Z4206,(R Z7208 u88 88),(R u22 Z876 22)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z4977 u76 76) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2362,(R Z5805 u102 102),Z2362,Z2362⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3527,Z6808,(R (R Z298 u86 86) u102 102)⟩,⟨Z1075,Z4464,Z7432,Z1075⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5108 u90 90),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2548 49),(R Z6046 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z478,Z3738,(R Z6949 u88 88),Z478⟩,⟨(R Z1286 u90 90),Z4696,Z7599,(R Z1286 u90 90)⟩,⟨Z2034,Z5301,Z2034,Z2034⟩,⟨(R u127 Z2852 127),Z6195,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z711,Z4026,Z7074,Z711⟩,⟨Z1408,(R Z4870 u102 102),Z1408,Z1408⟩,⟨(R u44 Z2193 44),(R (R Z5552 u90 90) u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3093 u52 52),Z6428,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3274 63),Z6729,(R u1 Z92 1)⟩,⟨Z939,Z4318,Z7236,Z939⟩,⟨Z1617,(R Z5004 u76 76),Z1617,Z1617⟩,⟨Z2393,Z5843,Z2393,Z2393⟩⟩,⟨⟨(R u79 Z344 79),Z3572,Z6847,(R u79 Z344 79)⟩,⟨(R u22 Z1092 22),(R Z4518 u102 102),(R Z7492 u88 88),(R u22 Z1092 22)⟩,⟨(R Z1922 u102 102),Z5170,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2610 49),Z6088,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3830,Z6973,(R u15 Z519 15)⟩,⟨Z1303,(R Z4740 u76 76),Z7658,Z1303⟩,⟨Z2112,Z5441,Z2112,Z2112⟩,⟨(R u113 Z2947 113),(R Z6238 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4068 u76 76) u90 90),Z7099,(R u15 Z731 15)⟩,⟨(R Z1445 u76 76),Z4896,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5583 u90 90),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3154 127),Z6488,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z173,Z3327,Z6753,Z173⟩,⟨Z973,Z4364,Z7270,Z973⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5032 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,Z5959,Z2454,Z2454⟩⟩,⟨⟨Z386,Z3617,Z6892,Z386⟩,⟨Z1155,(R Z4590 u102 102),(R Z7521 u88 88),Z1155⟩,⟨Z1939,(R (R Z5226 u90 90) u102 102),Z1939,Z1939⟩,⟨(R u120 (R u116 Z2691 116) 120),Z6126,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u15 Z620 15),Z3876,Z7001,(R u15 Z620 15)⟩,⟨Z1363,Z4773,Z7741,Z1363⟩,⟨(R u44 Z2140 44),Z5487,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2990,Z6306,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z753 79),(R Z4106 u76 76),Z7148,(R u79 Z753 79)⟩,⟨Z1491,(R Z4924 u76 76),Z1491,Z1491⟩,⟨(R u44 Z2265 44),(R Z5672 u102 102),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3209,Z6534,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3235 63),Z6600,(R u65 Z28 65)⟩,⟨(R u79 Z794 79),Z4168,Z7193,(R u79 Z794 79)⟩,⟨Z1513,(R Z4962 u76 76),Z1513,Z1513⟩,⟨Z2349,(R Z5790 u102 102),Z2349,Z2349⟩⟩,⟨⟨(R u22 Z255 22),Z3463,Z6792,(R u22 Z255 22)⟩,⟨(R u22 Z1031 22),(R Z4416 u90 90),(R Z7398 u88 88),(R u22 Z1031 22)⟩,⟨(R Z1813 u100 100),(R Z5088 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2532 113),Z6016,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3688,(R Z6932 u88 88),(R u65 Z447 65)⟩,⟨Z1235,Z4652,(R Z7566 u88 88),Z1235⟩,⟨Z2015,Z5267,Z2015,Z2015⟩,⟨(R u120 Z2790 120),Z6170,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z692,(R Z3996 u90 90),Z7042,Z692⟩,⟨Z1396,(R Z4824 u90 90),Z1396,Z1396⟩,⟨Z2179,(R Z5525 u90 90),Z2179,Z2179⟩,⟨(R u127 Z3049 127),(R Z6388 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3257 127),Z6710,(R u65 Z62 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4218 u102 102),(R Z7214 u88 88),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z4984 u76 76),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2366,(R Z5810 u102 102),Z2366,Z2366⟩⟩,⟨⟨(R u15 Z309 15),Z3538,Z6816,(R u15 Z309 15)⟩,⟨(R u22 Z1080 22),Z4472,Z7442,(R u22 Z1080 22)⟩,⟨Z1879,Z5136,Z1879,Z1879⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6054,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z484,Z3758,(R Z6955 u88 88),Z484⟩,⟨Z1291,Z4714,Z7606,Z1291⟩,⟨(R u36 Z2041 36),Z5312,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6204,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨Z715,Z4034,(R Z7082 u88 88),Z715⟩,⟨Z1412,Z4877,Z1412,Z1412⟩,⟨Z2230,(R (R Z5557 u90 90) u102 102),Z2230,Z2230⟩,⟨(R u116 Z3112 116),Z6442,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3294 127),(R Z6734 u88 88),(R u65 Z117 65)⟩,⟨Z950,(R Z4334 u102 102),Z7240,Z950⟩,⟨Z1631,(R Z5008 u76 76),Z1631,Z1631⟩,⟨(R Z2398 u102 102),Z5853,(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z356,Z3579,Z6861,Z356⟩,⟨(R u22 Z1096 22),Z4526,(R Z7500 u88 88),(R u22 Z1096 22)⟩,⟨Z1927,Z5188,Z1927,Z1927⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6100,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u79 Z555 79),Z3849,Z6983,(R u79 Z555 79)⟩,⟨Z1307,(R Z4745 u76 76),Z7695,Z1307⟩,⟨Z2121,(R Z5455 u102 102),Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6254,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4076 u76 76),Z7111,(R u15 Z741 15)⟩,⟨Z1464,(R Z4906 u76 76),Z1464,Z1464⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5600,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3165 127),Z6496,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3393,Z6757,(R Z190 u100 100)⟩,⟨Z981,(R Z4372 u90 90),Z7282,Z981⟩,⟨Z1712,(R Z5037 u76 76),Z1712,Z1712⟩,⟨(R Z2502 u108 108),Z5966,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z397,Z3632,Z6900,Z397⟩,⟨Z1174,(R Z4600 u102 102),(R Z7527 u88 88),Z1174⟩,⟨Z1943,(R Z5231 u90 90),Z1943,Z1943⟩,⟨(R u49 Z2719 49),Z6132,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3880,Z7009,(R u79 Z645 79)⟩,⟨Z1369,Z4780,Z7752,Z1369⟩,⟨Z2146,Z5495,Z2146,Z2146⟩,⟨Z2997,Z6342,Z2997,Z2997⟩⟩,⟨⟨Z758,(R Z4118 u76 76),Z7169,Z758⟩,⟨Z1496,(R Z4929 u76 76),Z1496,Z1496⟩,⟨Z2316,Z5703,Z2316,Z2316⟩,⟨Z3213,Z6540,Z3213,Z3213⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3219,Z6555,(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z4134 u90 90),Z7176,(R u15 Z763 15)⟩,⟨(R u22 Z1502 22),(R Z4935 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2326,Z5727,Z2326,Z2326⟩⟩,⟨⟨(R u1 Z200 1),Z3418,(R Z6765 u88 88),(R u1 Z200 1)⟩,⟨(R u116 Z1000 116),(R (R Z4388 u90 90) u102 102),Z7296,(R u116 Z1000 116)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5045 u76 76),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2511 49),Z5984,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3665,Z6906,(R Z404 u88 88)⟩,⟨Z1181,(R Z4616 u102 102),(R Z7537 u88 88),Z1181⟩,⟨Z1950,Z5240,Z1950,Z1950⟩,⟨(R u113 Z2738 113),Z6144,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3885,Z7018,(R u79 Z657 79)⟩,⟨Z1377,(R Z4804 u102 102),Z7768,Z1377⟩,⟨(R u44 Z2151 44),Z5505,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3012,(R Z6356 u88 88),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3242 63),Z6623,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4184,Z7201,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u22 Z1518 22),(R (R Z4968 u76 76) u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2354,(R Z5796 u102 102),Z2354,Z2354⟩⟩,⟨⟨Z269,Z3493,(R Z6797 u88 88),Z269⟩,⟨Z1063,Z4428,(R Z7404 u88 88),Z1063⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5097,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2537 113),Z6031,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z459,Z3704,Z6939,Z459⟩,⟨Z1259,Z4672,Z7572,Z1259⟩,⟨Z2025,Z5288,Z2025,Z2025⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6182,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z697,Z4008,Z7052,Z697⟩,⟨Z1401,Z4851,Z1401,Z1401⟩,⟨(R Z2184 u108 108),(R (R Z5533 u90 90) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3061 127),Z6406,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3262 127),(R Z6717 u88 88),(R u65 Z67 65)⟩,⟨Z925,Z4236,Z7219,Z925⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4991 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2378,Z5828,Z2378,Z2378⟩⟩,⟨⟨(R u79 Z328 79),Z3555,Z6827,(R u79 Z328 79)⟩,⟨(R u22 Z1085 22),Z4492,Z7472,(R u22 Z1085 22)⟩,⟨Z1897,(R Z5158 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2573 113),Z6063,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3763,Z6961,(R Z507 u76 76)⟩,⟨Z1296,Z4732,Z7617,Z1296⟩,⟨(R u120 Z2066 120),(R Z5423 u90 90),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2912,Z6218,Z2912,Z2912⟩⟩,⟨⟨Z720,Z4048,(R Z7088 u88 88),Z720⟩,⟨Z1427,Z4883,Z1427,Z1427⟩,⟨(R Z2238 u108 108),(R Z5570 u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3126 63),Z6454,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 (R u120 Z3299 120) 127),Z6746,(R u65 Z129 65)⟩,⟨Z965,Z4346,Z7249,Z965⟩,⟨Z1655,(R (R Z5023 u76 76) u102 102),Z1655,Z1655⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5868,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z375,Z3594,Z6883,Z375⟩,⟨Z1129,Z4536,(R Z7510 u88 88),Z1129⟩,⟨Z1932,Z5215,Z1932,Z1932⟩,⟨(R u113 Z2636 113),Z6110,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z579,Z3861,Z6991,Z579⟩,⟨Z1314,Z4751,Z7710,Z1314⟩,⟨Z2133,Z5462,Z2133,Z2133⟩,⟨Z2977,Z6286,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z746 79),(R Z4090 u76 76),Z7122,(R u79 Z746 79)⟩,⟨Z1478,(R Z4915 u76 76),Z1478,Z1478⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5623 u102 102),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3195,Z6512,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3223,Z6564,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4146,Z7184,(R u15 Z767 15)⟩,⟨Z1506,(R Z4954 u76 76),Z1506,Z1506⟩,⟨Z2338,Z5739,Z2338,Z2338⟩⟩,⟨⟨(R u65 Z225 65),Z3451,Z6775,(R u65 Z225 65)⟩,⟨Z1010,(R Z4400 u90 90),(R Z7310 u88 88),Z1010⟩,⟨(R u36 Z1770 36),(R Z5052 u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2525 113),Z5991,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3672,Z6910,(R u1 Z415 1)⟩,⟨Z1187,Z4624,(R Z7544 u88 88),Z1187⟩,⟨Z1998,Z5246,Z1998,Z1998⟩,⟨(R u113 Z2745 113),Z6154,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z669,(R Z3976 u76 76),Z7033,Z669⟩,⟨Z1388,Z4811,Z7801,Z1388⟩,⟨Z2155,(R Z5514 u90 90),Z2155,Z2155⟩,⟨(R Z3016 u90 90),(R Z6363 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3250 127),Z6660,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4198 u90 90),(R Z7205 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1530,(R (R Z4973 u76 76) u90 90),Z1530,Z1530⟩,⟨Z2359,(R Z5801 u102 102),Z2359,Z2359⟩⟩,⟨⟨(R Z295 u102 102),Z3500,(R Z6804 u88 88),(R Z295 u102 102)⟩,⟨(R Z1071 u86 86),Z4454,Z7421,(R Z1071 u86 86)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5102 u90 90),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2541,Z6038,Z2541,Z2541⟩⟩,⟨⟨Z472,Z3733,(R Z6946 u88 88),Z472⟩,⟨(R Z1282 u90 90),Z4688,Z7588,(R Z1282 u90 90)⟩,⟨Z2030,Z5296,Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z6190,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z707,Z4020,Z7069,Z707⟩,⟨Z1405,Z4857,Z1405,Z1405⟩,⟨(R Z2188 u108 108),(R Z5540 u90 90),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3071,Z6416,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u63 Z3268 63),Z6721,(R u65 Z71 65)⟩,⟨Z935,Z4250,Z7227,Z935⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5000 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2386,Z5837,Z2386,Z2386⟩⟩,⟨⟨(R u79 Z340 79),Z3563,Z6839,(R u79 Z340 79)⟩,⟨(R u22 Z1089 22),Z4506,(R Z7489 u88 88),(R u22 Z1089 22)⟩,⟨(R Z1918 u102 102),(R Z5163 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2577 113),Z6072,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3773,Z6969,(R (R Z511 u76 76) u90 90)⟩,⟨Z1300,(R (R Z4737 u76 76) u90 90),Z7642,Z1300⟩,⟨Z2107,(R Z5430 u90 90),Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z6230,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4062 u76 76),Z7096,(R u15 Z726 15)⟩,⟨(R Z1442 u90 90),Z4890,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5577 u90 90),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3151 127),Z6466,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3324,(R Z6750 u88 88),(R u36 Z159 36)⟩,⟨Z970,Z4354,Z7258,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5028 u76 76) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5947,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z379,Z3614,Z6888,Z379⟩,⟨Z1151,Z4548,(R Z7515 u88 88),Z1151⟩,⟨Z1936,Z5221,Z1936,Z1936⟩,⟨(R u120 (R u116 Z2684 116) 120),Z6120,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨Z586,Z3873,Z6997,Z586⟩,⟨Z1357,Z4769,Z7734,Z1357⟩,⟨(R u44 Z2137 44),(R Z5480 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2984,Z6298,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z750 79),(R Z4098 u76 76),Z7133,(R u79 Z750 79)⟩,⟨Z1482,(R Z4920 u76 76),Z1482,Z1482⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5648,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3201,Z6526,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3227,Z6576,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),Z4158,Z7190,(R u79 Z788 79)⟩,⟨Z1510,(R Z4959 u76 76),Z1510,Z1510⟩,⟨Z2345,Z5749,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z237 65),Z3456,Z6782,(R u65 Z237 65)⟩,⟨(R Z1017 u88 88),(R Z4413 u90 90),Z7324,(R Z1017 u88 88)⟩,⟨Z1808,Z5062,Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z5996,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3682,Z6916,(R u65 Z440 65)⟩,⟨(R u22 Z1194 22),Z4644,(R Z7551 u88 88),(R u22 Z1194 22)⟩,⟨Z2004,Z5262,Z2004,Z2004⟩,⟨(R u22 Z2771 22),Z6163,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨Z688,Z3990,(R Z7039 u88 88),Z688⟩,⟨Z1393,(R Z4819 u90 90),Z7851,Z1393⟩,⟨Z2169,(R Z5520 u90 90),Z2169,Z2169⟩,⟨(R u63 Z3025 63),(R Z6376 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3254 127),Z6696,(R u1 Z43 1)⟩,⟨(R u22 Z877 22),Z4208,(R Z7209 u88 88),(R u22 Z877 22)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z4978 u76 76) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2363,(R Z5806 u102 102),Z2363,Z2363⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3528,Z6809,(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1077 22),Z4466,Z7434,(R u22 Z1077 22)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5113 u90 90),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2549 49),(R Z6048 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z481,Z3739,(R Z6950 u88 88),Z481⟩,⟨Z1287,Z4704,Z7601,Z1287⟩,⟨(R u36 Z2035 36),Z5305,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6196,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨Z712,Z4028,Z7076,Z712⟩,⟨Z1409,(R Z4872 u102 102),Z1409,Z1409⟩,⟨(R u44 Z2197 44),(R (R Z5553 u90 90) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u116 Z3099 116),Z6434,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3291 127),Z6730,(R u1 Z104 1)⟩,⟨Z941,Z4322,Z7237,Z941⟩,⟨Z1627,(R Z5005 u76 76),Z1627,Z1627⟩,⟨(R Z2395 u102 102),Z5845,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3574,Z6849,(R u79 Z346 79)⟩,⟨(R u22 Z1093 22),(R Z4520 u102 102),(R Z7494 u88 88),(R u22 Z1093 22)⟩,⟨Z1923,Z5179,Z1923,Z1923⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6094,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u15 Z531 15),Z3842,Z6975,(R u15 Z531 15)⟩,⟨Z1304,(R (R Z4742 u76 76) u102 102),Z7672,Z1304⟩,⟨Z2113,Z5447,Z2113,Z2113⟩,⟨(R u113 Z2952 113),Z6242,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4070 u76 76),Z7100,(R u15 Z732 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z4899,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u44 Z2248 44),(R Z5586 u90 90),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3162 127),Z6490,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z179,Z3328,Z6754,Z179⟩,⟨Z975,Z4366,Z7276,Z975⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5034 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u44 Z2465 44),Z5960,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨Z390,Z3618,Z6895,Z390⟩,⟨Z1167,(R Z4592 u102 102),(R Z7522 u88 88),Z1167⟩,⟨Z1940,(R Z5227 u90 90),Z1940,Z1940⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6128,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u15 Z621 15),Z3877,Z7002,(R u15 Z621 15)⟩,⟨Z1364,(R Z4775 u102 102),Z7742,Z1364⟩,⟨Z2141,Z5489,Z2141,Z2141⟩,⟨Z2991,Z6310,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z754 79),(R Z4108 u76 76),Z7157,(R u79 Z754 79)⟩,⟨Z1493,(R Z4925 u76 76),Z1493,Z1493⟩,⟨Z2295,(R Z5676 u102 102),Z2295,Z2295⟩,⟨Z3210,Z6535,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u63 Z3237 63),Z6604,(R u65 Z29 65)⟩,⟨(R Z810 u76 76),Z4170,Z7195,(R Z810 u76 76)⟩,⟨(R u22 Z1514 22),(R Z4964 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2350,(R Z5791 u102 102),Z2350,Z2350⟩⟩,⟨⟨(R u22 Z261 22),Z3465,(R Z6793 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1032 22),(R Z4418 u90 90),(R Z7399 u88 88),(R u22 Z1032 22)⟩,⟨(R Z1814 u100 100),Z5091,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2533 113),Z6026,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3697,Z6934,(R u65 Z449 65)⟩,⟨Z1236,Z4656,Z7567,Z1236⟩,⟨Z2016,(R Z5278 u102 102),Z2016,Z2016⟩,⟨(R (R Z2804 u86 86) u102 102),Z6172,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z693,Z3998,Z7043,Z693⟩,⟨Z1397,Z4827,Z1397,Z1397⟩,⟨Z2180,(R Z5526 u90 90),Z2180,Z2180⟩,⟨(R u127 Z3050 127),(R Z6394 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3258 127),Z6712,(R u65 Z63 65)⟩,⟨(R Z914 u90 90),(R Z4220 u102 102),Z7215,(R Z914 u90 90)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z4985 u76 76),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2367,(R Z5812 u102 102),Z2367,Z2367⟩⟩,⟨⟨(R u15 Z314 15),Z3539,Z6817,(R u15 Z314 15)⟩,⟨(R u22 Z1081 22),(R Z4478 u102 102),Z7443,(R u22 Z1081 22)⟩,⟨Z1880,(R Z5139 u102 102),Z1880,Z1880⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6056,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z485,Z3759,(R Z6957 u88 88),Z485⟩,⟨Z1292,Z4716,Z7608,Z1292⟩,⟨(R u36 Z2043 36),(R Z5418 u90 90),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6206,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨Z716,Z4036,(R Z7083 u88 88),Z716⟩,⟨Z1413,Z4878,Z1413,Z1413⟩,⟨Z2231,(R Z5562 u90 90),Z2231,Z2231⟩,⟨(R u116 Z3115 116),Z6446,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 (R u120 Z3295 120) 127),Z6735,(R u65 Z118 65)⟩,⟨Z951,(R Z4336 u102 102),Z7241,Z951⟩,⟨Z1644,(R Z5010 u76 76),Z1644,Z1644⟩,⟨(R Z2399 u102 102),Z5858,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z359,Z3582,Z6862,Z359⟩,⟨(R u22 Z1098 22),Z4528,(R Z7501 u88 88),(R u22 Z1098 22)⟩,⟨Z1928,(R Z5208 u90 90),Z1928,Z1928⟩,⟨(R u113 Z2632 113),Z6102,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3854,Z6984,(R u79 Z556 79)⟩,⟨Z1308,(R Z4746 u76 76),Z7696,Z1308⟩,⟨Z2122,Z5456,Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6255,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4078 u76 76),Z7116,(R u79 Z742 79)⟩,⟨Z1468,(R (R Z4907 u76 76) u90 90),Z1468,Z1468⟩,⟨(R u44 Z2252 44),Z5601,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3166 127),Z6500,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3395,Z6760,(R (R Z191 u76 76) u100 100)⟩,⟨Z982,(R Z4374 u90 90),Z7288,Z982⟩,⟨(R u36 Z1723 36),(R Z5038 u76 76),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2503 u108 108),(R Z5974 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R Z400 u88 88),Z3637,Z6902,(R Z400 u88 88)⟩,⟨(R Z1176 u88 88),(R Z4602 u102 102),(R Z7529 u88 88),(R Z1176 u88 88)⟩,⟨Z1944,(R Z5233 u90 90),Z1944,Z1944⟩,⟨(R u113 Z2727 113),Z6136,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3881,Z7010,(R u79 Z646 79)⟩,⟨Z1370,Z4782,Z7755,Z1370⟩,⟨(R u44 Z2147 44),Z5497,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3002,Z6346,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z759 15),(R Z4120 u76 76),Z7172,(R u15 Z759 15)⟩,⟨Z1497,(R Z4930 u76 76),Z1497,Z1497⟩,⟨Z2317,(R Z5717 u102 102),Z2317,Z2317⟩,⟨Z3215,Z6544,Z3215,Z3215⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3220,Z6556,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R Z4136 u90 90),Z7177,(R u15 Z764 15)⟩,⟨Z1503,(R Z4936 u76 76),Z1503,Z1503⟩,⟨Z2327,Z5728,Z2327,Z2327⟩⟩,⟨⟨(R u1 Z201 1),Z3420,Z6766,(R u1 Z201 1)⟩,⟨Z1004,(R Z4390 u90 90),(R Z7307 u88 88),Z1004⟩,⟨(R Z1762 u100 100),(R Z5047 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2515 49),Z5986,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3668,Z6907,(R Z405 u88 88)⟩,⟨(R u22 Z1183 22),(R Z4618 u102 102),(R Z7538 u88 88),(R u22 Z1183 22)⟩,⟨Z1977,Z5241,Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z6146,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3895,Z7020,(R u79 Z658 79)⟩,⟨Z1381,Z4806,Z7774,Z1381⟩,⟨(R u44 Z2152 44),Z5508,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3013 u90 90),(R Z6358 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3247 63),Z6624,Z35⟩,⟨(R u113 (R u65 Z847 65) 113),Z4186,(R Z7202 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1519,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1519,Z1519⟩,⟨Z2356,(R Z5797 u102 102),Z2356,Z2356⟩⟩,⟨⟨Z275,Z3495,(R Z6799 u88 88),Z275⟩,⟨Z1064,Z4438,(R Z7409 u88 88),Z1064⟩,⟨(R u36 Z1822 36),Z5098,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2538 113),Z6032,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z460,Z3706,Z6942,Z460⟩,⟨Z1260,Z4676,Z7577,Z1260⟩,⟨Z2027,Z5290,Z2027,Z2027⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6184,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z702,(R Z4014 u102 102),Z7055,Z702⟩,⟨Z1402,Z4852,Z1402,Z1402⟩,⟨(R Z2185 u108 108),(R Z5535 u90 90),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3062 127),Z6408,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3263 127),Z6718,(R u65 Z68 65)⟩,⟨Z926,Z4238,Z7220,Z926⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4993 u76 76) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2380,Z5830,Z2380,Z2380⟩⟩,⟨⟨(R u79 Z331 79),Z3559,Z6828,(R u79 Z331 79)⟩,⟨(R u22 Z1086 22),Z4494,Z7478,(R u22 Z1086 22)⟩,⟨Z1911,(R Z5159 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2574 113),Z6064,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3764,Z6962,(R (R Z508 u76 76) u90 90)⟩,⟨Z1297,(R Z4733 u76 76),Z7622,Z1297⟩,⟨(R u120 Z2076 120),(R Z5424 u90 90),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u49 Z2920 49),Z6220,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z721,(R Z4052 u76 76),(R Z7091 u88 88),Z721⟩,⟨Z1429,Z4884,Z1429,Z1429⟩,⟨(R Z2240 u108 108),(R Z5571 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),Z6455,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3300 127),Z6747,(R u65 Z130 65)⟩,⟨Z966,Z4348,Z7250,Z966⟩,⟨(R Z1656 u88 88),(R (R Z5024 u76 76) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5871,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z376,Z3595,Z6884,Z376⟩,⟨Z1130,Z4538,(R Z7511 u88 88),Z1130⟩,⟨Z1933,Z5217,Z1933,Z1933⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z6114 u88 88),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨(R u44 Z580 44),Z3864,Z6992,(R u44 Z580 44)⟩,⟨Z1341,Z4753,Z7711,Z1341⟩,⟨Z2134,Z5463,Z2134,Z2134⟩,⟨Z2978,Z6290,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z747 79),(R Z4092 u76 76),Z7124,(R u79 Z747 79)⟩,⟨Z1479,(R Z4916 u76 76),Z1479,Z1479⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5630,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3198,Z6518,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3224,Z6566,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),Z4148,Z7186,(R u15 Z768 15)⟩,⟨Z1507,(R Z4955 u76 76),Z1507,Z1507⟩,⟨Z2342,Z5743,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z226 65),Z3452,(R Z6779 u88 88),(R u65 Z226 65)⟩,⟨(R u116 Z1011 116),(R Z4402 u90 90),(R Z7313 u88 88),(R u116 Z1011 116)⟩,⟨(R u36 Z1772 36),(R Z5053 u76 76),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2526 113),Z5992,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3675,Z6911,(R u1 Z426 1)⟩,⟨Z1188,Z4628,(R Z7546 u88 88),Z1188⟩,⟨Z1999,(R Z5259 u102 102),Z1999,Z1999⟩,⟨Z2750,Z6155,Z2750,Z2750⟩⟩,⟨⟨Z671,Z3978,Z7036,Z671⟩,⟨Z1389,Z4812,Z7813,Z1389⟩,⟨Z2156,(R Z5515 u90 90),Z2156,Z2156⟩,⟨(R Z3017 u90 90),(R Z6364 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3251 127),Z6667,(R u1 Z40 1)⟩,⟨Z864,Z4202,(R Z7206 u88 88),Z864⟩,⟨Z1536,(R (R Z4974 u76 76) u90 90),Z1536,Z1536⟩,⟨Z2360,(R Z5802 u102 102),Z2360,Z2360⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3506,(R Z6805 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),Z4456,Z7423,(R Z1072 u86 86)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5103 u90 90),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2546 49),Z6042,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z475,Z3735,(R Z6947 u88 88),Z475⟩,⟨(R Z1283 u90 90),Z4692,Z7589,(R Z1283 u90 90)⟩,⟨(R u36 Z2031 36),Z5297,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2849 127),Z6192,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z708,Z4022,Z7070,Z708⟩,⟨Z1406,(R Z4868 u102 102),Z1406,Z1406⟩,⟨Z2189,(R Z5541 u90 90),Z2189,Z2189⟩,⟨(R u44 Z3083 44),Z6424,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩⟩,⟨⟨⟨Z87,(R u63 Z3270 63),Z6722,Z87⟩,⟨Z936,Z4252,Z7231,Z936⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5001 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2387,Z5839,Z2387,Z2387⟩⟩,⟨⟨(R u79 Z341 79),Z3564,Z6841,(R u79 Z341 79)⟩,⟨(R u22 Z1090 22),Z4508,(R Z7490 u88 88),(R u22 Z1090 22)⟩,⟨(R Z1919 u102 102),(R Z5164 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2594,Z6076,Z2594,Z2594⟩⟩,⟨⟨Z512,Z3774,Z6971,Z512⟩,⟨Z1301,(R Z4738 u76 76),Z7646,Z1301⟩,⟨Z2108,Z5436,Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z6232,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4064 u76 76),Z7097,(R u15 Z727 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z4892,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 Z2245 44),(R Z5579 u90 90),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3152 127),Z6470,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3325,Z6751,(R u36 Z160 36)⟩,⟨Z971,Z4356,Z7263,Z971⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5029 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5951,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z380,Z3615,Z6889,Z380⟩,⟨Z1153,Z4550,(R Z7518 u88 88),Z1153⟩,⟨Z1937,(R Z5222 u90 90),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2686 116) 120),Z6122,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨Z618,Z3874,Z6999,Z618⟩,⟨Z1361,(R Z4770 u90 90),Z7739,Z1361⟩,⟨(R u44 Z2138 44),Z5484,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2988,Z6302,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z751 79),(R Z4100 u76 76),Z7136,(R u79 Z751 79)⟩,⟨Z1483,(R Z4922 u76 76),Z1483,Z1483⟩,⟨(R u44 Z2261 44),Z5656,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3202,Z6530,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3232 63),Z6588,(R u65 Z26 65)⟩,⟨(R u79 Z792 79),Z4160,Z7191,(R u79 Z792 79)⟩,⟨(R u22 Z1511 22),(R Z4960 u76 76),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2347,Z5752,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z239 65),Z3458,Z6784,(R u65 Z239 65)⟩,⟨Z1023,(R Z4414 u90 90),Z7332,Z1023⟩,⟨Z1809,(R Z5064 u102 102),Z1809,Z1809⟩,⟨(R u113 Z2530 113),Z6004,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3684,Z6919,(R u65 Z441 65)⟩,⟨(R u22 Z1196 22),Z4646,(R Z7562 u88 88),(R u22 Z1196 22)⟩,⟨Z2006,Z5264,Z2006,Z2006⟩,⟨(R u22 Z2773 22),Z6166,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z689,Z3992,Z7040,Z689⟩,⟨Z1394,(R Z4820 u90 90),Z1394,Z1394⟩,⟨Z2170,(R Z5521 u90 90),Z2170,Z2170⟩,⟨(R u63 Z3037 63),(R Z6378 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3255 127),Z6698,(R u1 Z44 1)⟩,⟨Z879,Z4210,(R Z7211 u88 88),Z879⟩,⟨(R Z1549 u90 90),(R Z4980 u76 76),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2364,(R Z5807 u102 102),Z2364,Z2364⟩⟩,⟨⟨Z300,Z3531,Z6812,Z300⟩,⟨(R u22 Z1078 22),Z4468,Z7435,(R u22 Z1078 22)⟩,⟨Z1871,(R Z5114 u90 90),Z1871,Z1871⟩,⟨(R u49 Z2550 49),Z6050,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z482,Z3741,(R Z6951 u88 88),Z482⟩,⟨Z1289,Z4706,Z7604,Z1289⟩,⟨(R u36 Z2037 36),Z5308,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u120 Z2888 120),Z6200,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z713,Z4030,Z7080,Z713⟩,⟨Z1410,(R Z4874 u102 102),Z1410,Z1410⟩,⟨(R u44 Z2198 44),(R (R Z5554 u90 90) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u116 Z3106 116),Z6435,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u120 Z3292 120) 127),Z6731,(R u65 Z115 65)⟩,⟨Z948,Z4326,Z7238,Z948⟩,⟨Z1629,(R Z5006 u76 76),Z1629,Z1629⟩,⟨(R Z2396 u102 102),Z5848,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z349,Z3575,Z6854,Z349⟩,⟨(R u22 Z1094 22),Z4522,(R Z7497 u88 88),(R u22 Z1094 22)⟩,⟨Z1925,Z5181,Z1925,Z1925⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6096,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u79 Z550 79),Z3847,Z6980,(R u79 Z550 79)⟩,⟨Z1305,(R Z4743 u76 76),Z7688,Z1305⟩,⟨Z2115,Z5450,Z2115,Z2115⟩,⟨(R u113 Z2953 113),Z6246,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4072 u76 76),Z7101,(R u15 Z734 15)⟩,⟨Z1447,Z4903,Z1447,Z1447⟩,⟨(R u44 Z2249 44),Z5591,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3163 127),Z6492,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3380,Z6755,(R Z188 u76 76)⟩,⟨Z976,Z4368,Z7277,Z976⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,Z5962,Z2478,Z2478⟩⟩,⟨⟨Z392,Z3619,Z6897,Z392⟩,⟨Z1168,(R Z4594 u102 102),(R Z7523 u88 88),Z1168⟩,⟨Z1941,(R Z5228 u90 90),Z1941,Z1941⟩,⟨Z2700,Z6130,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z622 15),Z3878,Z7007,(R u15 Z622 15)⟩,⟨Z1366,Z4776,Z7744,Z1366⟩,⟨Z2144,Z5490,Z2144,Z2144⟩,⟨Z2992,Z6311,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z755 79),(R Z4114 u76 76),Z7159,(R u79 Z755 79)⟩,⟨Z1494,(R Z4926 u76 76),Z1494,Z1494⟩,⟨Z2300,Z5688,Z2300,Z2300⟩,⟨Z3211,Z6536,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u63 Z3238 63),Z6607,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4172,Z7196,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u22 Z1515 22),(R Z4965 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2351,(R Z5792 u102 102),Z2351,Z2351⟩⟩,⟨⟨Z262,Z3467,(R Z6794 u88 88),Z262⟩,⟨Z1037,(R Z4420 u90 90),(R Z7400 u88 88),Z1037⟩,⟨(R Z1815 u100 100),(R Z5093 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2534 113),Z6027,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3699,Z6935,(R u65 Z450 65)⟩,⟨Z1238,Z4658,Z7568,Z1238⟩,⟨Z2019,(R Z5279 u102 102),Z2019,Z2019⟩,⟨Z2806,Z6174,Z2806,Z2806⟩⟩,⟨⟨Z694,Z4000,Z7044,Z694⟩,⟨Z1398,Z4836,Z1398,Z1398⟩,⟨Z2181,(R Z5528 u90 90),Z2181,Z2181⟩,⟨(R u127 Z3051 127),(R Z6398 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3259 127),Z6713,(R u65 Z64 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4224,Z7216,(R (R Z915 u86 86) u90 90)⟩,⟨Z1553,(R Z4987 u76 76),Z1553,Z1553⟩,⟨Z2368,(R Z5816 u102 102),Z2368,Z2368⟩⟩,⟨⟨(R u15 Z315 15),Z3540,Z6818,(R u15 Z315 15)⟩,⟨(R u22 Z1082 22),Z4482,Z7446,(R u22 Z1082 22)⟩,⟨Z1886,Z5144,Z1886,Z1886⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6058,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z492,Z3760,(R Z6958 u88 88),Z492⟩,⟨Z1293,Z4718,Z7611,Z1293⟩,⟨Z2045,(R Z5419 u90 90),Z2045,Z2045⟩,⟨(R u120 Z2899 120),Z6208,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z717,Z4042,(R Z7084 u88 88),Z717⟩,⟨Z1414,Z4879,Z1414,Z1414⟩,⟨Z2235,(R Z5564 u90 90),Z2235,Z2235⟩,⟨(R Z3120 u108 108),Z6448,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3296 127),Z6736,(R u65 Z126 65)⟩,⟨Z960,Z4338,Z7246,Z960⟩,⟨Z1645,(R Z5011 u76 76),Z1645,Z1645⟩,⟨(R Z2400 u102 102),Z5859,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z365,Z3589,Z6867,Z365⟩,⟨(R u22 Z1100 22),Z4530,(R Z7502 u88 88),(R u22 Z1100 22)⟩,⟨Z1929,Z5211,Z1929,Z1929⟩,⟨(R u113 Z2633 113),Z6104,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3858,Z6985,(R u79 Z557 79)⟩,⟨Z1309,(R Z4747 u76 76),Z7697,Z1309⟩,⟨Z2128,Z5457,Z2128,Z2128⟩,⟨Z2961,Z6258,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z743 79),(R Z4080 u76 76),Z7118,(R u79 Z743 79)⟩,⟨Z1469,(R Z4910 u76 76),Z1469,Z1469⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5604,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3175,Z6502,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3397,Z6762,(R (R Z192 u76 76) u100 100)⟩,⟨Z984,(R Z4378 u90 90),Z7289,Z984⟩,⟨Z1737,(R Z5040 u76 76),Z1737,Z1737⟩,⟨Z2504,(R Z5976 u88 88),Z2504,Z2504⟩⟩,⟨⟨Z401,Z3639,(R Z6903 u88 88),Z401⟩,⟨(R Z1177 u88 88),(R Z4604 u102 102),(R Z7530 u88 88),(R Z1177 u88 88)⟩,⟨Z1945,Z5236,Z1945,Z1945⟩,⟨(R u113 Z2731 113),Z6138,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3882,Z7012,(R u79 Z647 79)⟩,⟨Z1371,Z4783,Z7758,Z1371⟩,⟨(R u44 Z2148 44),Z5499,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3003,(R Z6350 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z760 15),Z4122,Z7173,(R u15 Z760 15)⟩,⟨Z1499,(R Z4931 u76 76),Z1499,Z1499⟩,⟨Z2318,(R Z5718 u102 102),Z2318,Z2318⟩,⟨Z3216,Z6546,Z3216,Z3216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3221,Z6562,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4140,Z7178,(R u15 Z765 15)⟩,⟨Z1504,(R (R Z4952 u76 76) u90 90),Z1504,Z1504⟩,⟨Z2329,Z5730,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z213 1),Z3433,Z6767,(R u1 Z213 1)⟩,⟨(R u116 Z1005 116),(R Z4392 u90 90),(R Z7308 u88 88),(R u116 Z1005 116)⟩,⟨(R Z1763 u102 102),(R Z5049 u76 76),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2518 49),Z5988,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z406,Z3670,Z6908,Z406⟩,⟨(R u22 Z1184 22),(R Z4620 u102 102),(R Z7539 u88 88),(R u22 Z1184 22)⟩,⟨Z1978,Z5243,Z1978,Z1978⟩,⟨(R u113 Z2743 113),Z6147,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3915,Z7026,(R u79 Z659 79)⟩,⟨Z1382,Z4808,Z7796,Z1382⟩,⟨Z2153,(R Z5509 u90 90),Z2153,Z2153⟩,⟨(R Z3014 u90 90),(R Z6360 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3248 127),Z6652,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4188,(R Z7203 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u22 Z1520 22),(R (R Z4971 u76 76) u90 90),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2357,(R Z5798 u102 102),Z2357,Z2357⟩⟩,⟨⟨Z284,Z3496,(R Z6800 u88 88),Z284⟩,⟨Z1069,Z4444,(R Z7410 u88 88),Z1069⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5100,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2539 113),Z6034,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z465,Z3726,Z6944,Z465⟩,⟨Z1273,Z4678,Z7580,Z1273⟩,⟨Z2028,Z5292,Z2028,Z2028⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6186,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z705,(R Z4016 u102 102),Z7057,Z705⟩,⟨Z1403,Z4853,Z1403,Z1403⟩,⟨(R Z2186 u108 108),(R Z5536 u90 90),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3063 127),Z6410,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3265 63),Z6719,(R u65 Z69 65)⟩,⟨Z927,Z4240,Z7221,Z927⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4995 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2381,Z5831,Z2381,Z2381⟩⟩,⟨⟨(R u79 Z334 79),Z3560,Z6837,(R u79 Z334 79)⟩,⟨(R u22 Z1087 22),Z4498,Z7484,(R u22 Z1087 22)⟩,⟨Z1912,(R Z5160 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2575 113),Z6068,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3765,Z6963,(R (R Z509 u76 76) u90 90)⟩,⟨Z1298,(R Z4734 u76 76),Z7636,Z1298⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5427 u90 90),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u49 Z2921 49),Z6226,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z722,(R Z4054 u76 76),(R Z7093 u88 88),Z722⟩,⟨Z1438,Z4887,Z1438,Z1438⟩,⟨Z2241,(R Z5573 u90 90),Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6456,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z141,Z3317,Z6748,Z141⟩,⟨Z967,Z4350,Z7255,Z967⟩,⟨(R Z1657 u88 88),(R (R Z5025 u76 76) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5911,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z377,Z3596,Z6886,Z377⟩,⟨Z1141,Z4540,(R Z7512 u88 88),Z1141⟩,⟨Z1934,Z5218,Z1934,Z1934⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z6116 u88 88),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨(R u44 Z581 44),Z3866,Z6993,(R u44 Z581 44)⟩,⟨Z1343,(R Z4759 u102 102),Z7716,Z1343⟩,⟨Z2135,(R Z5477 u102 102),Z2135,Z2135⟩,⟨Z2980,Z6292,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z748 79),(R Z4094 u76 76),Z7127,(R u79 Z748 79)⟩,⟨Z1480,(R Z4917 u76 76),Z1480,Z1480⟩,⟨(R u44 Z2258 44),Z5639,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3199,Z6519,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3225,Z6567,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z4154 u102 102),(R Z7188 u88 88),(R u79 Z786 79)⟩,⟨(R u22 Z1508 22),(R (R Z4957 u76 76) u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2343,Z5745,Z2343,Z2343⟩⟩,⟨⟨(R u65 Z227 65),Z3454,Z6780,(R u65 Z227 65)⟩,⟨(R u116 Z1012 116),(R Z4406 u90 90),(R Z7316 u88 88),(R u116 Z1012 116)⟩,⟨(R u36 Z1773 36),(R Z5056 u76 76),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2527 113),Z5994,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3677,Z6913,(R u65 Z434 65)⟩,⟨Z1190,Z4634,(R Z7548 u88 88),Z1190⟩,⟨Z2001,Z5260,Z2001,Z2001⟩,⟨Z2753,Z6156,Z2753,Z2753⟩⟩,⟨⟨Z677,Z3980,Z7037,Z677⟩,⟨Z1390,(R Z4813 u90 90),Z7832,Z1390⟩,⟨Z2167,(R Z5517 u90 90),Z2167,Z2167⟩,⟨Z3018,(R Z6368 u88 88),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3252 127),Z6672,(R u1 Z41 1)⟩,⟨(R u22 Z875 22),Z4204,(R Z7207 u88 88),(R u22 Z875 22)⟩,⟨Z1542,(R (R Z4975 u76 76) u90 90),Z1542,Z1542⟩,⟨Z2361,(R Z5803 u102 102),Z2361,Z2361⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3525,Z6807,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),Z4462,Z7425,(R Z1074 u86 86)⟩,⟨(R u36 Z1831 36),(R Z5104 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2547 49),(R Z6045 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z476,Z3737,(R Z6948 u88 88),Z476⟩,⟨(R Z1285 u90 90),Z4694,Z7596,(R Z1285 u90 90)⟩,⟨Z2032,Z5299,Z2032,Z2032⟩,⟨(R u127 Z2850 127),Z6194,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z710,Z4024,Z7073,Z710⟩,⟨Z1407,(R Z4869 u102 102),Z1407,Z1407⟩,⟨(R u44 Z2191 44),(R (R Z5551 u90 90) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3087 44),Z6426,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3271 63),Z6724,(R u1 Z91 1)⟩,⟨Z937,(R Z4314 u90 90),Z7234,Z937⟩,⟨Z1606,(R (R Z5003 u76 76) u102 102),Z1606,Z1606⟩,⟨Z2390,Z5841,Z2390,Z2390⟩⟩,⟨⟨(R u79 Z343 79),Z3566,Z6846,(R u79 Z343 79)⟩,⟨(R u22 Z1091 22),Z4510,(R Z7491 u88 88),(R u22 Z1091 22)⟩,⟨(R Z1920 u102 102),Z5167,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2608 49),Z6078,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3823,Z6972,(R u15 Z518 15)⟩,⟨Z1302,(R Z4739 u76 76),Z7650,Z1302⟩,⟨Z2110,Z5439,Z2110,Z2110⟩,⟨(R u113 Z2946 113),Z6234,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4066 u76 76) u90 90),Z7098,(R u15 Z730 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z4894,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u44 Z2246 44),(R Z5582 u90 90),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3153 127),Z6472,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3326,Z6752,(R u36 Z161 36)⟩,⟨Z972,Z4362,Z7264,Z972⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5031 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5958,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z383,Z3616,Z6890,Z383⟩,⟨Z1154,Z4552,(R Z7520 u88 88),Z1154⟩,⟨Z1938,(R Z5224 u90 90),Z1938,Z1938⟩,⟨(R u116 Z2688 116),Z6124,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u15 Z619 15),Z3875,Z7000,(R u15 Z619 15)⟩,⟨Z1362,Z4772,Z7740,Z1362⟩,⟨(R u44 Z2139 44),Z5486,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2989,Z6304,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z752 79),(R Z4104 u76 76),Z7144,(R u79 Z752 79)⟩,⟨Z1490,(R (R Z4923 u76 76) u90 90),Z1490,Z1490⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5661,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3203,Z6532,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3234 63),Z6596,(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z4164,Z7192,(R u79 Z793 79)⟩,⟨Z1512,(R Z4961 u76 76),Z1512,Z1512⟩,⟨Z2348,(R Z5789 u102 102),Z2348,Z2348⟩⟩,⟨⟨Z247,Z3460,Z6791,Z247⟩,⟨(R u22 Z1025 22),(R Z4415 u90 90),Z7381,(R u22 Z1025 22)⟩,⟨(R Z1812 u100 100),Z5071,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2531 113),Z6006,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3686,Z6921,(R u65 Z446 65)⟩,⟨Z1199,Z4648,(R Z7563 u88 88),Z1199⟩,⟨Z2010,Z5266,Z2010,Z2010⟩,⟨(R u120 Z2781 120),Z6168,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z690,(R Z3994 u90 90),Z7041,Z690⟩,⟨Z1395,(R Z4822 u90 90),Z1395,Z1395⟩,⟨Z2172,(R (R Z5523 u90 90) u102 102),Z2172,Z2172⟩,⟨(R u127 Z3045 127),(R Z6386 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3256 127),Z6700,(R u1 Z45 1)⟩,⟨Z888,Z4212,(R Z7213 u88 88),Z888⟩,⟨(R Z1550 u86 86),(R (R Z4982 u76 76) u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2365,(R Z5809 u102 102),Z2365,Z2365⟩⟩,⟨⟨(R u15 Z308 15),Z3536,Z6814,(R u15 Z308 15)⟩,⟨(R u22 Z1079 22),Z4470,Z7437,(R u22 Z1079 22)⟩,⟨Z1873,(R Z5118 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2551 49),Z6052,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z483,Z3756,(R Z6952 u88 88),Z483⟩,⟨Z1290,Z4708,Z7605,Z1290⟩,⟨Z2039,Z5309,Z2039,Z2039⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6202,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z714,Z4032,Z7081,Z714⟩,⟨Z1411,Z4876,Z1411,Z1411⟩,⟨Z2229,(R (R Z5555 u90 90) u102 102),Z2229,Z2229⟩,⟨(R u116 Z3108 116),Z6436,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3293 127),Z6733,(R u65 Z116 65)⟩,⟨Z949,Z4328,Z7239,Z949⟩,⟨Z1630,(R Z5007 u76 76),Z1630,Z1630⟩,⟨Z2397,Z5849,Z2397,Z2397⟩⟩,⟨⟨Z353,Z3578,Z6855,Z353⟩,⟨(R u22 Z1095 22),Z4524,(R Z7499 u88 88),(R u22 Z1095 22)⟩,⟨Z1926,Z5186,Z1926,Z1926⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6098,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u79 Z551 79),Z3848,Z6982,(R u79 Z551 79)⟩,⟨Z1306,(R Z4744 u76 76),Z7691,Z1306⟩,⟨Z2119,Z5452,Z2119,Z2119⟩,⟨(R u113 Z2955 113),Z6250,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4074 u76 76),Z7106,(R u15 Z735 15)⟩,⟨Z1452,(R Z4904 u76 76),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5599 u102 102),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3164 127),Z6494,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3392,Z6756,(R (R Z189 u76 76) u100 100)⟩,⟨Z978,(R Z4370 u90 90),Z7281,Z978⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5036 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2501 u108 108),Z5964,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z394,Z3620,Z6899,Z394⟩,⟨Z1171,(R Z4596 u102 102),(R Z7524 u88 88),Z1171⟩,⟨Z1942,(R Z5229 u90 90),Z1942,Z1942⟩,⟨(R u49 Z2706 49),Z6131,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3879,Z7008,(R u15 Z634 15)⟩,⟨Z1367,Z4777,Z7746,Z1367⟩,⟨Z2145,Z5492,Z2145,Z2145⟩,⟨Z2994,Z6336,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z757 79),(R Z4116 u76 76),Z7162,(R u79 Z757 79)⟩,⟨Z1495,(R (R Z4928 u76 76) u102 102),Z1495,Z1495⟩,⟨Z2304,Z5694,Z2304,Z2304⟩,⟨Z3212,Z6539,Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z3239 63),Z6615,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4174,Z7198,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1516,(R (R Z4966 u76 76) u90 90),Z1516,Z1516⟩,⟨Z2352,(R Z5794 u102 102),Z2352,Z2352⟩⟩,⟨⟨(R u22 Z263 22),Z3488,(R Z6795 u88 88),(R u22 Z263 22)⟩,⟨Z1038,Z4422,(R Z7401 u88 88),Z1038⟩,⟨Z1817,Z5094,Z1817,Z1817⟩,⟨(R u113 Z2535 113),Z6028,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3701,Z6936,(R u65 Z452 65)⟩,⟨Z1239,Z4660,Z7569,Z1239⟩,⟨Z2022,(R Z5281 u102 102),Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R Z6178 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z695,Z4002,Z7046,Z695⟩,⟨Z1399,Z4847,Z1399,Z1399⟩,⟨Z2182,(R Z5530 u90 90),Z2182,Z2182⟩,⟨(R u127 Z3056 127),Z6402,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3260 127),Z6714,(R u65 Z65 65)⟩,⟨Z917,Z4226,Z7217,Z917⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4989 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2375,Z5818,Z2375,Z2375⟩⟩,⟨⟨(R u15 Z318 15),Z3542,Z6822,(R u15 Z318 15)⟩,⟨(R u22 Z1083 22),Z4486,Z7460,(R u22 Z1083 22)⟩,⟨Z1894,Z5146,Z1894,Z1894⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6060,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z503,Z3761,Z6959,Z503⟩,⟨Z1294,Z4720,Z7612,Z1294⟩,⟨(R u36 Z2048 36),(R Z5420 u90 90),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u120 (R u116 Z2902 116) 120),Z6210,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨Z718,Z4044,(R Z7085 u88 88),Z718⟩,⟨Z1420,Z4881,Z1420,Z1420⟩,⟨(R Z2236 u108 108),(R Z5567 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,Z6450,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3297 127),Z6737,(R u65 Z127 65)⟩,⟨Z961,Z4340,Z7247,Z961⟩,⟨(R Z1653 u88 88),(R (R Z5021 u76 76) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2401,Z5864,Z2401,Z2401⟩⟩,⟨⟨Z369,Z3591,Z6879,Z369⟩,⟨(R u22 Z1101 22),Z4532,(R Z7503 u88 88),(R u22 Z1101 22)⟩,⟨Z1930,(R Z5213 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2634 113),Z6106,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3859,Z6986,(R Z562 u76 76)⟩,⟨Z1310,(R Z4749 u76 76),Z7703,Z1310⟩,⟨Z2130,Z5459,Z2130,Z2130⟩,⟨Z2965,Z6270,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4086 u76 76) u102 102),Z7119,(R u79 Z744 79)⟩,⟨Z1470,(R (R Z4912 u76 76) u102 102),Z1470,Z1470⟩,⟨(R u44 Z2254 44),Z5606,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3177,Z6506,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3412,Z6763,(R (R Z193 u76 76) u100 100)⟩,⟨Z987,(R Z4380 u90 90),Z7292,Z987⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5041 u76 76),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2505 u108 108),Z5980,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R Z402 u88 88),Z3641,Z6904,(R Z402 u88 88)⟩,⟨(R Z1179 u88 88),(R Z4606 u102 102),(R Z7532 u88 88),(R Z1179 u88 88)⟩,⟨Z1946,(R Z5238 u102 102),Z1946,Z1946⟩,⟨(R u113 Z2732 113),Z6139,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3883,Z7014,(R u79 Z648 79)⟩,⟨Z1375,(R Z4799 u90 90),Z7764,Z1375⟩,⟨(R u44 Z2149 44),Z5501,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3005,(R Z6352 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z761 15),Z4124,(R Z7174 u88 88),(R u15 Z761 15)⟩,⟨Z1500,(R Z4932 u76 76),Z1500,Z1500⟩,⟨Z2319,(R Z5721 u102 102),Z2319,Z2319⟩,⟨Z3217,Z6547,Z3217,Z3217⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36970 ok36970)
