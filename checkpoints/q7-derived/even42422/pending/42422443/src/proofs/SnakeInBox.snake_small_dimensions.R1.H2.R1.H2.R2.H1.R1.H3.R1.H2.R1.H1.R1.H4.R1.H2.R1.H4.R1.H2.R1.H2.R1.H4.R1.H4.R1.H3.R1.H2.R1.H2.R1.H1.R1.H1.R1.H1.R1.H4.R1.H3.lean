import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s35491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 8707908119275567382548) (lf 57349)) (node (lf 30239724216359) (lf 1135009371618508858) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583311200390) (lf 6715389554328785485864) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404841) (lf 9298240000213807661152) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885804043) (lf 3277149) (lf 114362497499206) (lf 2885804043)) (node (lf 1433647) (lf 7084252365015470014480) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 8855220876281263800364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 13959422032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 954852740864573456) (lf 7453376419664914595896) (lf 14161207443)) (node (lf 101717107859607) (lf 9298140877041540218896) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 113261375242286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443580601) (lf 1099000917913403462) (lf 16443580601) (lf 16443580601))) (node (node (lf 1286173) (lf 1080956280485314600) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 1135030259721961496) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709622460577) (lf 8855364999165921312826) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056383) (lf 882780299929878536) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335431) (lf 3522875) (lf 108863060230186) (lf 1335431)) (node (lf 1384489) (lf 14631067738) (lf 1384489) (lf 1384489)) (node (lf 14027415749) (lf 9297942731852075089960) (lf 14027415749) (lf 14027415749)) (node (lf 16846250187) (lf 1004417075240370184) (lf 16846250187) (lf 16846250187))) (node (node (lf 1417355) (lf 3228009) (lf 127557308317776) (lf 1417355)) (node (lf 4362461225) (lf 9297915697060171284496) (lf 4362461225) (lf 4362461225)) (node (lf 8929206034056095482002) (lf 8855256905078282829868) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 15839518828) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840614172431630340) (lf 105564055535640) (lf 8560262128882793775160) (lf 83418980840614172431630340)) (node (lf 31339638497305) (lf 837761893560287256) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272279) (lf 12482723892) (lf 15101272279) (lf 15101272279)) (node (lf 16980599027) (lf 1044949469739343952) (lf 16980599027) (lf 16980599027))) (node (node (lf 846764701413228692) (lf 981891932693938220) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1135012671898615964) (lf 8043555121041219354652) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1876131) (lf 8265105220901695832128) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 115458653700116) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1613957) (lf 3211591) (lf 127555295051826) (lf 1613957)) (node (lf 127555698237606) (lf 981901280086278228) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405666967751) (lf 7822257249148155150376) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726061) (lf 891794096455729172) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301723143) (lf 3449251) (lf 134156257230956) (lf 5301723143)) (node (lf 11216124825265393434640) (lf 8855220860888101011472) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 48933972254741) (lf 119858310889516) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 882803389875388466) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642899) (lf 107212853116956) (lf 8560235109484052758588) (lf 14429642899)) (node (lf 103916399648923) (lf 1080958476085461016) (lf 103916399648923) (lf 103916399648923)) (node (lf 999919527894007962) (lf 1008919572671742004) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68726792364093) (lf 127550328922204) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826971) (lf 102265520603188) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151800) (lf 7084387479601361141788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 138552827412566) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 7305739396888977145876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 111063291478076) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 1135030264486920288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513271052884099088) (lf 7896161319033439420456) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194319) (lf 14966734898) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940559) (lf 734172510832263184) (lf 936842187156095018) (lf 14026940559)) (node (lf 33538661834773) (lf 9298023783451228373008) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098997070630109380) (lf 8855446056262632734764) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023655) (lf 891820484734795844) (lf 2023655) (lf 2023655))) (node (node (lf 84628054252200188107210760) (lf 878296496611885096) (lf 8560262142076933308496) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 13825064984) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 7822284278442500816950) (lf 1826911) (lf 1826911)) (node (lf 1153060609204256956) (lf 118756383326216) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 6509830161) (lf 954870335600754742) (lf 6509830161) (lf 6509830161)) (node (lf 1459221259480481796) (lf 8043708243428550230044) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 9298239990318203011150) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 9002893894868871446548) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548869) (lf 3309875) (lf 103365233573926) (lf 548869)) (node (lf 100617059377319) (lf 927847087293972544) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 7600833269868454576168) (lf 1663051) (lf 1663051)) (node (lf 15638241449) (lf 127556167467103) (lf 15638241449) (lf 15638241449))) (node (node (lf 1269899) (lf 3440993) (lf 127556637229126) (lf 1269899)) (node (lf 131403384971431) (lf 8855139796094808195088) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 864785690750517292) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507057856721) (lf 14966997074) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 981891930814890000) (lf 7748542339243313807416) (lf 1220629)) (node (lf 9076653869361651925142) (lf 756690501989793816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 131953073193006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248755897) (lf 972888576562495562) (lf 17248755897) (lf 17248755897))) (node (node (lf 10478164982626875818004) (lf 94568939159596) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 103916399599773) (lf 7084306414808068325404) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564843680) (lf 113262583201856) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1958111) (lf 9002956938666584981512) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3440961) (lf 118758665027626) (lf 1597579)) (node (lf 31338833174537) (lf 16107462768) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906513093) (lf 954855485616848936) (lf 15906513093) (lf 15906513093)) (node (lf 1941613) (lf 122604674056200) (lf 1941613) (lf 1941613))) (node (node (lf 11611119761) (lf 3244397) (lf 14093615186) (lf 11611119761)) (node (lf 7583834159) (lf 6862963493724590800912) (lf 7583834159) (lf 7583834159)) (node (lf 64327403610195) (lf 7822257251347178405932) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662547) (lf 882796792805621798) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 117660831105048) (lf 1098979471933538360) (lf 117108525670533)) (node (lf 12416639145) (lf 1008898681950502936) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278219) (lf 954868679756480564) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 1004421478253002834) (lf 16846315739) (lf 16846315739))) (node (node (lf 221207) (lf 1135001675037114412) (lf 221207) (lf 221207)) (node (lf 516151) (lf 7084333436405832597532) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 117661569302606) (lf 1892515) (lf 1892515)) (node (lf 2105537) (lf 129752305074196) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 107764488110136) (lf 4764803079)) (node (lf 127555698237576) (lf 1008923975214694486) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092566125297862) (lf 7822284270745919422504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517101) (lf 1004418175557320724) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3416479) (lf 7453313359374526644262) (lf 11745239183)) (node (lf 92487031319406406267060242) (lf 954842291477315600) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672045589) (lf 7822347323339725979692) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101521842143284) (lf 860290895269298232) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 963870385950048390) (lf 10940022812) (lf 8707908141265799938108) (lf 963870385950048390)) (node (lf 138001394393243) (lf 1080959575597105176) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555817045) (lf 1008922871206674484) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245805) (lf 1062977062656868447) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564815) (lf 116561319460916) (lf 1564815) (lf 1564815)) (node (lf 1597507) (lf 105563585773596) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 131956428636256) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 7969822183543728963604) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061023700435124228) (lf 3293523) (lf 12617220156) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 774698303697911824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 9298113868637915480104) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 12819333180) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 774708755769425936) (lf 7674692309255023198258) (lf 14027071633)) (node (lf 64325524332597) (lf 119856431841296) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098995421161226388) (lf 837765192095268910) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880247) (lf 1004418178778546244) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 819747502097350696) (lf 972892974407680082) (lf 6107144219)) (node (lf 33539064438813) (lf 15033171992) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 123157516910646) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 134149546344456) (lf 1007735) (lf 1007735))) (node (node (lf 15100813469) (lf 1080963977066709046) (lf 15100813469) (lf 15100813469)) (node (lf 14295801989) (lf 8043735265026314502172) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 8855419056655101018196) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 7748569341049868779540) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 11140825126) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1008911880586788928) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328513094792527882) (lf 8855211866882985787432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 9127583752) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476885643) (lf 3539297) (lf 115462277578826) (lf 11476885643)) (node (lf 1071961176664260774) (lf 6715371526736136437776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 1008900880973856812) (lf 133604958691475) (lf 133604958691475)) (node (lf 1085498367919587536) (lf 1564764) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46731190542357) (lf 1080971122617221136) (lf 7748569360841078079544) (lf 46731190542357)) (node (lf 35737953558581) (lf 954848888546885656) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 8265123225404600696878) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153056760913395896) (lf 1062972121162809418) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10478164998020239958036) (lf 864785697394393132) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139101174472877) (lf 8855193845887406506012) (lf 139101174472877) (lf 139101174472877)) (node (lf 942181) (lf 123158187999296) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 93468420816916) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3547567) (lf 134151828045866) (lf 1089541)) (node (lf 7046897705) (lf 954876383787122766) (lf 7046897705) (lf 7046897705)) (node (lf 129756332376260) (lf 6863008542915004121128) (lf 129756332376260) (lf 129756332376260)) (node (lf 68726792429613) (lf 12819005460) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1286277) (lf 3457393) (lf 127557845188696) (lf 1286277)) (node (lf 7583670313) (lf 7822194185559232315408) (lf 7583670313) (lf 7583670313)) (node (lf 51132995624981) (lf 7822284272944942678060) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 1044926379995160614) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558232961156) (lf 138549404860440) (lf 9002893916859104002108) (lf 116558232961156)) (node (lf 33539064487979) (lf 94561490010136) (lf 33539064487979) (lf 33539064487979)) (node (lf 50033349713947) (lf 13825065012) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 1062964968028889170) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 13087653934) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 837755296490618908) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 117661971955796) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 7748380189865518874644) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 115461069619256) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 116559507521576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 1062930883168428052) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222791) (lf 3383707) (lf 7748515307749944885286) (lf 11745222791)) (node (lf 837769598262853778) (lf 7084369458605781860368) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307530389) (lf 8043735273822407524396) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549861) (lf 1004421476508172344) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 963877533110681628) (lf 9002956971651933814852) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 131948911951896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 1008926169741606964) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719037) (lf 9002677715489687502856) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214830105) (lf 123158389325876) (lf 2214830105) (lf 2214830105)) (node (lf 680003) (lf 113260167282716) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 8265096221399022469198) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 7453331363877431509012) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92918464454791) (lf 3424599) (lf 114362363281476) (lf 92918464454791)) (node (lf 59927477723179) (lf 864770297587499024) (lf 59927477723179) (lf 59927477723179)) (node (lf 15101206673) (lf 9298167911833444024360) (lf 15101206673) (lf 15101206673)) (node (lf 1974385) (lf 14966882372) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 819744752043212816) (lf 1062947375842820146) (lf 3422724115)) (node (lf 31339772796967) (lf 7822347307946563190800) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 1080959575597154350) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896681) (lf 1044942872669577284) (lf 16577896681) (lf 16577896681))) (node (node (lf 12550643867) (lf 864783498371137576) (lf 8707908156658962727000) (lf 12550643867)) (node (lf 35738221977629) (lf 981901273039798296) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 8265105215404137693238) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 6936804508817045258248) (lf 2105595) (lf 2105595))) (node (node (lf 1008911880453062800) (lf 13087752250) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736550504854511682) (lf 8265105201110486532124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 9298239993616737894484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 7969939277134040809492) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 97867943788586) (lf 1335429)) (node (lf 8486322024707362447522) (lf 13826023502) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772278987) (lf 95668786282536) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 882780300131205128) (lf 16846266603) (lf 16846266603))) (node (node (lf 11611021451) (lf 3309923) (lf 134153975529546) (lf 11611021451)) (node (lf 3154485289) (lf 7822176171160722800656) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056162730178) (lf 100067101294636) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 15570108511) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465157) (lf 94568939094040) (lf 9002947957855609290808) (lf 29139004465157)) (node (lf 35737953558553) (lf 1134992876326060056) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549287205854937112) (lf 954863182198259764) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2056315) (lf 972891875097378896) (lf 2056315) (lf 2056315))) (node (node (lf 10805813397) (lf 13087637548) (lf 10805813397) (lf 10805813397)) (node (lf 1135012671898730668) (lf 7084324429206577840156) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892581) (lf 8043735284817523802176) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 107762072190996) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122437) (lf 3260741) (lf 108863597101106) (lf 1122437)) (node (lf 128105521160359) (lf 1080977171206242382) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 8855256902879259574312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 828743701672427540) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3195253) (lf 15838576732) (lf 1171471)) (node (lf 4362412049) (lf 783705503489703952) (lf 4362412049) (lf 4362412049)) (node (lf 51133264076869) (lf 9298023798844391161900) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 1062942977796333610) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 774708756574732316) (lf 8560199080687033729084) (lf 3691192343)) (node (lf 94905178124558541550665770) (lf 927836086473162776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855819) (lf 15033172020) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558077) (lf 122610042765400) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1826977) (lf 1008913530592428078) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 1080949679992504348) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 138552693194836) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 7231925398996240449556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 129754720993336) (lf 13355835527)) (node (lf 129204361732267) (lf 1135026965952036954) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434513) (lf 131952670539816) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 14966636582) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 94568939282476) (lf 6789203553321033809962) (lf 1187857)) (node (lf 8929061901273685835922) (lf 105562780467216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704738771141) (lf 8043744281021662281772) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 1004417078730031164) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 84626873552489231146975240) (lf 1080953531236483100) (lf 7969939310119389642832) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 12885426200) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 1135039055815114804) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 101164197019656) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214797329) (lf 878304194132918326) (lf 2214797329) (lf 2214797329)) (node (lf 1728707) (lf 123155772080156) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 8855401038958056620110) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 9002857866071852417044) (lf 3408153) (lf 3408153)))) (node (node (node (lf 756683911430455428) (lf 3391835) (lf 127556503011396) (lf 756683911430455428)) (node (lf 130304812884139) (lf 1080943082922508304) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728595) (lf 7084333445201925619756) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 13557555274) (lf 7584194641) (lf 7584194641))) (node (node (lf 10403094675) (lf 864780748316999696) (lf 7748515317645549535288) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8855391997673941401616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 105564793733166) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577667257) (lf 1004418178912763974) (lf 16577667257) (lf 16577667257))) (node (node (lf 12550627467) (lf 981877088682983464) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 1080981565829988376) (lf 68723839311901) (lf 68723839311901)) (node (lf 106389051217826615441096736) (lf 116560715481146) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105535) (lf 8707691939896383438856) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 1008908582051905594) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 9298167905236374257692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621353597059760168) (lf 9298167937122211463254) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3326247) (lf 8707836061681529323540) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3522861) (lf 93469628776486) (lf 90117)) (node (lf 56628540203047) (lf 1135014320964337722) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 6862963506918730334248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257833) (lf 105013293342740) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033385995) (lf 3318163) (lf 115462009143366) (lf 5033385995)) (node (lf 3154468903) (lf 85771570872336) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020455122562727954) (lf 9297942734051098345516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107217) (lf 14966980688) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013756563) (lf 954870333050617872) (lf 7674737348549831868472) (lf 12013756563)) (node (lf 135802102669479) (lf 8855446040869469945872) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 116559910174766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443449529) (lf 936859779543466058) (lf 16443449529) (lf 16443449529))) (node (node (lf 51129237069845) (lf 1080971124227833896) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557187757) (lf 6346436651858344083484) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564909264) (lf 8043735281518988918842) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2023663) (lf 9002893888271801679880) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597575) (lf 3350935) (lf 111062083518506) (lf 1597575)) (node (lf 3825541159) (lf 14631329882) (lf 3825541159) (lf 3825541159)) (node (lf 1712331) (lf 837761893560385576) (lf 1712331) (lf 1712331)) (node (lf 16846250155) (lf 972852292678778888) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537279621) (lf 3309929) (lf 129756331606096) (lf 10537279621)) (node (lf 3154452497) (lf 6420241635954756255760) (lf 3154452497) (lf 3154452497)) (node (lf 1744981) (lf 9297978762848117375020) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 16376127604) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 286744) (lf 8707836081472738623544) (lf 83418980840616371454885892)) (node (lf 35737953443865) (lf 864783491727163416) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272277) (lf 954865381221548084) (lf 15101272277) (lf 15101272277)) (node (lf 16980599019) (lf 1062963868517261392) (lf 16980599019) (lf 16980599019))) (node (node (lf 270363) (lf 1008900885470511148) (lf 270363) (lf 270363)) (node (lf 1564735) (lf 8264916049926136627228) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 9298140903429819285568) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 118757188632596) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 129754318340146) (lf 13221666949)) (node (lf 127554691580040) (lf 1008922877850550356) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858267791) (lf 9297996775047603634216) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091621) (lf 909808494965243924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 3187075) (lf 6789203551122010554406) (lf 5301985295)) (node (lf 1466419) (lf 864770297587728400) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 123156845821996) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781798484) (lf 936846585403932722) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 878301993364799516) (lf 8707836083671761879100) (lf 12282159239)) (node (lf 138001394393267) (lf 819750793317302296) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126021967331868826) (lf 1080977167783411764) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658288700) (lf 129749620613212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 105564055535668) (lf 1237135) (lf 1237135)) (node (lf 9445602264933595545760) (lf 102265050841116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315693637) (lf 123159932829786) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 7453313349478921994260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3195219) (lf 114361826410556) (lf 1122313)) (node (lf 8633913991695816810658) (lf 1135039058432458864) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101206735) (lf 8043735271623384268840) (lf 15101206735) (lf 15101206735)) (node (lf 16175194287) (lf 12819300408) (lf 16175194287) (lf 16175194287))) (node (node (lf 114908697059465) (lf 878287698908119056) (lf 6936804531906789441586) (lf 114908697059465)) (node (lf 64325524299827) (lf 113259361976336) (lf 64325524299827) (lf 64325524299827)) (node (lf 972894631594852500) (lf 9298167914032467279916) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023639) (lf 909834883244310596) (lf 2023639) (lf 2023639))) (node (node (lf 84628054252200188107194376) (lf 783718705078321192) (lf 8707836094666878156880) (lf 84628054252200188107194376)) (node (lf 33539064504365) (lf 14227767320) (lf 33539064504365) (lf 33539064504365)) (node (lf 794719) (lf 7896071254737473241142) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 9127559176) (lf 1056891) (lf 1056891))) (node (node (lf 6510092321) (lf 963877534855512118) (lf 6510092321) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 8265069172313467502620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 8043744303011894837332) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 7748524305053594992660) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 90119) (lf 3326259) (lf 107763280150566) (lf 90119)) (node (lf 96218610196615) (lf 954868685058244672) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081278475) (lf 7822194198753371848744) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175145129) (lf 666607518017028104) (lf 16175145129) (lf 16175145129))) (node (node (lf 1400971) (lf 3473761) (lf 129755660517446) (lf 1400971)) (node (lf 131403384971407) (lf 6346436645261274316816) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211795902611) (lf 11543150636) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419347153) (lf 14497079384) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46730922074131) (lf 1008895936393117712) (lf 7969903268128231079992) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 774704900767711256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 138550143057966) (lf 1777753) (lf 1777753)) (node (lf 15638143161) (lf 111057050501194) (lf 15638143161) (lf 15638143161))) (node (node (lf 85837127663781805736280084) (lf 107213926858796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 92369446043676) (lf 139100906021037) (lf 139100906021037)) (node (lf 9445746397715736690848) (lf 116561118134336) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1958079) (lf 8707836055084459556872) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3473729) (lf 11409260586) (lf 1335443)) (node (lf 57728185999399) (lf 16107724912) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712325) (lf 1008898681950601256) (lf 1712325) (lf 1712325)) (node (lf 68726792478765) (lf 1044909887320743944) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1286289) (lf 3260781) (lf 129756465823826) (lf 1286289)) (node (lf 7583686673) (lf 7084324422609508073488) (lf 7583686673) (lf 7583686673)) (node (lf 48933972369429) (lf 8855274919476792344620) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 909818390569893926) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771907383428) (lf 123156241842200) (lf 8707908139066776682552) (lf 85771907383428)) (node (lf 12953526441) (lf 1080956277062172696) (lf 12953526441) (lf 12953526441)) (node (lf 51133398278171) (lf 963875879145439284) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315707) (lf 115455097012306) (lf 16846315707) (lf 16846315707))) (node (node (lf 221199) (lf 107214061076526) (lf 221199) (lf 221199)) (node (lf 516143) (lf 95667980976156) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 119860592590926) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 134150351650836) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617368583) (lf 3195211) (lf 108863999754296) (lf 2617368583)) (node (lf 1400875) (lf 1008923977362178134) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 8855301938875533361192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 1004421474092253204) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13892722831) (lf 3506557) (lf 7674674288259443916838) (lf 13892722831)) (node (lf 102816619585683) (lf 1008885487811067920) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 8265069181109560524844) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 1004417078461595704) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301653) (lf 13087506460) (lf 936856480807256132) (lf 31337759301653)) (node (lf 138001260109995) (lf 100059182432280) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 1080980466318344244) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 81372987424776) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826959) (lf 117660831105076) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 7822284264148849655836) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 138553498501216) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 828743701471100948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3342675) (lf 127555966140476) (lf 9740061028098481635332)) (node (lf 1417261) (lf 783705503086870544) (lf 1417261) (lf 1417261)) (node (lf 123709085573265) (lf 8855401018067335692328) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911023) (lf 14966816828) (lf 16040911023) (lf 16040911023))) (node (node (lf 114909770817673) (lf 878297594512916496) (lf 8560226096787239862322) (lf 114909770817673)) (node (lf 64325255864341) (lf 123154966773776) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098997070629994644) (lf 864786790262145070) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577781975) (lf 972885278027612228) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 878301994170105896) (lf 9002984000946279481426) (lf 6107389979)) (node (lf 68723570860077) (lf 16107044888) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 131953610063926) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 6789149491433807593480) (lf 1007711) (lf 1007711))) (node (node (lf 12953329809) (lf 1135014320695902262) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276495052932) (lf 8265096193911231774748) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 9298140914424935563348) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 7969930269934786052116) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 127554489745446) (lf 1106053)) (node (lf 100617059360903) (lf 1080969474624847936) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 9297933724652820332584) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 14966390792) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624369291) (lf 3162467) (lf 118760812511306) (lf 13624369291)) (node (lf 1071961176664260750) (lf 7084306408210998558736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 1080958476085526572) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837136) (lf 778332) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 29138736029701) (lf 1134996725959720976) (lf 936849883737489464) (lf 29138736029701)) (node (lf 31339772813353) (lf 981870486713761816) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332377) (lf 837769590141796404) (lf 53332287332377) (lf 53332287332377)) (node (lf 1108019664322756792) (lf 1099000918181838922) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10537361557) (lf 11543085091) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472861) (lf 9297915703657241051164) (lf 139101174472861) (lf 139101174472861)) (node (lf 942183) (lf 131954281152576) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 97866467393556) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 101167015591986) (lf 1409359877)) (node (lf 7046766601) (lf 963883580894396494) (lf 7046766601) (lf 7046766601)) (node (lf 1695823) (lf 100066832859176) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 9932890132) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1417349) (lf 3482023) (lf 129756868477016) (lf 1417349)) (node (lf 4362444817) (lf 8264916043329066860560) (lf 4362444817) (lf 4362444817)) (node (lf 64327135158341) (lf 8043645201829859950636) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 1062940778773078054) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 138551552344088) (lf 7969885255928744820796) (lf 954848892909928580)) (node (lf 32439015923739) (lf 819749693805658136) (lf 32439015923739) (lf 32439015923739)) (node (lf 104575551798932480008470554) (lf 14227767348) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298289549712696230074) (lf 1062972121699680338) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 954870335063883822) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 864776894657495068) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 119860995244116) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 747678908178284564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 118759604551736) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 1008926176385433690) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 117659019165736) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 1099000914557960212) (lf 16980484269) (lf 16980484269))) (node (node (lf 13892706439) (lf 3506559) (lf 9002893904764476096550) (lf 13892706439)) (node (lf 1089973376620322978) (lf 100065222246416) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470319301) (lf 8265096202707324796972) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549845) (lf 1099000916973879352) (lf 16980549845) (lf 16980549845))) (node (node (lf 48929945329673) (lf 981891931620196380) (lf 972885277826285636) (lf 48929945329673)) (node (lf 9224227824150620029082) (lf 864791188308672536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 1135026961187029044) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653501) (lf 91268592222216) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830097) (lf 131952334995508) (lf 2214830097) (lf 2214830097)) (node (lf 1614019) (lf 116558702215196) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 8855392031758801862734) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293461) (lf 7748479269057321205780) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92918464454789) (lf 3178841) (lf 115461874925636) (lf 92918464454789)) (node (lf 7315365933) (lf 9663873040) (lf 7315365933) (lf 7315365933)) (node (lf 16174948497) (lf 9298239969427482083368) (lf 16174948497) (lf 16174948497)) (node (lf 62129722695761) (lf 13289119814) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 878301992559493136) (lf 7231970454783723536440) (lf 5570207763)) (node (lf 30239992635415) (lf 9298086833846011674640) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 1135002771930906670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896633) (lf 1062957271447494724) (lf 16577896633) (lf 16577896633))) (node (node (lf 14698127515) (lf 878307491728326696) (lf 1099008059235991644) (lf 14698127515)) (node (lf 68723839311925) (lf 1008922871206674456) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 105565599039546) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 7969822176946659196936) (lf 2105591) (lf 2105591))) (node (node (lf 319523) (lf 927848738104918074) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 8265123215508996046876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 8265123247394833252438) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 945837291782946836) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 101166478721066) (lf 1597573)) (node (lf 8486285992611741450374) (lf 14228414548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 7600842277067709333544) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 1004410478170505224) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187979) (lf 3342691) (lf 115462680232016) (lf 1187979)) (node (lf 4362461229) (lf 7895963147455695224848) (lf 4362461229) (lf 4362461229)) (node (lf 8043744303020015894674) (lf 7822239236948668891180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986913395) (lf 15571083368) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 107213926793240) (lf 7969939296925250109496) (lf 46732801187861)) (node (lf 31339772715033) (lf 774711497837576216) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549291054346960920) (lf 1080963973643681844) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 8389615707) (lf 1004421478118785104) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638229) (lf 927836092177694764) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 94568469331996) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 8265096213702441074752) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 108861583835156) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 114361155321906) (lf 10000343173)) (node (lf 128104447402121) (lf 1080977173353726030) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 9297978760649094119464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177963) (lf 1004403881905946644) (lf 16175177963) (lf 16175177963))) (node (node (lf 3154255887) (lf 3277173) (lf 16375513180) (lf 3154255887)) (node (lf 7583834153) (lf 7084333429808762830864) (lf 7583834153) (lf 7583834153)) (node (lf 64327672078421) (lf 113261241024556) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415253) (lf 860288695843356722) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5838675991) (lf 878296495806578716) (lf 7969930291925018607676) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 954857684640038936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 16107044916) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 1044953867785855064) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269911) (lf 1080971124630487086) (lf 1269911) (lf 1269911)) (node (lf 106115557171361) (lf 1134992876326256668) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315726437) (lf 119861129461846) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 7748434233061047418900) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 134152767569976) (lf 11208417415)) (node (lf 102816082649227) (lf 1080987066810892384) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192721) (lf 138549740404776) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 12819185706) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973577) (lf 105564055560256) (lf 6936777505910978658346) (lf 1140973577)) (node (lf 33538930286643) (lf 7600923328666862616592) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311307415701) (lf 8265105209906579554348) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 1004418178241675324) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 1134996726765027356) (lf 945870277131780176) (lf 84628054144109948558278664)) (node (lf 35738222026805) (lf 954868679756480536) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556701) (lf 102266795671606) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975676) (lf 103363220307976) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4362346521) (lf 864791194952532022) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 131951865233436) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 8265123242996786741326) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 7748515297854340235284) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92368171745412) (lf 3539291) (lf 129755526299716) (lf 92368171745412)) (node (lf 15906218155) (lf 6198808649475800924176) (lf 15906218155) (lf 15906218155)) (node (lf 50033618231379) (lf 95669054717996) (lf 50033618231379) (lf 50033618231379)) (node (lf 8657969257) (lf 13556768842) (lf 8657969257) (lf 8657969257))) (node (node (lf 12013707411) (lf 10939924496) (lf 7969876246530466807864) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9298113855443775946768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 7822284274044454305838) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985321) (lf 108858027245638) (lf 17248985321) (lf 17248985321))) (node (node (lf 14698111115) (lf 981891932425502760) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 1008926169741606936) (lf 33538661785629) (lf 33538661785629)) (node (lf 106390194929471084095537184) (lf 117660227125306) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056439) (lf 9002839845076273135624) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 9298239962830412316700) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621357445551800360) (lf 8855446081551400173658) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3162411) (lf 9002983966861419020308) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 97867675353126) (lf 155653)) (node (lf 88859811084653856798556166) (lf 12886237248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 7084324435803647606824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145189) (lf 1564767) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033517067) (lf 3375457) (lf 118760544075846) (lf 5033517067)) (node (lf 3154436111) (lf 7822122127965194256400) (lf 3154436111) (lf 3154436111)) (node (lf 102158438020456222074355730) (lf 819749693805723692) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192074449) (lf 14094426194) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 963859940119330832) (lf 9002902921859335503928) (lf 14161240211)) (node (lf 100617327796375) (lf 9298167898639304491024) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 117659421818926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248887001) (lf 1004417079669555274) (lf 17248887001) (lf 17248887001))) (node (node (lf 51131384569877) (lf 1134999476013858856) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 6420223628153316507676) (lf 106115557187741) (lf 106115557187741)) (node (lf 1013431976446263456) (lf 9298113878533520130106) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2023647) (lf 936823495458422792) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1204363) (lf 3375425) (lf 114360618450986) (lf 1204363)) (node (lf 2751782921) (lf 15033720928) (lf 2751782921) (lf 2751782921)) (node (lf 1663173) (lf 864783491727261736) (lf 1663173) (lf 1663173)) (node (lf 15772246187) (lf 1004421473286946824) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611021445) (lf 3178861) (lf 134154378182736) (lf 11611021445)) (node (lf 7583686697) (lf 774698304234946576) (lf 7583686697) (lf 7583686697)) (node (lf 51133264076883) (lf 7084387488397454164012) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577896691) (lf 16375513183) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980840616371656237060) (lf 1597464) (lf 9002983986652628320312) (lf 83418980840616371656237060)) (node (lf 106115288719529) (lf 11274616856) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159866687700) (lf 1135009369000722484) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980599003) (lf 1062972121565462608) (lf 16980599003) (lf 16980599003))) (node (node (lf 270359) (lf 1008913530458210348) (lf 270359) (lf 270359)) (node (lf 532543) (lf 8855211860285916020764) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 9298239982621621616704) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 9932865556) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1105927) (lf 3260743) (lf 134152364916786) (lf 1105927)) (node (lf 1044936279962468488) (lf 1135023667417153620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 105564391079976) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177957) (lf 936830092729516052) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 3219847) (lf 6936777503711955402790) (lf 9731956875)) (node (lf 32439284441139) (lf 9664102416) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 131952938975276) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724904574675183108148) (lf 1004418177570586674) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14429642887) (lf 837759151358033948) (lf 9002983988851651575868) (lf 14429642887)) (node (lf 103916399583387) (lf 864786790262095896) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331803290) (lf 963886874261880884) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672121417788) (lf 129757338239068) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564823) (lf 1335348) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151776) (lf 8264979100320919928860) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 131956025983066) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 7674674278363839266836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 115461338054716) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 702640708586242064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948559) (lf 8265096200508301541416) (lf 16174948559) (lf 16174948559)) (node (lf 16040943823) (lf 12348809272) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 756694357259911184) (lf 7674674294856513683506) (lf 10805715081)) (node (lf 64324987412501) (lf 116557896908816) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098997070630109332) (lf 9298239971626505338924) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023607) (lf 936856481008582724) (lf 2023607) (lf 2023607))) (node (node (lf 1269787) (lf 92369915904040) (lf 9002983999846767853648) (lf 1269787)) (node (lf 33539064504349) (lf 14362001432) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 116560447045686) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 127552476479496) (lf 1056887) (lf 1056887))) (node (node (lf 10805813393) (lf 981891933365026870) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 8855364982673246896156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 8855401042256591503444) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 7748542319452104507412) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 114360350015526) (lf 155655)) (node (lf 127005338443943) (lf 963875884313002048) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328519692063694914) (lf 8043555127638289121320) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080992019110461608) (lf 1004384089891045384) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1663115) (lf 3490145) (lf 134153707094086) (lf 1663115)) (node (lf 131403384938639) (lf 6420223621556246741008) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 954857684640104492) (lf 133605361361107) (lf 133605361361107)) (node (lf 9445818464107210014928) (lf 14496292952) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 29139004465171) (lf 1008913528579162128) (lf 909828285973217336) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 864776894657298456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 8855364992568851546158) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153056760913527000) (lf 122609103241290) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10478164998020239958042) (lf 819749701120606252) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100906021021) (lf 7822176177757792567324) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 117660629778496) (lf 843877) (lf 843877)) (node (lf 1827007) (lf 1098953083654471688) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597587) (lf 3506497) (lf 127554758180906) (lf 1597587)) (node (lf 57727112241161) (lf 16912769148) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941713) (lf 1080956277062271016) (lf 1941713) (lf 1941713)) (node (lf 68727060930661) (lf 1062924286098661384) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1417361) (lf 3309933) (lf 134154512400466) (lf 1417361)) (node (lf 4362444841) (lf 94567664025616) (lf 4362444841) (lf 4362444841)) (node (lf 51132995625029) (lf 9297996777246626889772) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 936839988334166054) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 123158389325848) (lf 7674728343549600366652) (lf 954848892909928580)) (node (lf 105565532897448) (lf 1134999473395925016) (lf 105565532897448) (lf 105565532897448)) (node (lf 67626206978123) (lf 1080969471201902644) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 122609640112210) (lf 16846250203) (lf 16846250203))) (node (node (lf 778267) (lf 878301994572759086) (lf 778267) (lf 778267)) (node (lf 1581247) (lf 8855220867485170778140) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 123159127523406) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 6936723450620822208532) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 111063023042616) (lf 4765048839)) (node (lf 32438747504683) (lf 1080981569252753494) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 9298023796645367906344) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177901) (lf 81370236551188) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745222795) (lf 3539325) (lf 8560118003799113007142) (lf 11745222795)) (node (lf 133603213631667) (lf 1080943082922737680) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311307530437) (lf 8855364991469339918380) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662549) (lf 1004418177973239864) (lf 16443662549) (lf 16443662549))) (node (node (lf 18143619751945) (lf 954870333855924252) (lf 7969939303522319876164) (lf 18143619751945)) (node (lf 138001260044443) (lf 105557411659800) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 1135023662652096564) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180221) (lf 7231790284410349322248) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140627507527822) (lf 119859854393396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 8265006121918684200988) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 138554572243056) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 9002839851673342902292) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061028098951421958) (lf 3359063) (lf 129754989428796) (lf 9740061028098951421958)) (node (lf 4094009387) (lf 79168327057424) (lf 4094009387) (lf 4094009387)) (node (lf 132505178595473) (lf 8855419032465845207080) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 13154902084) (lf 16040714415) (lf 16040714415))) (node (node (lf 936836693155233928) (lf 89619861766160) (lf 8707800049377184710706) (lf 936836693155233928)) (node (lf 64325524299797) (lf 131951059927056) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761367) (lf 11677368366) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1004421477313478724) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 837761900606865448) (lf 1098993765584699474) (lf 10537361555)) (node (lf 68723570860061) (lf 16912449560) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 138550679928886) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 8560036922513145774088) (lf 974959) (lf 974959))) (node (node (lf 15100813457) (lf 864793393975787578) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 8855392004271011168284) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8855446078252865290324) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 8560226080294565445652) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 129753513033766) (lf 1138821)) (node (lf 127005875364007) (lf 1135012670153392192) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 783718697629237288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 1004400582565707784) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3228003) (lf 13556744266) (lf 13624500363)) (node (lf 1071961176664227982) (lf 92368640737296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 1135001672419278892) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011731804368) (lf 1826908) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 46730922074117) (lf 1135014318145765392) (lf 8560226100085774745656) (lf 46730922074117)) (node (lf 31339772813337) (lf 1008892084880637976) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054346977364) (lf 864791188308672564) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1153056760108089528) (lf 945870277333106768) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 103914386186389) (lf 11544059948) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 6420241642551826022428) (lf 139100905906333) (lf 139100905906333)) (node (lf 942187) (lf 138551351017536) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 101165002326036) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 103366038880306) (lf 4630585349)) (node (lf 57728185999369) (lf 1008919577168183374) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139655) (lf 7822239234749645635624) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429734148749317144620) (lf 14966489108) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1417373) (lf 3539313) (lf 134154915053656) (lf 1417373)) (node (lf 7583834157) (lf 8855211853688846254096) (lf 7583834157) (lf 7583834157)) (node (lf 46734814781461) (lf 8265006130714777223212) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1004411579963850794) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747780) (lf 756694358065217564) (lf 8560181066288524214332) (lf 116558702747780)) (node (lf 67623924949035) (lf 864785690750451736) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 14362001460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 1099000918718709842) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 963877534318641198) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 10469408796) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 123159530176596) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 9002758786880050085908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 12348784696) (lf 13355786375)) (node (lf 102816082665643) (lf 1080983768276009050) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 119858042454056) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 12819152934) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892968591) (lf 3539327) (lf 936839988132839462) (lf 13892968591)) (node (lf 1089971177395601554) (lf 7084387473004291375120) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 117112149942421) (lf 8855392013067104190508) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 1004410481660166204) (lf 16443547861) (lf 16443547861))) (node (node (lf 48932092846101) (lf 1008895937198424092) (lf 9002983993249698086980) (lf 48932092846101)) (node (lf 9224227824150619963546) (lf 12214255640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057749) (lf 1080987063388209204) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527037) (lf 93467615510536) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362346525) (lf 138549404860468) (lf 4362346525) (lf 4362346525)) (node (lf 1630403) (lf 117658213859356) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 9298113889528636407886) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 7969840197942238478356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 756683911430455428) (lf 3211609) (lf 118760409858116) (lf 756683911430455428)) (node (lf 1351139265865949226) (lf 954842291477086224) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 132506252353681) (lf 783720896652492844) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194665) (lf 13288333382) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 837759150552727568) (lf 7674692312553558081592) (lf 5570453523)) (node (lf 65424633258023) (lf 8043735258429244735504) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 7822239238048180518958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577798361) (lf 1099000917779185732) (lf 16577798361) (lf 16577798361))) (node (node (lf 12550627475) (lf 11275624488) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 1080980466318344216) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555800657) (lf 7822284280641524072506) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105583) (lf 828737104401334280) (lf 2105583) (lf 2105583))) (node (node (lf 352291) (lf 963872585778118714) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 9298140883638609985564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 9298140915524447191126) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227943) (lf 9002956945263654748180) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 103365502009386) (lf 1138823)) (node (lf 8486322021408760414342) (lf 14228676692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 7822203205952626606120) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 909801897895477256) (lf 16040943819) (lf 16040943819))) (node (node (lf 11611119755) (lf 3178857) (lf 118761215164496) (lf 11611119755)) (node (lf 3154485265) (lf 8264898028930557345808) (lf 3154485265) (lf 3154485265)) (node (lf 8929188018558074372242) (lf 7896026213243641315372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255348851) (lf 15839256684) (lf 8255348851) (lf 8255348851))) (node (node (lf 83418980732527781374738436) (lf 13086654488) (lf 945857082992246840) (lf 83418980732527781374738436)) (node (lf 35737953542185) (lf 92362466721816) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509781) (lf 1135007169977434164) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389615675) (lf 114355585384528) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684894365) (lf 963877534184423468) (lf 12684894365) (lf 12684894365)) (node (lf 9298023808194401632412) (lf 7600833263271384809500) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990885) (lf 8855392024062220468288) (lf 1990885) (lf 1990885)) (node (lf 2105597) (lf 111060607123476) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 118759201898546) (lf 13221568645)) (node (lf 128105521160329) (lf 963886879429279828) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644899552838074382) (lf 7084387486198430908456) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873069) (lf 882786897200971796) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301739535) (lf 3309941) (lf 129757942218856) (lf 5301739535)) (node (lf 7583637521) (lf 95667175669776) (lf 7583637521) (lf 7583637521)) (node (lf 51133264076821) (lf 116559775957036) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329415221) (lf 1004403883919212594) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838921751) (lf 878297595318222876) (lf 8560226102284798001212) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 963864884028997656) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 16912449588) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 1062968266563772504) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269903) (lf 1135014320159031342) (lf 1269903) (lf 1269903)) (node (lf 141300197728441) (lf 100066027552796) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 123159664394326) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 9002812830075578630164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3260753) (lf 107764756545596) (lf 13355901063)) (node (lf 129205167055019) (lf 1080987068958376032) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271053890756686) (lf 8265069178910537269288) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194347) (lf 14966669354) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957257) (lf 117658683621443) (lf 7674647268860702900266) (lf 5435957257)) (node (lf 31339638579221) (lf 7822284257551779889168) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771093) (lf 8265123224305089069100) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 1062952873400983612) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210772) (lf 1135014318951071772) (lf 9002956978249003581520) (lf 84628054252200188107210772)) (node (lf 35738222026797) (lf 1008911876090232856) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861204) (lf 7822257256844736544822) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606910140) (lf 107761266884616) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6509830169) (lf 12215148598) (lf 6509830169) (lf 6509830169)) (node (lf 1459221260487139394) (lf 138548935098396) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 6912794663) (lf 9298140911126400680014) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 7969876226739257507860) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92368641532038) (lf 3178845) (lf 134153572876356) (lf 92368641532038)) (node (lf 15906349229) (lf 6346382602065745772560) (lf 15906349229) (lf 15906349229)) (node (lf 102158438020456222141603906) (lf 7822203208151649861676) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584161873) (lf 14966931530) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161191059) (lf 13087408144) (lf 882806688208945208) (lf 14161191059)) (node (lf 101717107957927) (lf 8855401004873196158992) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 8855301942174068244526) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985273) (lf 1062958370959122502) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698373275) (lf 1008898686447255592) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 1135026961187029016) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095471648) (lf 123157785346106) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 7674692286165279014920) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 1080966176089964602) (lf 1466531) (lf 1466531)) (node (lf 118211393151111) (lf 6420241649148895789096) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621357445551783976) (lf 9298167939321234718810) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3309867) (lf 1062930883168403476) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3162419) (lf 101166210285606) (lf 286725)) (node (lf 88859811120682653817520134) (lf 13087801408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 94569274638376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 122609640030271) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171595) (lf 3408225) (lf 13288308806) (lf 1171595)) (node (lf 96218744414351) (lf 8264843985735028801552) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 837764092583641132) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 14093639762) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161436819) (lf 981874338628845584) (lf 7674755362948341383224) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 9298239956233342550032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 123156980039726) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248886969) (lf 1004418179181199434) (lf 17248886969) (lf 17248886969))) (node (node (lf 10478020867438799962132) (lf 1135014319756378152) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 139101174472891) (lf 756690502795198492) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564909216) (lf 9298167921729048674362) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023615) (lf 945830694713180168) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3408193) (lf 115460130095146) (lf 1335435)) (node (lf 7046766631) (lf 15033983072) (lf 7046766631) (lf 7046766631)) (node (lf 1941707) (lf 11274715176) (lf 1941707) (lf 1941707)) (node (lf 9224444023324234301610) (lf 74773166784520) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187973) (lf 3195245) (lf 118761349382226) (lf 1187973)) (node (lf 4362461201) (lf 6715389541134645952528) (lf 4362461201) (lf 4362461201)) (node (lf 48933972369477) (lf 102266124582956) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 16376389748) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670547) (lf 117658683621400) (lf 1062950674377703480) (lf 117108525670547)) (node (lf 12953526455) (lf 954855485616750616) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 12885426228) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 1099000918584492112) (lf 16980598971) (lf 16980598971))) (node (node (lf 778273) (lf 1080958479508570156) (lf 778273) (lf 778273)) (node (lf 516155) (lf 9297933718055750565916) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 116562057658446) (lf 1892547) (lf 1892547)) (node (lf 2105569) (lf 127553281785876) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 103366441533496) (lf 2617319431)) (node (lf 1044936279962468488) (lf 981902379597906006) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 7600923341861002149928) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823917) (lf 945837291984273428) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956871) (lf 3391869) (lf 6936804525309719674918) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 927820693310439440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 138550008840236) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676543674628493180980) (lf 1099000916571226162) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429905047) (lf 864780749122306076) (lf 1044938474623041596) (lf 14429905047)) (node (lf 138001394393259) (lf 11677319192) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956382669815962) (lf 981901273039798324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 134155384815708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826967) (lf 1597492) (lf 1826967) (lf 1826967)) (node (lf 1153027620231119008) (lf 9297996768450533867548) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906709733) (lf 138553095848026) (lf 15906709733) (lf 15906709733)) (node (lf 3260681) (lf 7748461254658811691028) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9739988966106397196292) (lf 3277139) (lf 118759872987196) (lf 9739988966106397196292)) (node (lf 8633913990596238000266) (lf 756683904919994384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448465) (lf 8855392010868080934952) (lf 14027448465) (lf 14027448465)) (node (lf 16040943791) (lf 14966784056) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940553) (lf 878294295977984016) (lf 7969822200036403380274) (lf 14026940553)) (node (lf 33538930286613) (lf 117657408552976) (lf 33538930286613) (lf 33538930286613)) (node (lf 9002984002601856041108) (lf 819750793317351470) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880279) (lf 945863680263340100) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 107213658423336) (lf 1098992666073071696) (lf 3959660571)) (node (lf 68723570860085) (lf 14630469656) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 117659958689846) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 129751499767816) (lf 1056863) (lf 1056863))) (node (node (lf 12953329821) (lf 1008913531129298998) (lf 12953329821) (lf 12953329821)) (node (lf 15369674949) (lf 7896161312436369653788) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 8265123246295321624660) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 909808494763917332) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 118758396592166) (lf 155659)) (node (lf 100616656707719) (lf 981890282822516800) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175256455500754599946) (lf 8264916056523206393896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 12818907144) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3514795) (lf 114362765934666) (lf 11476787339)) (node (lf 855780147877691534) (lf 756683905725431824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 981879282806980652) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 14967046232) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29139004497941) (lf 1080953530431176720) (lf 9002920936257845018680) (lf 29139004497941)) (node (lf 1515577) (lf 10469212184) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 8043735274921919152174) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153056760913526968) (lf 1062960569982378058) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10478164998020038606868) (lf 837764099630121004) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557073053) (lf 8264898035527627112476) (lf 106115557073053) (lf 106115557073053)) (node (lf 876645) (lf 119859653066816) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 91269397528596) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 129753781469226) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 16913031292) (lf 3825541129) (lf 3825541129)) (node (lf 1941701) (lf 1134999473396023336) (lf 1941701) (lf 1941701)) (node (lf 68727060930605) (lf 1099000913752653832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611119749) (lf 3285391) (lf 14496268376) (lf 11611119749)) (node (lf 3020234769) (lf 7600833256674315042832) (lf 3020234769) (lf 3020234769)) (node (lf 64327672045651) (lf 105564659515436) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 972868785353195558) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558702747794) (lf 131952334995480) (lf 7969876248729490063420) (lf 116558702747794)) (node (lf 1531963) (lf 783720896249823256) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 1135012667535654964) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 1044950569250971730) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 11678277678) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 819740897712701468) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 131955220676686) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 7231871355800711905300) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 114361557975096) (lf 9597689991)) (node (lf 90068884532267570048622626) (lf 1135024764781297750) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092566125265038) (lf 113260972589096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484325) (lf 1044916484390510612) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 3359103) (lf 7674692302657953431590) (lf 13892706443)) (node (lf 133603213598867) (lf 1134986279256490000) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704738771155) (lf 7896161321232462676012) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 972882535221231672) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31338296188949) (lf 963859940924637212) (lf 945863680062013508) (lf 31338296188949)) (node (lf 7010609527555859234970) (lf 426008) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605909) (lf 1008923970718318644) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 7748299118475156291592) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1318945) (lf 123156241842228) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 9298023790048298139676) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 8043735292514105196622) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 7231970434992514236436) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061028098951421956) (lf 3408215) (lf 134153036005436) (lf 9740061028098951421956)) (node (lf 7315234859) (lf 819734300642705424) (lf 7315234859) (lf 7315234859)) (node (lf 16175079633) (lf 8855446054063609479208) (lf 16175079633) (lf 16175079633)) (node (lf 8855513644349823500462) (lf 13154115652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 107212047810576) (lf 9002956961756329164850) (lf 1204243)) (node (lf 11363464596172608782356) (lf 138548129792016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 48934106587207) (lf 954858784151732270) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 107758515617860) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 878304193193394216) (lf 1098997064119582808) (lf 10537361547)) (node (lf 35738221977645) (lf 954876376337989656) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827031) (lf 7896161326730020814902) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 6936777487219280986120) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15101075617) (lf 12483584058) (lf 15101075617) (lf 15101075617)) (node (lf 47834057990151) (lf 9298113862040845713436) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 9298167936022699835476) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 8707800032884510294036) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 134151559610406) (lf 1204357)) (node (lf 6715398561535624495238) (lf 13825761358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 7084333443002902364200) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 1004403881100640264) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537279627) (lf 3260771) (lf 129755928952906) (lf 10537279627)) (node (lf 8781505959233624260750) (lf 7600815242275805528080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361344659) (lf 7084369473998944649260) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011597586640) (lf 15570821224) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 46732801155093) (lf 107213658325016) (lf 8707800052675719594040) (lf 46732801155093)) (node (lf 35737953558569) (lf 1080949679992307736) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210438565912) (lf 12214255668) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153055660596461752) (lf 1004418179583852624) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12684861595) (lf 11543273516) (lf 12684861595) (lf 12684861595)) (node (lf 864795044787617948) (lf 774704901304713244) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106994141370981130044981282) (lf 8855365002464456196160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 103364025614356) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 107764085456946) (lf 4630683653)) (node (lf 101716168335497) (lf 1008919579315667022) (lf 101716168335497) (lf 101716168335497)) (node (lf 43435743043599) (lf 8264961092519480180776) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788191944845590572) (lf 1004400583371014164) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 774704907479498884) (lf 3178869) (lf 15570108508) (lf 774704907479498884)) (node (lf 7583670289) (lf 9297933711458680799248) (lf 7583670289) (lf 7583670289)) (node (lf 64327135158293) (lf 8855301941074556616748) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 1004413778987139114) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 878294296783290396) (lf 7969903270327254335548) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 11543085080) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357895706) (lf 14630469684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558109) (lf 118753631895640) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1564833) (lf 981891932828155950) (lf 1564833) (lf 1564833)) (node (lf 4362575929) (lf 954848888547082268) (lf 4362575929) (lf 4362575929)) (node (lf 8929278100447367282850) (lf 131955623329876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 6936741465019331723284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 127555697705016) (lf 11208351879)) (node (lf 96218878664843) (lf 1080983770423492698) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750412305) (lf 123156577386536) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 11140849702) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 89619861889040) (lf 9002956955159259398182) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 102264245534736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470319253) (lf 9298113870836938735660) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 1004413780195098684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846089) (lf 1008913529384468508) (lf 1098986069003305028) (lf 48932092846089)) (node (lf 9224227823600260169882) (lf 12482723864) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 1135030259721961524) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975724) (lf 97865662087176) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6509830173) (lf 138551552344116) (lf 6509830173) (lf 6509830173)) (node (lf 1663171) (lf 119857237147676) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 8265105228598277226574) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 846758099980615700) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79174032212100) (lf 3277145) (lf 13154091076) (lf 79174032212100)) (node (lf 12684992683) (lf 1008885487810838544) (lf 12684992683) (lf 12684992683)) (node (lf 1080987069898670224) (lf 6715398563727063498796) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8657969261) (lf 14966898758) (lf 8657969261) (lf 8657969261))) (node (node (lf 10134659219) (lf 878304191582781456) (lf 8707709980683172020280) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8265096187314162008080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 102266258800686) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577798329) (lf 936857580520210502) (lf 16577798329) (lf 16577798329))) (node (node (lf 14698111123) (lf 13087604776) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 1008923970718318616) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095537232) (lf 9298023806540972556346) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105567) (lf 8560117987306438590472) (lf 2105567) (lf 2105567))) (node (node (lf 417827) (lf 981891933633462330) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 8855446047466539712540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 8855446079352376918102) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309863) (lf 972858889547218964) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 107763548586026) (lf 1204359)) (node (lf 8486322024707295297670) (lf 14362894422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 8855220874082240544808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 936823495659749384) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286283) (lf 3211625) (lf 13959397456) (lf 1286283)) (node (lf 7583686701) (lf 8855193839290336739344) (lf 7583686701) (lf 7583686701)) (node (lf 8929206032956583854226) (lf 8264961094718503436332) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 15838576735) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371656237074) (lf 107214866432024) (lf 9002956965054864048184) (lf 83418980840616371656237074)) (node (lf 35737953542169) (lf 819747494782369816) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564384981) (lf 864793387331960884) (lf 14564384981) (lf 14564384981)) (node (lf 8255135803) (lf 122609505894480) (lf 8255135803) (lf 8255135803))) (node (node (lf 12684861589) (lf 981879287706239020) (lf 12684861589) (lf 12684861589)) (node (lf 1135011022429847708) (lf 7822194192156302082076) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876163) (lf 9298113881832055013440) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 114359142055956) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1220741) (lf 3162439) (lf 11946131506) (lf 1220741)) (node (lf 101166412513416) (lf 963886881576763476) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300615) (lf 102265856147496) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484331) (lf 1004410478975811604) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301723147) (lf 3252619) (lf 134155988795496) (lf 5301723147)) (node (lf 7583834129) (lf 7822203192758487072784) (lf 7583834129) (lf 7583834129)) (node (lf 64327403610181) (lf 117659287601196) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329300533) (lf 1004406082942500914) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159251) (lf 89620667072540) (lf 8707800054874742849596) (lf 12282159251)) (node (lf 103916399648939) (lf 1008900880973791256) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021967331868874) (lf 954876376337989684) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329235005) (lf 1099000919121363032) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564827) (lf 107214597963828) (lf 1564827) (lf 1564827)) (node (lf 869299194305118368) (lf 7822239228152575868956) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047258181) (lf 131955757547606) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 7231952420594004721684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 108864268189756) (lf 13356032135)) (node (lf 129204361715851) (lf 1135030262339436640) (lf 129204361715851) (lf 129204361715851)) (node (lf 1513262256791076880) (lf 8855364989270316662824) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194343) (lf 12819251250) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956873) (lf 107212047581200) (lf 7674692304856976687146) (lf 9731956873)) (node (lf 64325255864371) (lf 8855301925681393827856) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 9298140892434703007788) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023667) (lf 1062972120223285308) (lf 2023667) (lf 2023667))) (node (node (lf 84628054252196339615170568) (lf 774711505823563816) (lf 972891874896052304) (lf 84628054252196339615170568)) (node (lf 35738222026781) (lf 1080969471201902616) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 105565330604086) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139548161054703804) (lf 114358336749576) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4362346513) (lf 13087719478) (lf 4362346513) (lf 4362346513)) (node (lf 1459212463387459588) (lf 7822347314543632957468) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040927463) (lf 9298167932724164952142) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 882786896999645204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92368641532036) (lf 3244381) (lf 111063962566726) (lf 92368641532036)) (node (lf 129754989961386) (lf 702640710196887568) (lf 129754989961386) (lf 129754989961386)) (node (lf 102157552558725185994768402) (lf 8264925065921484406828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 13960208464) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12013723795) (lf 927831143100301328) (lf 9002893914660080746552) (lf 12013723795)) (node (lf 135802102669491) (lf 8265123208911926280208) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 9298023799943902789678) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443580633) (lf 1062972120894373958) (lf 16443580633) (lf 16443580633))) (node (node (lf 8043618171440365453450) (lf 1008913530189774888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 1080987063388209176) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929471083827036192) (lf 131953878499386) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056415) (lf 7748515291257270468616) (lf 2056415) (lf 2056415))) (node (node (lf 1368103) (lf 1080971125435793466) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 774711498374479912) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175145191) (lf 9298239996915272777818) (lf 16175145191) (lf 16175145191)) (node (lf 3326251) (lf 1098959680724238356) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p35491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b42a245858ad616122c1c56b0b0516262b58588a50b0f5494f527787b249da92fc1fb24bd16d62da9284a48b079c92251c38ade470a900c1fd240147461d891d0a36307e48d852bd8cc61a5295dc0ed00ae086a95cc15d256f22243edc8c10fb50a4e10b821d0bd20a4a95ac0fd02654ace0e5878e8fd71fac0d752b1806e0f8a957c123255b3e1c1f148139182204a955c6630d1d4aa636292a787c63ed641d88bc9f5f3ebc7da52a583ce0f12951c6390c8616da950c78f051a073294fc05f0bde101a94ec0d1019a00ba1f1c3cb07c54a6e2d380230435499e2b1879b0af5434615782b115bd3f767ee84a9098612fc7ed4fdda1a212dc2598fdca1a33fc4265914c9f633ec48688b25063230ca868c32324cd3ec65ac8d5f0636311224ec3d909393ebe7d78fb1099643427d7c4b709663eba94cc3b3019204d294bc4b7229d4a560eb889103161f9e41887e6a5274a4c54582b5153d4a4e15982bf18214a460b5871f08f614d2947c72706a149b693690731f3212c483b457f8ac615fa1f5c03d07d54a3632f865d0b6d4a2e2b181d70aae15ea944cfe122aa12ac8a852879ffe455c25a916ca1af1dcc3bd8756a1a70f2c01b81211f0e0f8a24ec6b509393ed67da90d7096a434a24ec10709394a162d3802304390d4e1d78352a507014c03a47ff90461ffa940c0fd093d49fe00d802300e949f693a9278a4f749ec25684a520e949ee85384b920e549e6029821ca4ef15b42b78498a4eb17b42f4878ea4e709541a842c783ee0b1a938c3d901fa1272937c72706a549b69368fa1095a3e92936c4c7096a42a2902c79f240949ae3d183c2a4d30f6424e526796aa0c5c5ac47c99146220c3e4526587aa178c201526383f2179410c4355875e0d52930c3af0e4e0d5292fc625012a099a14ac3b3052949761d681e7077d496e2df85f8a4b30a4492bc66b0cce16da28cc4ef0a310f7e1e583de878f1ebc1e352558b7e0f8a929c77b0ee21c52928c3af0d4e1aac1ab425383ea021412943e58b860f9241dc88310751f4e44187d29f1b22dc3624f87907a1f5641187d49f033e1c7c684b31f01493e2d185a50e6546262f79188a49b171c2f2921ea4970eb43d781ef078549263d1875ca48f1ebc0f783c4a48b0e4c921c7a3078949063ca83b8a47f158c3cb845b0af948f60f583c4a4770f2c2e183e08f9b201c3e65239a43e1e743c7523783da486a2c5c7af0b1548d637b87070f1d09460428250900f230c4035233854a0aec55d458b8ad607bc2c55231a0f6170483e522f820e128217cc3a905f148b601a83e100ce48ae3e28834a45300d41f0522787aa016406a8406a1bb07d40fb90dca44b15bc8c8802f02da0732911c887244323243f0521f8e461c842db521d83d6486e06480ec843707e410d518983f2462290cc3ad0f520c9c1e35217875a0f1a90ac7250eb911362b880d50899484e394848d0a854846416888d911e2232907c1eb01d948361c88758a41700fc07c802ea4131c7c0b5833aa40f0ebc39792058cba1e3a2c3c56b0b0d480e369875aa4031ad408382d4a3cb165c8f28636a3ff0b9426580f1024547f62ee804d07ed1f1646287c4a3f7039c03c51f98cc61a4a8fbc0fb23eb00fc8f9c19f02551c5e32783a08e271c5c3b98712a3e31e7c3ab51ef8e4a1d5a8f6c86d11a21f5a8f5c7b3106547a62cf85990805479e2cb91e5914a230c44951e38e76132436351e1816e064c0cc81cca3bf0144027801323ae47761a281cca3b70f8431b91d9906e22a645f88a8a3af067407280b6a3ab19d42fb51d38d72174a8e8c6ef028e0c22424c849118620ca8e7c6750c69473600e801500ed472e00e80152393039c03b51c78b8a00dc26583e4a38b1a1c340878ea3871bbc0a38504a383075c0d7857b0fd2234444247d1915e1f428dfc1af10f223243f551bd8de21bec3c751bb88ca46e63308692a36f06d40d982950f060c2a09ac663052904be09a8017025d01fe04580b680fb01fc009807ca36b15ac2c551b38dea1c143c751b18bca08e4180805b04391a5e07c812a8d231a443ba869681f303e407b81cca34f09bc8d351af8bf21fce8d787f2889b19b422651a187660a4a3b0c5710cda11423afc75f0ee21d828bfc1fd22fd0026004800323411fe62b8844c8f831f043fc48479106211a41fc8c310911ece3d9883e800f001c00085d9040946be461889ca35b10bc21590a2a357184c30890228ff7230c3fd51a99082212a8d3c0070006184c1284867816e009409547b98f72219a8d2c0090002227e2eb83f48f6f1edc44f51a38bf2164c36148418f6e21028d0c6110821467e42688bf10c946763de87fca337212446188a4909f17242e5907c851f0ecc14747bd8f7a213a8ccc4db2329465e46187f2a32b0f4c1f5519381fa1344099519182820514017518f828604fc01743c5875a0f128c6c72502e6150a8c5c6930b8e1a528c4c05f0439461e1c281e70789461607d82d4a30301c4039802e9aeb0d8c6ba512b8cfa19e4895517f81f61aac16a49bba2fe26ec8c05183a09e418c16d903a937726ec837517fa2fe0ba416d9044a2fb1de43b8817106a526ee16f9034922345f44dd82a712214606823917fa0b60b8c81951498cf219f48a4517d85520afc475517b80ae016c0e65179807e04ca8bbc4a709723fca8bac1e30771) (ReplayFast.packedGroup 6 0x4cce3c0875ca28b0ebc999512f807649640174fd5a28a3f54265912ea6a706f407652db8e4a4b6a95bc1d70a26044495b928aa6a3137c8ca534f81f604c29a6c7af03de16229a5c879110d4d263f2882ca68f1e8497152058f56481298dd31f04aa0f140d881b526354d163be92f08597084c165802ea6871eb491e534184aa4982912c0a324490cf60b3833c82df05b40b7802ea67f05d40e6433d86da0cf2921c1eb24854cf60d081cd231e45fa99dc16d024e068299cc57f256f4adc0b153378ee61dec3ae53358cb610e2999c72b06a64cc6357878ea65f079c996c7ad07894cae416888d0afd4c760b8931ca653015403b53278c4609a2992c1d326474c8497dc36d25f54c862ac879308214c7e12a87710eea0d540de92f0a63b095498dd2f126331df41aa433d8e3a0cf298bc61b04c54c562e89194a6271eac97153118f5a1a52457c8af104d4c3e104830b038604d2986c17325b54c2e2bf92b702c1229e3db88a6a61307fc12153078f424b2a982c28f052a199c133530387724b240b05301a31e0c2a97fc0c30875191e3988546814b191c2db4099814a026401744f5827a13d297ec64d0d214bee0b3855903ae4b4297cc7ab25954bde00b82d4a5eb1cac0ba82cf06ad4bce06492f184aa4682977c7e30fb60572976c17d0a894bae91087eaa5d31d14466c7e711994b9e029821aa5234a4420852e58bca086a971c1e90b114b860b98544a5bf121c29f52dd8cb210e296dc4170a894b660be87310a894b5e088818aa5ab075c208482b81924682400c80110554b4e32786d70ead4b46911818ca59f032496152cda42210427dacfb507b94b2e0f684710b114b263ee882ca58f00e4962d25900f114d60b4871b08f614d2961c66323414b0633691a0a57f19348dc52a988e246d2950c7b910714a463a29289915e221a1e3c3ad078d1fc63ff87f0a4fb1efc442527383ce485a92cc04f00a207323ddc7bb0fdd49560d78898a49b19842275241816e007403a52338b8a4aa2916c6610d1948a63c985590af5481632691f8a407198c1484821904222428ffc1070d6a0b5a8f1c7db02c147861d992a0a3bf00fc8f051c18ac647028edc01d23bd475e1e591daa34716f48d1429383f20a4a8dbc3b324b145d60fc927ca1a30f2c91648d59fba4a22469c5c123c5234615690d0919f159494848c9806a4952463c723240923161d9927291870af491948c183f2493245fc3a524810f961e583e491770f2c91442518c2a0942459c7ad0d25227e0db91b6911f0f3444f48838072475a42ac03723fd20c601c91fa8afb1e74901424f83ea093a20ac3cf082910462b1857c87e30f341f843f7879a0fda17dc3a905f5081e0f98206840b07cc1024339879e104217bc3a905ed0b261d3833883ef07dc1644481874a45d21dcc3a507710f861e583e087bb0f2c1ee43d187a212021f9c3cd07e50fd61e683f487f30f341fc447d87a211f2242c3d1090911fe1e8847e8a67159429945378aca14da21cc56908711fb641887ec905f20c441748219062208240bc831102d200e4188802835f223c0d747e5911e1f92411c88f10a91f7644787dc8023208c00847cb90461f2a405c82310151eee44187ba90d3220c43448b1916622c2429c8b310a520064598800901b23044064871918221c2457c8c9118d21e646488789037232440d489791a2225a3dfc8d10f7d21b6468886c90a32344428481991a22062407c8d1101d226e45788ba910322bc4404877915e21da43fc8bf10fd216e45f885a909b22fc4264805917e201243ac8c510e9216646288589127230c44947b191861ec2430c8c310c11dbe46a876e9133234c3b74897919e1dba2cbc8970b2d225644a85969127224c2cb47f19136165a3f7c8990b2d06be3f781ae8fdb1fc40d747e98fda06ba3dfc7e9035d00463df80108f771eec00847b58f6a00423d8c7b100211f860eb85630afa221c46487e102ce062c463871d0e862214468881905ca0cea19bc3a7066d0cee1d3833a867b0e9c19e45358aca14d2279c56709e513d62b384f4887b15a421e443b8ad210ea207c3cf081d104e1e78412881b0f3c206448387a2120a2bdc5630af515de2b185768af3158c2bc5177898245da933c1e324cd4a3e1d7928e87d70f4c1f5526b875a49aa1e3c1ef078d49e60fc9278a4df0ebc937528187b24a0291fc1e1247d094e30a8252a45f1ad491751c78796471a94fc1e90b0d47a602a91e8a4130e9c90451fd879a47f2909c56d242504d61d98134a333172c8cc429187660a4214bc3b3052d11462b8845084c307ec130426583f60992131c1fb04c514fe2b6853e883f0f5c20f518583fa4612225c571089511262b88448889f15c4227430787620c1a185c3b106150c361d8830c89330f6424c4357875e0d5a1a8c3af06a10d3e1d7834e843b07e410e421983f2086210fc1f9043d099e0fd826685a307f416842d583fa0b52250c3d90941126e1ec849a842f07e410b440587aa1012284c56f0a11141e2b785068a0b15bc282430987620c228c3c3af230d0b660fe82d885a707f416942d783fa0b5a134c1fb04d1101e1ea840688070f5420143ff87aa0ffa200c3d50801127e1ec849e8a0315bc28045038ade140a1e0c3ad07810f0e1d683c2877f0eb41df45478ada151a2a1c56d0a8515062b685408a8b)) (q (ReplayFast.packedGroup 6 0x10ac212842f1cfe39e474e8611086a021444791a906711f461ed87c71caa51443e89409044251ec74b94671ce5514ea32883495ab0aac15f8cf88fa30f6c3e38e5528a251ec74b8e731c1e175c0248233117620f441a87cb0f6e01a42fb80dd0cea39fc2168e9c8f8f39541d883b324c6179411d82390442087c009804515aa383c7318e3128a60544a42945f00d61f1c3e587d1107a0484a2b8e6d238e521aa2bc4a328614d463549268a333172426c919495ab2b5435c8e5507620ecc2f2821f003a01140099263044208e411d87790f0e4d4473494571cda466438854579c1e1714a4483e1107a1f2c03480d901ba067c73f9367085a108c13582771d3a3a448d5873b23ad4d467079351233239b42e2948907c220f43e5806901ba522c73f53518d722b6e3bc87870e212b5672a83b10766179410f801315aa172c9a88ea295ab39b475183b11caa0ecc8bf8e5f0bca087c00f801315aa47cc7344ad5876239541d992630476383ca288e730472398ca4483af0f1607240db83ad076e522c2278e7f01da037456a8adb066210d472d94571cf1522e211842d1cf23a4474e86110b861d0413991d6a91300d4707548787620ecc931823b044251447398e0f1c623a8c01a815128e61f1c3e8948528be048426086ff1d15517e16e945f1cbd521607880f31cbe510c7425483806a0f8c9158068a903211c3f7547f846a51f641a87b724b551361d783b10766098ca268260a8f73a5c2df8e6ca8f32ff41538c04a8ef039c9ca547591361b12a39c04900d551c626e8714a8d739a43aa946aa8df1aa4a36c0fd09ae49a2a35c27d073151a6009801f0261519e2eb9358a8cb1edca1554638d721de43c39409046e1c3aa30c04902a201aa8eac7b723a9517e1d783b10766517616982d10b4a516e00f821ea8b3022c1345457875e0ecc312809504d1515630a8338a8a700cc71841af8ad2030c0d7545187620ecca27c5ef00be087aa26c5a3003a087aa25c5d707e1512602a8404a88f021430a8412a88b20ec1f151c980aa4722a21c3af0762041c35a82d8a883010c8cc543f8d2a10b4347543d875e0ecca0b4f8d875e0ecc98b4807858e201c7c6543b9a5a0a9c67854398b76473aa1bc6ab05a550d61af8d24a8670094098540b875e0eb4a05812ea833010ca0c54318b964652a17c83b07c12ec65d98bb106c22eeaa16c5d700920fdaa15c5d724b550a627b9270a84f13dca12c5e30809508e35180f507a1508601d941f89ae507607e8130a837345c5a783191a4d50662e89350a82f022c130541580864652a09c5d107d5504635086c4a81f172c1f5540d8d524a02a05c6d3073550261d883b300a6085a926c46d2499501e1b988bea80b501469383611a4150161b383731ae5500e1b0813d0dba0b1418882f9117e203c4125401a802500c6d6845915d5500e22d845515c550065768daf08ae372224ac5a5080612529ffc1fb03f20a4224ac4950a114ff63d2860b0d1d4cc63599330a6cb00bc94e9364a7f7468414a8259041a16da9fcc7730a0d4fde0f684750f5646d299ac0c326694fd63b987830d1d4fce2a5871b0f26075c990837f27154fc60be87310a854fbe3ce86d30e214fb63d38710818b0314063802ea7d71e9c94f53e98f4216229f3c1670e3a0cea9f2c38b24c14f8e376830ca7c31e9c2c353df871e0f129eec6dd027a0bea9edc1eb27b30cac9e653d7852a4c143ba9186a7ab0e041b68caaa7a715640c653d1902620729e7c55918d14a262ac92e88e8f4a243a353cd8f52485a974c36d25d14f2e7ac823320ad205e40b8890a417022c0fd920aa793154c2a88deea78f11545ed52d183ae05a42a692d10af52e865d08cdf0a9a2e9a5d0c54b0ab22e829e2c1470a114c2e0ee930a9633152c58c52918e364a429e1c139027632729e0c105020207329dfc03d00f54ef600a801d00f54eee3038690a773076c1b98795063e0ee29dbc3af02e207329dac17106a94ece33680d5089d4e0609e9380904f206c41353b181164eba9acd35907c14ebe30d8264a75b022c13253ab82e249ba9a0c1712681205609e86dd035e205417c421381a2084c14a53a9807202da9d3c4870a0949f62b18511027649f42bf53a582ce0e9c0e993a5030d1fa63f487db02b14e963f187df0fb61efc06d8158a72f4e5c0bb82d0a74709ec1aa53838cda4e0a9d0c28f03860c329cbd201272e0b4a9cfc62304cd4e760d48158a737043c0e8818aa7331c6c3a247dd82c21f7440a52efa5de06429b6d36d03154e5e3598542a72b00ec03b5393a4b201da429c853111505b60b68127034202d41cc5209858a48229c8c2c506751dbe09e876ea71f03ec168538d828e141a9c5d2890e851dbe2b383a70dba0b1417c88170edd4e2625084e8a5231e4c9485387a53a0a529c2c3d907ae15029c1c0d505294e0636e82f8a6ff113492f92c0a6fb007c0955379882e4de29bdc6c102363ffa9bcc7710eea4dde2a29375837a1fe29b9c325242e4dc63b9877526c14dbe466818ca6db1f9440f52e982ce1c74974818ca6d71f6c3f45369919a1d0a9b3c03f016d1f862ac87e0a1d719d4875536584ae46829b1c1bd0a894d7e1048291051e1e0c9af536184120a549afc1c306154d762f7805f08094c6e1c1931aa6b70954960c0d525814d662fc93578f6e20d29aac0d508ed) (q (ReplayFast.packedGroup 6 0xadc0344cf380aa1002677c7a1253d33a65f78be98a962fa2673c73102fa0d525f2c6110b86365a5a9c46f26252d2e0fc824096334f1c5e84b1396262c6458a43eb89a60faa5a1c7a50e292c7e9ab85f6917b08ac2fc48ab8f4e4b2a453cf5705ca3d2a450c73b0d8522663d2870d0f061a32404c7250a7d201e3718524900b175c02483f48fff0bf410e47f585fa0b52090c7d502411f4e37793c48583081416088050fe918de13b943c8c1f03d43518482835f06bc44c43a38b9a1b62163c15300d5081e15582048407184c31b404b86c23222008c78d1cbe39b41038e630022080c718804b09961304404404b9cd20b8473687c7075e0ecc0258e5b06620b1a025ce6905c203c402542038f1a39b410380111cc6397c1018e6d1cd20b8c75187031d160e8c73687c707620eb419682210e0251ec74b85d924b6228c41d83dc874712e47484203875e0044734878d1cbe39b41038e630406396c19887c707660b1e1418ce8840750f445088a704d6183c2cd85ab04061de435086a31d463a1426b9281242a1b62101ce9d0b8639a41e587c703e6080c75187011d2e17648f391ce84071f1c0f987810ef20ec41d986b90e7a1d6467991e504063472127c89b1155020601c91c88097228474e85c319dd00463c68e5f1cda081c73180111d0a03d43518807075e0eb4025943d07320e5c72d819f1c6202045f28e9c810300dc40387810ef218a42e1875707c620ec3e9404b9cbe081c73180111d0a1a8c40383af075a012c7188081016a0e6a040c03704fa3a742e18735049e3a8c17280810d8d093e163883b0745012e13e83af075a067c1cd940b0f021de43ab40118f020ebc3bc83ad002238c401f819f01fa0e5c1cd813304fa135c3ab4011900e03c412788bd0fa63a8c35082e50022012a3e9c8ad075e0eb4163943d0732396c39a87551d3a170c309826f0c6d0b1e45683af075a09ac13e82771d3a396c2e18613016a0e6c39a8636849f00dc1d783ad0fa620ec1278ea307460e6413e82c687471d54163c3e51d39093e1d783ad05ca21540088181072d012e2e28037075e0eb43638735073a060495740118d42171401b8359079638143e3826b04fa09dc74e8e5b0c260a0c04088d3002220f41f1401181e21f1c1d187d50ffe202c00881230242093c163816703a204e40254081806e4a9a025c7bf0fbe0632008c1f30102012c0084807900e129c25988099d161c0c7514207840e397c4048e6905b61f1c17883b1075a0edc68a48099a1a201e7428e91098e12e47188e8b007e067c8c942079cbe1f1c17882070b86171474e8ea31012201a537c52909051f36078803702421f34163480985ba2c7c71848079142396c1d783ad100e0cc4a354807875e0ec468942079cbe1f1c17883b1040e38c458f8d191cbe081c7188b1f14de0c3c3bc878710123a8c4038e8509a21c42403c6a10f8e0bc407a880690131f1c1788779036e0ec426b84dd1d0a3a2c2c386a301ea0b1c404886907a214446b44b1f8f8e0bc41d783b107660eb416d82df1cd23a8c0cf839b072e09dc72d82830da633d2537c7c705e20ec45a542079cbe339c10347c18f8220f2103c7c705e22c7c01c82071cf229ba103cb1f0f8e088c01b804500aa39cc2ee8207288a1fda537c3b107660eb45a98b43054e29ba58fc7c704460c3c0ff83b11c1e08fc58f4ce79cbe1f1c178830f03fe0ec467380e71c1e08fc1118b1f82a22c7a673ce7f1cbe0b743e382f10f161de41d88ce71d3a1a4c33c8d1a99cf397c16e87c705e20ec41d988a11cb60a0c673478d9caa1e3273cc15100ee383a677c03707c620f43ea8123030a3a425f2c4271d2239e404286150a52120c8cf84128f1b510c73683af07620ecc1d682d1271e0b4c0128e310b561aac1348ea31cb633bc3c6839904fa2f94748873b1d391e367518e851cda38c425a8781075e1e343bc83b3075a1cd45f28397231a3a442748757084e39e42948d831a1e09346684be584d609f474e861317ca22b431b4cef875e16ac1d982691cb63a8c7428e6d1c6212d43e38e6905da0a0c1d984e919dd395672a85c51cd939561d783b1286e3a8a6cbc3e323b218d26c0d2a107a12f9641d91c6914f0ebc1d9945891430ebc1d9861b28b11f462eb867d0bed002621a8009235246923e3c8a1114e18a43e880010f8e3954a2883af0f1607243bc83ad1d2e39cca448e6d28ae10ac2128e5b089e39fc3468e79289a09dc3398435016a39a46c08d9706be2f92450c8a70fa2000c3e38e5528a20ec41d9940900a6088410f8e971ce61754a2f8e6d0856109473f8e790c2210d4a428339109a2282a2fce552812229c3e38e970cea16ec1d883b300a6087c2ea85a528a239cc11087d1000200dc71894630bee3a8c44e88a30f6620ec1fb83dd09da51b47428d0d895a3a42453c7d10f8e3954a288e971ce63a742eb8d0d084e10b4a4485bf1cf239fca0484350442469433e87b3113a17da3e8c7d1114e3436736842f1d39229e3c587790f8e18a4347945f04421f4472a945103920ecc1d68e971ce639b433a842b084a113c73f8e79086a18446868d970536229aa43c29d056633f2a42c5bb0bf1519e2eb85f6a8cb014c9ca48a78b76175c33985f7114e18d2a2fc7d10f8e3954a2883af07620ecc10b8219008a00742d182691d2e39cc72d8e6d28af) (ReplayFast.packedGroup 6 0x4756539851315c946fe7d182e1207945fe15b82bf195d3d162ec82049e734cc416b4bb38ae2032c0e6492983b60572493c927125216da2afc52928b2157c43f886496b7144c2ab8ff6969b2ecc5a68d29021e2d6a5a6c11b02222d325d9cb0d1766045c5e54f3388f615447f94f2d8722490a78fc6650b6d3c3620b8ef9a6f216240d881b50a8a3b163be87f89c5302f422c8659087537660f787af0b0d36063ba877d0ead29be3ce870c8787079c1e1492382d2075c0c645198ad615b46e18bd70ab2371a165c2e51cc1019e033925b24ee146421287890eee15bc2b885f3085e10ac34682cb1e3e3cb47868f450ce610d42778dd885970b2c3c487770be61a341f6856f0ae23be427785291b52511478242cb8ade15b416584ef1b750b2e3c487770be61a342b5856d1e663c5c33985751bf502fe0798a6e80cf0b2c74780bf00ce38d4a5082cb1ce238d493b8e59079a5294a448e611d12248c27786a301ea129c6c04e0789de508a491ce131d12129c464451b833e022c13b9366817f019c71a82cb1cb245fc17e94a480cf146403380bf1ce23ce42df803707c620e443b8e831d2a15d428d451985963a3a033c0bf1e7239c42df806721a603bc07989231d11019e05f80671ce23ce493b85bf006e0f8c41c88771066218472c8e071cc23a4428c8e889c0f014c07882dd1c0e399c4918237002e47ea703ce8909de50da491c56f0ada1aa425040bf9cb2019c0298e711e7249dc2df803707c620d43db856f0ada02fc35484a1002e01ec110942a8a67014c03b40bf85963a3c79c82cb0212138c2b5856f09e1019e16580bf00cd13c66d885111b6902fe74781531c25019e16592770be639c479c85bf006e0f8c41e87cb0faa20cc72c87770ad615bc3c2856d0ae22d945b18b6716c22da449183ef23aa019c05f80ef01e603c476286ab0fea1c5205fc3ef079a047405f87b103ae05a420584f11c4a08cca3944f18ac213c42778e07237e14ca033c56b16d215c45b0856d16ce2d8c2b7803707c620f43e587d50d721aa42508e2901de019c869811d0da6115c9f98b6ca3ab04242b7856d0a9a138c08e86a901de1282165c2cb099e39c2766d4151c6933a66748bea899f13645b742cba4ee133c16591d51e7200dc76685bf07c620d43db9285046217dc3e886751e2e10b47994ecd8596133c3818ecca3ab38d49e38e88859717cc8ea94b905963a82a5cd1d51d4200dc93b85bf1e720f8c4198861107e03cc74a84271cfa14a42418595081a10d42168e82a3ab1c0c8ea82311ccd374e6e98ded08ae2be28eac5bf250a52e4a5d8e35006e0f8c8ea8834a97713745b754b9895a3a52a5bc4350a5236aaa5ac0ab00ed52ce0878d38a95f00041f153e584aa4f927a3cd1b1d113ce62518b6f094652bc68d8f3f1e8e130c79c4f3f899212f479f54afa95e52c625e84b11e5152be79684ab1e7151860199460a4ef15bc2b89276899f133c68d54ad833e4d9aa51c7770f0a528c38a54ab803e0b52a54c4b70d89529e36983a08f9f1f143e754a58f0a17cc3bb8714a94713643bb878528261c3a5bdc77716f5515e11b9278a747465c3e152858ade15c4942497383ea09b41418250859738d474d877f038252847448427085e39f47388e950b7e12b41ee883310c25164730945722fe0b2c4b994a304fa4e8aa51c77f037207049d883550eaa067c90c83a092e745fc17e878903960a52165ce3522fe1aaca2b81fd007e3a6c3c4877f038e1ddc0dc81c10f0a399c18594a31cd60f0c1aa861b04f6022c13282cb26c208c41db8972a94717343bb87850eaa51c436c4ddd9b9e15546ee54a189ae344aa4fc053277d52762b68571011a107a77cc5711e663c5c7838ef90ce6526e21a8daea9330c7ca4bc15d25920ee2a49d493174d0b0614182c0a92b00940994dff9bfe1534700549399c6153466f54918c920e82a47c0fb0255510e21a9442a91b1764023822d0409522e30d8266a50b17642eb92779cb24a1473b452f8ade15b426692768a5b14bc2969254a91300eca42c2371c09365e2b7856d1b2d51ee2e79194a8db12b42528b6f1dd951ae30d8654a8c715ac6da545f8ba25052a2cc5290c1d515e355945181f60b5aa22c56b0ade36f422a8dbea88701342ee83f4a86f1a8c1e8542f8a521cec6e3540b8ada15c421a852917c14f1e2688d12a78b04ec0ee85110f264d5e95c857aa62704bc0588130a55f21241f252a78c2221943dc884d1072104c00183e4a5031844294840ca4ef126c93b80170b3a465292dc4d31a3533ce2b7857119e548be22a8de8a42b135468951e78b561282090c1211079473e2b5856d17de37ac2a68deea39315b42b88f87812a189420f4ea38d560b5a5b9c01d016d2dbe2b5856f0a4903062b5857116e62dbc22a8b74817f02fc06087b09d2f022c1334b118ad615b45884e918ade15b46864e858ade15b42b883ff0802168c00e841e9703194c3ab4b7b8f0a1c3a589cb1317022dec2ac8b7c970315342a98b8096232dc45b9854d162139e632484769ce710b43ab4e6d8c921a3a72fcf870239396e28b8e5590ea20d2457c1e30f361c6c2a58373280e22bc3a14e0580a601ea6cbc0fd09413476a1788a29a2715bc2b68d129a371aa493b4d1381fa126a686c3d9245d081e2fb820700d133d641a87b7107a1f2c2eb80490bee)))) (q (q (ReplayFast.packedGroup 6 0x6c41aa8aa90ffd1f062cd87750be61f041e091a70cea50e4139826f2746174482e9047203a022c118826505020a24804824118964a4c15987fb114a418c0738f5aa67b1dd499e54398cea1dd41e08cb72872411ca70cc9306e653ac672543999260c7c5a053d5854e32028d3c7750f820f042f9859b234e4e8c2e8907b20da41641368231076e40bc045826505020a2480a8241189619f415b90a3114a2a4c0738f66a7471dd43e085f3267b1e0c38751fb86fa36528d3c7750f820f04836905920cb0edc6574cad991632bc1b98cc6994b32941b9835b195932966528367197137c606481e501d932ae2ce859b0b321df4a7982fd05aa007c0ba821f05120d52636c0ff05a9229601a8047291a4e8c03447ffa9c2300c19890428f8316742cd85b90efa1dd43e0867d0ffe08844528c6d04e609bc80e808b04ca0a0433682892012001c82e85d107ce10943ac906f20d2418439d8df11bc212ec26484af086a419c7cb90652682417a636c67d19892296110867d0be6166c2dc85990efa1dd483688a504da40bc0458265050219b414490150486001c83d85d1084a1d6486090b9212e1cfc6f08435211622b602a8402800f176400348a58cfa229483647ff8f821ffc3fd82730cfa2296a7594fa8ff719f42cd85b90ff609bc80e94f70116402413285d9044e0a04452905d000f17dc44e88a3232e20ec00383e0914b109463647fb8cfa16646088227046640247ad94f725ce407414086132872229445687fb1076469c1289061084a48ec82e47ff8cfa1dd483687ff04da40bca7b9015044e50245c8837b18591ffe836877d0eea30441138233202a1ffc4b9c6d10eb11f062f9859f0b361e2c3be878927aa47ec1108cab12e609cc137901d0856022c74b85d320ba099433682890516090c804803901ce4ea43e08171006e0d4c7cb8199267925ce9ea8cab23f608842f9859b20da10ac211826d20f6425c817808b04ca0a244b95507aa0e0df41bb838117724a9469655079ab20dec1b78bfb254a3692a81c66d288932ae65591fa963f2c7c1f051e988ce19ba655d5030442166c3be87750856108c3ae95070cea32ac672832f0e8241dc84a86112872229445687fb232e20ec12994d920563d8c045823704ca4044140866d1e8a47a40269086aa0f108c2159503044217cc83d90972a0e25ce80a824312e62274a159505211525ce2cd87fb232e25cc817808b04ca0a043368f4523d2013484555078b36166411b8f6729b220cc3fd87b32a0e19bc2198441100a422aa83c281051209448175503a0da19d466247c18bb2166c2dc85990cde47a4140905f009a08143e083e0a3f7540c8fd5505888247a2a7bc59b0b3253daa81c59b0efa1dd4211875d18da09cc136902f011609941449015044e50249768c7307022e42976c2b5056e540c1e281eb15420e0453d4c6d8efa1dd43ae906920da19d4137901d01163a5c13282892012089ca048c731722154c9768c6caa0731341c08b88a9ff0dcc5ff47ff8b3616643ba8f6700a64b9c3ff828929e6410c8178cab15520cc415d8ca4a3f71df43ba875d23f653fca8186751822339411387412021540e80a90b9044e50246098b832a0615649238c0eaa07304c5c18379180953fe83690090cea089c60851fb8efa1dd43ae859d0b3616648fd94ff29e652ae17e94ab0ffd53fe65594ff1552540615d8caea9ff50246098c0306da2e0a8fdd06d0cea30441198f5b0072014c8fd54fd857232da9ead06327aa09cc85154fb8eea33946558c9306e60dfc65b918717494f5683194eb29f532ae6728cab27aa0d849528cb6840f011c419883d106a465c3e587b7040d53ee851867519ca1d0484f54f98e7a3392a7bc289043653d600e8264a9e71df41a88353051253c6048826495530f1495293d5057a07ac53e8aa906da2adaa77d0a304e6418aa76c227201953ae3be87750eb953a61528cc4a7ab2e949ea8ce4a9c316742cc82fd0ffe007c16c540981564a4c9528c4b15260adc60253598b7e4d629f0c52327c14d969ff9364a7f7495c9fd48158ace205299cc1dd267149f60ee927ca3b709dc8ed51d78b86475a2afc4ad0abd22862e088a0a523152c94853d383ae4f4a9bdc55b26f51f861b387e0a2eb50248ba54dda9c25372a73c4bf29a552e62ef94b89247153449140bf896202fa958c5bf25614f262a693c8a63b0e2498e45358aa214d2a14c7ad242d083e0a1820e87d717441f553e786da4f9a9a0c4d128514c861c593409193075c99043cb87962322128c1f504a112063cd84809e1b118c78653b184f64ec2a06c4d72819539629193eaa49b032c926518d8ada4632a71d4e329ca28041af895aa9cb0d841bc8944a9c727b450a836d128d5386151829d12bd537ea6f829b0542257aa6fc97105322642a6ec8e5053223a2a6dc399074205c41ab54d98b7e22eaa6bd3cb04623d92a6ac4c107c5534e2e283e2a9a34c14130413381f204caa67c03b02614e36377938ca99b177c2f0878ea7bf079c9ef54cb8116021c8d048538822214c21d54c9890e5312a63cdc315d2115c6d554c582e6150aa61c1e90b0953061758f68a97f1e0c3be86b7251952f602e8400892b007c0a08494a977187420f54b98c2e171c2db54a5847a01f2a22c5e7080550de3c587830ade051428393c780b20732107c20f0615) (ReplayFast.packedGroup 6 0x45d4a52823d0776301c1528c7b019200e42fc508981c61b5c1fb832b211150e62cd85992871547e02e9437a60a47741475089864e1c2ca8c83bb0b3616646458c07166e0a9463d921d019242244588e97070e0e146638b9b021e11c40538cc323c753842ac8fa4a113032459b8c8b0efa1e243ba87832362462410e91e10a0e004c0cb8cbf29c22e6c238810f198614447d14847a88a0ffc00e80d1286e4c141a2828e81c7038c19583f68fef1fdc42391fc81c71b5c1fb80e3211117e603d878b0f12007492c85f91161038ea8f8675235e1674a8c8c0701c60a9463d8c8b07761e2c3be87890eea0c9c8ba8c9923c62cdc4589041058a329c1c2834517364964087807b00763e9aa8fd0bd0efa1e243ba8c07044e40541939174a1131b5c84483f6a1a30c0410e5089a35e54641dd80e12a4219d47b28599180e08948098441211201242158c8b01b216e483c90d1014e02aca708b9b021e3e9aa82cc8b07761e2c3c48327043a2cdc009805b29c207347d38197021e2e6a5feca8b05562ff28d7d1af0cf2547a8d7d0bd0cfa428a1fbc3f71e8b1824a8b488b9b020e8233bc59d11150fde36b917f07ee19dc85e867901ce428233bc6d707ee545c11b85b90cea19f480a90a32a0a422c02685d9044232bc15491af1e890fde8bf83f70cea3d94a8b8677048519ee0f1932a8cef07fc33a867701b20d6465782a918f6082433d85d1217e32646578c8b061e1dd43c18b3703b604e438683b90a1620a43ed881302ba0b9417b467b8cea16e433d90788883110402f84028cf7088433a8caf055231ec336820b288a469c84445f9868a4c121fbd0bd1ece19ec119952107ee19b455b43f7848607fc7b390bd06b2166c2dc85990cde08241059445211601246578c990bae0c3c2fc8b37113a076c3d983b907ee20a440993dcaa47469c8455521a17a3d9c1198c06a2ff45fc556551da80211dca8e951f8cea4282a8ed40108ee428aa8dc66d20c9546660382bd1559415e82c867520ad545ea808c06aa2b11c491b551388e2499e0f6859b0b3248dc9334f5d80663d72954c1ed255154461a280912609543e1a28266a3c71e2c3c482d505a60d0407f81cca0cb41945564c9d8a16076c1dc932b105232748f1550d81160a3aa85c1b5033a01fc1474c9d827604e464e8521193d54260879507a57215faa7fc11702b953e6a7c82a905762ff2a7ccc05054a31e2a70c78b0f12067c34b5493954a0afc6445439a43a499e07680cb0cdd4846933921109014cae3cd932b09011f263e48068a5ef148c23b52ef83d6485a8d3c0492525222e144877d0f121dd43c18399074205c40ce888b23c141961558c7a9b4b119c0764c6d833e219a570c025016d2ade63d82a9195d25ce08781d125dd222e6368356909f213c15582a91555213e63c82bf15451f0605583a08e734f0425046d78b361df43ba87c10e721b5c427827304de41ac823901d0b92022c3ac82650512222c304827304de40742cd808b04ca0a24804822318b1222e13983c10cf20ad415b862f2872418c57080e7047d213e3ba87c10e721b5c1e0877d109e32dc44583b720ae17243ac94f920b5222e835888b0c123042445d0470eea0f0465b831d1925213e3ba86d707821df4427888b0b921d644b98cc69553051c104830a92e7172439e906520b5222e42787750dae0f043be9057076e222c4b98cb8909f1dd43be906b0b921d644278609234d213e2e492f720dd1b5e3ba884f0b9241ac1398aa9156e32dc9528ba51b4a339436b8cd5025e324c08d8fa69b4b0dfc6494ab78b9253848354aa9909e172483582730eea19e48508aa9156e491c1e292a5036236929d1c117173d36963be877508461d7485b854529252ade4278aa90b9241ac139877d0eea1d7455b4a7d857a29f2554c5c920d6222e3a090b6909f2aa41398cc50efa1dd43ac8aa911160cac3be87750eb22aa4427873d04e61df43ba8759198d213e44590bf047a3da411c9017008e213c11082730b7232bc15f9292911709cc3ba8da519ca304439e888b196e0f140f58b41156a019403e8f689b4b09cc3ba91a70e821cf485d4aa98efa1dd43ac859d0b3616e4835906f0b9641749d1826f203a3a5c0458265051240246d28221047a2aa47ad804729fe364c1599293806a4a4aa7fc2b50c5e36526d2c26f203a166c0458265051240243ba94391b4a0f1495281eb27523d6c11292f718e536963ba943925ee31cc1568da4a9f7015493254f385660abc6255439856a0adc31782b1154248f46265409a3d622ea9d1d2f7198d469e60991a7057648f465c4ccd88ae333297bc73b20d14bb69768aab05762a2a976c2bd057e3012949c069245622ea55bcc9519720afc1b88ab701562e9a8d3cc13057a2ada39cc7c10eea41b48d387390782416486083b705d2349a8d3c5c921792aa63be8775078a4a9419281b103d602dc97b83528e731f0439c8609217922c6064828e8ff706f414747398efa1dd43ac906d0e72541c3ba82b128124bb239cc77d0eea1d643e0906d21821ce467287fb196e222e1b98c928ff730441e281eb16822ad4032807d1ecd1ce68368739057653fc6094739a17a41b43ba86570ff640546579247078a07ac39c8225294a3d9a39ccc13181e2a2c39c873f247e116c3ffc88b116219fa3fdc77d0eea53dc8178caf078a)) (q (ReplayFast.packedGroup 6 0x172c2cd85992a7e54f4895866f108e032ca8e512b844216e42cc866d04160a242019539286e469cab04847908e0ad415b829f1575445689591170cea4452a99c5b920b241247ac826f203653dc80382252a65433602d821c9eef17e47bb82271ed517e61198225219917ce11782231ea50f9e36b95350be60f9c0718039077608f42e585c90b3a166c2cc87830e1601f403d80e701be17e402a805129c219bc283844b082e19fc27584992a9554d62f983e701c608f4969530383b64c0a1f3d53506560f9aaafc2e51f210f9e36b85f32abe039c8d780df01ca54d4039823700c6038c968830f0b3e1e2c3c487752a2222c40e6808b026e46441f391b516d636fcab185111b910f9e3ba85890a4a1c0c1f385d2a07342347cd82e52071558e1ac8d9316d6076c0b087db105222fc2408dcd260e3722aafd5352abe038aa1bd43720f55586810826f2115557e19594f3aa6253caaaec08918d9555674b838500fd55268ff830ca727473401c8c6d239a1e2c3c4803911064e4aa9ac5f32a92039ca9a554d984e54ae592810f1715458ea9582b7053e0ac454648d1a2c6234415a82b71525552636b85f32a6a550c2cd85992a9219bc1dd80cb007246bc2ce807b29c2007c02a844b084a105c2e986d5093e552e9368db6aa9300e42fcc0c9077617e2aa1d2d301c554de06480e5007217e670285f8aa6b01f42f9551d81da07ac968543784de407a968d2d122eb0ad414f8cf88be71b5c071953522ea18242f951e3a86e0ad414f82b1182d22d639a86c68be717cc401c67f18b20a64684467f853e0ac460c45f38e1654dc229859b01924b4c1dd83270be619fc4588e97070e0e146e68bdb08e22dac69d810f1b92029c8f1467f8e1654dc22992d3064e17cc2cc8783236253dc220955108e254722f9c3bb019217cc06c83590b36195c1588b252a8622c41258e97070e316c31787910cfe09d440188b4aa87172c2dc859929ee0874a9c9551002601140a994e125263e62a9bc59b0b32548c33780cb01da07ac9695523a43a4b4ea9b9554a3d336fc6e4851116d5474e1588c44a2eb54d407186d723a647a48ba8d09053655328bac599048645d4220822101b216e414492d2aa3b2dac283951d1b914b4ea9c842b2a4609bc80f91a7204145d68f4830f06b2166c2cc917525a619bc06580ed03d64b42969d26704861e0c33680c904164b4c07694451b9206cc2838b6b2a3b14446df51758b36090c8f4830f06b216643be850b25a619bc9d680cb01da06c40f581e50e06174c8ba805f043e0bf4a8e52d3a4ce1df43ba80ab243a2f6c6e48d93242215642ab8dcd25a636da8f4d1af0b3616648f48599235e090c220822101b216e4aa4554182fa0d5aa91c42b2a45474e071859b2a86557caa1953501c61b5c2cd877d2a96487462c954129ee3a5ca888387070a2f6c69d8dcd0856474c2298471084637242a293f31b89552eaa180e32a965572aafd3ad18b25506a9c82332a8242f2aaed54318b150dea1b8c4b0536307aaadc05f043555667a982271ec9555e1568c58aaab3164aa5c2ad1b25550ea9a80e32a861b5a915d22b00dd550e158829f183246bca9b842b2a85434602d90d0aa870ac414f80d90b36550c4588e97070e316c31790bd1ece4054452907aaa8746bc15885b90b3253dc22095432a7154de15882b5188954d607195372a9654d2aa9cf61044a403aaa5c6092aa554de07195372a6b54d4576553781c654d4a9b859b2aa6090caaa953d0b36090ca9f94870cda552aa9ec0dd2a7a0a24a9c555581c60acca9a8d92aaa70abca9a8c58aaa342cc1379028aa9f42c433a90b2aa8f043c7d15535853e0adc15a95372a6a2b64aa3954b9bb211daaa3c66d157954d6aa382b1053e0adc15a95370b7246bc2e5823915b22af42c5866d280254d2a9bd5372a962bb4159954d8656364aaa5d2272a6f54dc385829f056e16e42cc95470486110455e82b1056e552614495390856550eaa19523aa4641eaaa3c2b12a8b0adc54a55438cea5506137902caa1b0334a86548d98ce0abc57c47f38bb252343f985f6aa6f1c2ca9b553d81ba4eb4a9ccf6704de3d52a9bd5392a6e166ca9e82432a7e521c336934d2801229e4538f68aa7f54ec14493acaa7b54dc913553ba14609bc8125539a9e654de38591aeaa6b3d7c838900d2a67011c9495531856e0ad456c552f8cf637b2a88c1bd2a220a3aa96c17d02e60e7aa95d52b153e0a64560552b853a0abc60f551f94f20a745a444fd80ba13f4202548795da0a7468452d19b260a6c68450018f364b42423d48715be0a6c5604407908e400420354f395da0acc6c95437855a0a6467e522795da0abc62c5163a9e6234454f44078cda1e2c3c48407244e0074a8f4fed9fde3fb28b0d1610cea458a423c66d108d4006336878b0f1213f4a22801d01a250da7f7c67d0cf240027f6cfef0cea3fb2a94d2ef00f9549e8588227201d549638185d2aa43014c028830c96e7004c5b9551d86ae0e5a8bac4250895038e0718cc4a0af10ac0764f45a14a0b7c81d40e381c6415c7a286090eea45d27a2c0e31e8a415aa8dc31f1809415e3ba9057078e4bbca8d951ca0af415c6458caf063e2cda8bad2ef2a314226172900498db065c05b4bfd97fa0a9415e8aa287ef00fc63640e387ee1b5c3be87890eea038c844823d064e) (q (ReplayFast.packedGroup 6 0x38cab9860718f2562622995878c8a1a42ac2c6452b0711bc348557f901e55fa63ccc79166d5606012801f01ad31e663c9572aaff206417b8283059155f695c857898f3322c63c8b9b28f3079c9ec4c7981c6181c322869108de330c63c8abb198d31e608781d92acd2aee36891ec954731e4a3c8aa3055a0a6455d4aa395560a84551547998f22a2c546829b152531e6a3c82af05720a8c63c5479a8f20acc14e8c16aaef2af414c8a94aae7038c33195732aee0abc14c8abcaaef55cc0719577152955ee0a3830caaf311bc9f4c1ef27d155de3319575853a3062ab5cc072ad62ab2ab9cc07155a038c331956b854631eaab3c37f29f9555eaab82af05322ae2aabca8f053a3052aa2caa517fe0a8c63a5537827a13ca3a3c55911920dfc3a353a3aa1a4c12544ca89172131ce63982af160d2ee6a9b93a3177154de08781111a954e8e08b8bec972f54dc9d18b96aa6f043c0888c8caa6307742bf88872442043ca8381a9030d4a5694a8410955f116c557551984120902a89c7750f0650e6193870e95132e941578a8896072c0c1578ce0955f11545575223a44615ea68cc233080d32765d781111a31101e7d39545217d063e8528f9f05ca40ea071c18f01c617342e391ed193a54649138cc487cf0f9c2035393a7264bb264ec18f01c6544c0c780e30eea07ac1e2859b0b3250e464e866eaa3354c4a9b8d55aa320ac46aa553781c61dd40c7953103d60f14a9f8c9daa6e3272a1cc0cb03d6119ca1c8039084e01ec02a844aaa8b0b94820553f8cfe301c1528c7aaa63063c07195138b8e17348f654f98f2e32aa8f6c7750f060cac3875065a0ca474e14f82b7157932760f5842d2871063e0c78c9d25a63312146c28d16bd063e64e818f16d50a361598a78831f474c64e828d01c647b415994f9031e2bb2a7cc5c70b9a1e0c3ba870d0a161c3c187832900c6372469d8d6b0f360dbc09c9302a3db32746c951d3993a33120b0d1ed02c145d62ac8379242132768ba82b5193a545a8bacc9d23a6545a64ed53f031e327268ac141093d327664e82b51a2a55ac6c84d15993a0ad46c8828d193a0ad403180e30b8e17342cc87750f061e5c38783290e1a0c3c28591750cda22b468a8b58993b32749eaccc3259b115455b866d1975327607185cd0b8e0a340318caf0f321df43ba87830e1e0ca4386830f259a2cfc6488c9d06e60d643ad8ce2a59b1e64ab34cab82724c2a146d2cd19560a34aab8cab19894b36655828d25a632da964d0a104663d7a3e2c1bb06191ed603487c50f69499e2a2853f02ee49a2655c28d25a6545a494c36f0cf519de3cd92cd09010a3614694f301c6171cab88249061e090c104828d0cee17343c187750e1a142c6c9842d24ce02ac5b58d3b1ad637245ed813906de043c24092c9125119de14686772a611f863cb857e8cef038c2e38249051a55c412182090c9e19dc65595130c9e0ad433680ab1b2236246938bc91ae636543cb84550fc10a36662917f198a0a3421680e2851b55c407185c704860a34124830f0b9a1dd43c1926701da0794386850b195e330caa28b9b19164e661b8867a909f211c4278ab527aa32da640d39923c653e465b82a1190155c69688ab719892cbe59a8b2f05522d02071c5a101c555beab78b6a968b55c414f82b5168955c65af829b169155be15a8b58aadb54440e64de58a223792a70c04928cf1f24a334d63807e53826b0c0a7231d345699c930b026e04e409d8d151ac6045c283851f1ac155ae15a845522ea19b46c4536ba6d60572ab4c103039913f606584fcaacf2cdc11e830f00c61dd43c18329193204e4985850b0a261c3436a8cbcaacb0c7c18c8c8489fb02240468bb309fa112aab1c2a918fd55166618455197619b40658c7b01da0aa4aa255618bba0fe2aa5c73b198d55160f58caeaa87051c185553fa9e645faa9ec32b078d54d61958248aa670e343ae5525a9e645fc6625503aa2e33129ccd1e329f2304295bc455181d068e3ba81eb078a025c0cb81a299931c2ca924b3982d24dbc9cc41a588aa2ce495b8cc8834707ac3ba92ef0192540c9eb418f8eea4b2a0b1c18f034606420afc163034a057aa8ec1a903154bb69768c2caa071df43c487750f0643448f054fd8ab223249118190a727324c1578acca5db2ffc15b8a8e9aab55146034a7d9aaa0ac453e4d5594f60adc5c14bfda2c62ff46088ab5054632023fbc8d125da3044a7e8ab48daf1e4c3f044418806034414743e7aab6017ca8140e38dae0f9c22087f701c5350e6a18acd08ae35523fbc77525de4e4a3e6c5dd009a1fdc10240e38f9a1824220951d01ce1f3407183e7235e4b4412082090512542ca94cd931ad60c645b5551d8dae4e4c220550ba0b209bc80d54f782ea46023e6c44107ce038c3ba952925a511061f380e30dae11043e6860904911f363ba92ef078e458c33684770f9944ae15b82b115311f3689585cb0b921dd490b92ef22c619b40da83c70b3653dc147950b1d2e00fc19f9401209e3d7c8529071201a3e7c81d82eb02a2132c17886a10f9953de3ba92ef22c619b41e3859b29ee54fca9e95392a6608bc54bca9f152e50de22a8a9ca2571dd497791630cda0f1c23b877525de46bc913444187ce038caa18221047e092489592d10b3211042e585b9051254e4a1b9561009253cc06c9292a257) (ReplayFast.packedGroup 6 0x330c65e8c8b19324fdc08b870b18f2057a641c10b156e31d497c8c0e934b2adc32f865d01c64be44d24c75821631d459b81a30eea320c8bfd2ef2b09320e0d19585061e1e0c0718ab70cba198432f8c830a1614444ca917f197d320e55b934306b2197c32e81a301c6322c63d8c770d9a02ac3da8b9b2b7a565263bc999132a16da63acb3702161dd463a92ef0346561263acc7718ea042a63bc513197931d60d18ab70cbe31dc10c830f180e31d43858c9918f608048074c75997a11cc3488c751932322c09c8649022a565263bc1a3064e561263ac69118ea31f463b81390c92320c08ac79326ad042e0d1956a8107144c2b1857f2a0e4c2c442810b022a020aae8c5df0c19573e3be87750d061d5aae6c1d506e20ee2ae5c1f9047d57260f084570afd2aee2aa8abaab8f05a43df55a3ab4632baa8ec5a50b5619ba45fc11103b60de42ad88bf105220b43ed87e52a395716a228508956f2adc66255c386e224eaae0c3d707a6192421855bf86120c1c0a1821aa9e30d44a7883528f6b1df43ba87b4ab7b1e4c08785592b5d54fe0e180ec859b1df43c182cd2b7a0c3299ac37115491b3e32486cea5ff0d949d2521389121412832c17324251ed6324875681070eac42880c325fe4cd43df804901061ed255bc1a320ca2ada9abc1dd0a26045c2aa9356a0cb068c83293db2a7d56f60dd83568d9f1df43ba86cf0ead56ee24684170a7d56e601f812aab6f185c32a55b583f207f418355b38c3e4eb2ad8c77d0eea1d6aad7c1d10af6222444387db24425476a8e815ca6db4f9c1b6816726d956b61548b94ab5731f41548cb0ab4f3224a98c2a918e93c7e3348f1ea0cb068c83243e78f06525a0d1c1a30cc633120d1c77507ce4b2c0d1517fa92e545c2db480f863e203a0d1c1a307ce54f48bf550986fe2e62407c1db101d4e661889398a92f147ca9852cd8272077418a950890db1b3438843e787ce330a407c10f06e2525a279c6dd02721df43c187d70fb6203c436882905f213cc9dc82c308f2338c36586b687cf2cdc1f3950525992aa618a8c8887cf2aa4333866b0cda038c3c192cd0a160f9c289917f034a16dc65e953189124f562828501028a100a966caa9259a5594071917f27aa54c2ab2d565195d54c60d281dd0fc2224441786670cd632bc4cc867b0b6e0d64645877d0eea4ee466386cb0eb5545e1ec83d50a014b360d186670cd6038c3c1820906520c1caa181fd195e26649668cbf19160c7c2db82cd194e14441ad867aa9af07f41ec86b50b6d2aa6336891b1552330c3cb8b3729ae54162888cbea9af068c9b98c9929ae0c5464554d7a7b21dd419583c106b2079c5cd953119154dce19293730412227a554c66d0346246c333866b01c61e0c55493db27b20cac0e781b303ce5414661879729ad54164568403041608faa6bc5630a0e142428583d90afe265465d8b3719322ab45cd88850b6e0ea409c80bd09261efc0b48cc09237330c22a8cba9233246448d85b6934b268c4d285b695530c945544d199a32229a95cc03900f521c636e813d0efa1e0c43888132b4d4a2e16683529ac70b9481e4b9d8a26077408892b92515068e3318cc50346545a5cbc6a90e19068ea6b81a50eea198c33580e30f06068c306899924ae2e5c66185230d9a1c325cbc0e329ae06944cc92570cd61dd40f583c50cda32ec6038663198a2cdc30681a325de0c3c06487830f2e115419386cd19321c3409c850b261608cca828c7887cf0f641ea89a50a0214444ce41a583f607e445841a38cc633140d1877529ae07ac1e292ef01c6198c333866b0f06301c3068b371332265465e8c8b07ce16dc08b81a5064e32640af8d630e1a143c3548501197d057e09c830f0efa1e0c28587030a42057c65f87d70dba2e72585cb9716622cec08d8b0a83471dd4a6b92ef061e038c331866b180e183459b8cc5198632f464587970a26068c08b81a5267156a68c885069ac71dd407186630cce1e0c38686cb0caa553a0d1c7970eea4bbc18780c903d619ac33681a2973b203c43695a6834b1dd40f583c50192358a0d1c45308aa03b40d18063034a2e72ad3c4f3270211e416186b69ac708cc6b18fa6a9af198c6aa8cc4a797535c11793caab3b569414d959cab4b33e414e8ad8ab4731ec1538aacab43191467f559f81ae0732acecabd056633e2acdc38d0eb134562838d150a015666047826499ff11cc3484c21ab32308414d82991899308667f82ad184156666418c13054232e2acbc11717195656663829918b5564e0ee81392af9564638d81690e862336466818a8fd7206c3f5558f8e3a0b22ac4c81305f1561eac382ad053233e2ac3cc190536311255dc3732421038e0718abb0c0a561aac2cc07195e0a8463d54eda9da428255dcabb08e6038a95dd2e7257531e6119822520252aee63c8abb01c62ab43318ad905362af2ab9c11102c531e655d80e30cc631e465782a718f531e6159829d19f12aee07195730c0e562463c8ac518f229ccab9947901c655cc30395851576563aac2c0e32ae6181cac28c7915d5563e3ba957318f20cac90b81cf1506562c577558d821e2a0a63cc0e32ae6181cac48c78ab17043cab34c7998f20a740718663168e038cab986072b0a31e414e86631a0e55cca3c80e32ae6181c63c866303b20a746768bab021e559c55d8d0a98f3))))) (q (q (q (ReplayFast.packedGroup 6 0x3662b1fd63f2c9e34241508d92ac9f0a9415d8cf89ea3014c7a8487f90fe20da95bd2b71821404e8098f629bcb17a410c4b759bca2dd45bcc50d16f137962898de4a24344841198f728fe318543f882508fff1e5c3ff84109237246c662564d827245fe0eb811122fd4ade95b8c089ea73d4c7b3564b93262daaa2ac08528a9556625584bd22d948ce26184bb09523fca813d031203e12cc81350b7898a48ca3ddc04d0f75404e85b822d20213e260fd827e914b0a0c4524c7998f255627c1c5c5217d3d4e80a822d217917e67df8fcd09663f1a115c5f91eca3d4c1158f588bf317e411a822920253dfe2e185bf21793d462f4821a914b08b44524f4f9e9e132c25a911e9e9f43fc25b90f89e9b3dfc7a68f4f09663d427bfcf7f099612d47c44f7f9f0612dc7bf5649906620fc20956479eb641ac116900898370a6c60d56458bbe590e2e3860cac8354fc9a980ed176655aab1fcc19188a0aa462c563d9b7a143c5b4563ba09e3d7c114900cac6f58dc7af5639a05a08b48015637a14208b480656358512559ab19cfa302a2414a915c8bb006a48aaaf3c1fd2bcd58c601b84cb2465581e35a9606a463170c9184b5d96ba2f2465783691ae52c5627b8524961b2c545864b5d96ba0dd41af8ca696bb2e6c1ae8bc2961b2c345ae562f8f06179c9ea95c6ac5b078c0ed8b68ac573fcc2598fdeac5336446c984551b112d6e0888b5aac4f105c2254d618136358258acb0d03b6075458a5625820e139ab11c25502e20e241aa47458e3a059c3a248cd84aa0e2c13f4745919a1d12410c8c910420cf2abfc825103255fcb10c1a90675587e69382a719d9587627d8148ac3701dc121561982724bfab0bd1ff0fa54b5e2ad92d6ac2b0aac67656138366161ab08c2ab1a0d583e1b28367179d361e1bf8d868323043c0c84a8183b6074454055ed83a2043caf6560d88b62daaaf3d5e7005d582e12482410a6700e429952498722194c924560981f656e2b03c107093d58161cd827eabe355ac2844ad595aa57c2ab0c04d2ac1580e01c807690a71e4c4295601936257fe1538a06abfb243c15488f8abf757ec55c406187fa0182a1dc463269933aea1d82bf055633aaafdcacd05522b0a906c77d0eea4832afcc2a716b157c656c95f915d92b5656a95f0abf30aa455e55f794e62dac1558b46a34f09fc1e2808b0362469a64ec0fd09c12ade55b8c9cabeb485c0d9830aabe7341c1538aeaabe334241538d92abdf0de459c55ed858a4db24c9c99316d157ae1b28d72abd3114c98555af858a1564ad755e78f161e2407f9568a9ef05e4a7b55e58f320ee2af1c309046e0c32af0c1fd02064602aefc5a90b5e19baaeec13905ed44fe89f86752279410e7d482e52085576e35582d4abb3032c22555d7818e01828d3c77d04ee0d4cae951718b86469a245c48b0a0945868b0867d0cf245c2586c1e303ae077458655d59a7a34e42a58d36aba7187c13455c78bce0ffa6b3c13b0272359aad4d5172b512f1e1ad837106e62f1aa9fc1b32a7d56be087936c96bb2d740e88bcca7431aac9d05595825613a20c8c3712b9a4d240c854fd83ae53f2ac2c37117b955f62e1929289231df43c185b10d6e124401754f58f161df43c4877529e955b6503894b06e2271a913c089010e07328eec78b0f120a24145956c9aab35549134bbf8f161e245df959923b955de081834105a155ae02c8402993f327c14e9576aacf187c1324543858a4e0224bc4970a8553d693a821ea91b075cab353c3a5ea0e5a9a9c1b126a54e86a6b84e6a72700b401592f525194d5e831826d20494bb60de8356a44707ec0fe8a0f2a8227b28e0c37b070234ba3ebd5c70fad45fe28985572af944ae237934c993f2af41578c18990715340b491c098eb3e441378fa898e7156491193d2977f187c1314b97803a03449824abb885a487255bc10f022e2efa544c2b715a529f60888c28932711545b0498384de407244fc289113d239e2ab95ae90e3239c15b898289e707ec0fc81fd27410f9e97682b12725068e53e8a8882bf31cc15882b71541042e895948c81072adc0418c83134a330c0718ab70216020c305865f0cba1dd43c1815f18ea1c3a0afcb3703462adc32f86610216020c071860b02be0c3c194917f07ce1e0c3ba86cd0e1a142c65786cd0efa32646458cbf10e220a424093b906b215f4663408381c6068c55b810b0c161dd43c18083190613cc38a917f25f21494305899289e72cdc279850b27ee330a279c60b02be0c3c194917f132632f497c93c3196a324464f8cdb03b6045c279815c9327197c3308cc30eea1e0c2908b9727a9020e07181a3156e042c6418b370cba198432f89930ae6182c3c187750e2a149455d815f197a142cab2808295771e0c10791d1028e5114a6b8508932732f44c989978a262cda4c9cb3702be0c3c1948cbd010732bc305808308a6322c3488abb0c92331a041c79b01b20884330865703ba32ec63d89971326326409c8082a2ff197c32e8c769907038c0d18ab70216568c0afc60b0cbe198432e91ed02be31d63668c7682bf0cac3ba83c10f061c549ec81e7036606c48f6953d0a4a31dc3c186cb0d520e7c284925129ea100a085cab7021631d40af8cc3134b148c9fb415f966e042c0d1877522fe068cac28c7502162adc32f81a3064e08644d28c83156e) (ReplayFast.packedGroup 6 0x15a46eb849309f21c9451b8a350ac23cf4382875729721e3a77cce090aca158c77c92df0a3e379a96fce091df215a42b192df0a3e374296fc4532d923be496f87f9089206f427b8540a5bf5b2477c877d25be38242b18db49df3159c2b18dbd1c1314849a096c908a63be42908e088e531ca439685b6adb319843fc56c98ace15a4b6484171b5214842b485632d92105c6d64f3d8ad2158c79e8dd0ad9f032c22756c9a68252562b285630a42370a79ecf41098a132477894151c9d35062b285631b8521766ef86c11a8119ce00c802b0259117e00a949488bb178437385b68007117c74980030ce63a9401885690ac6117442e88812476128c2649195008638ca72ac03d2651117e75280031cde16f4b5c8859106a3952001cea52d92000c779845f098a3d0a22fc5bd1de6117c79e845307ba20cc3d9886128965b2c77e96cf1e61000eb648e6f084e39ec0018ea490af15a42b28856ad8b5b1477556d789763bbab68c03b26515b262178e9ead6f01048ca48b98f4e160a001c5bd0ad2158c00196c907c1000e2b485650ac6000c20796b7109521d643a88b8ad9b15a42b280850c2a1052b5dd6c12d7648ea018c0312da25b32b6ac5690ace158c6eb86610f4a1a32b69c7a50dc61c32b68c5cf0b96114c348867d0ad215942b18daf1b923c346e256cd8062172c74c40319cde3a94b668030ad9f13dc9a08431082e3822b5cc5690ac65ae2b66c5b90ad2158c72a96c9906a5ade42c96b6a68315942b38dba9cab5ac41ee4e098ad2159c6d4485790861ecc4268833081e000c1f0445f8ace158c25f83dd1caa1452018cea5006238242e3845f0b7222ec708445f9072220422f8e2d1c4e131491d445f90661ecc2ce85b90ad2159c01a885708be12fc26284cb1e6e3cac72693412d663bea22fc5b908bd38262dc8e2b1e82131422fc0dd1c1100c6752845f0b7215a42b38031008a0154b5883dd106620e43d9888107e648ec77d56b1898a3a4a018c031272a5ac2b63c4bf2d8b131479b56b188be15a42b18e33238e20d442c96c4a47715942b196c690af12ccb66445fad923a62018c0d90062011402a85690ace158c22f88570f660fcc73a403181b216742b485670ac65b3c25f84cb096600c422f885710b21ecc41a923b00020fcc73a8e331d0e4d04746403181b216e42b4856300625ac41f056cf81b216e470456cd87c64a84b65c5650ace1a7c23e403180625b262e38e9e9c1315a42b1845f10b60f72018c037006216842cf85611c12393c07280df01f2026c01756c78e76157228bc5670ac6054c25585172d7a218443956c58cf21172b61c087011b02343fc56c18ad21594308840c90bf01a43e5885ea89715a42b3944aad7f4a84b5ec5650ace03cc23f56bb907e21f2b5cc67308b95ade33e845cad6b15a42b18dacad6701241f956b190b6117ab57c7a307815ab63088412a8ff1764a3f56ab88b611646a047f183ea1fc233bc1e30ced1b6e36586d11e3d18f61d886e50f1d0bee36d878305f607fc14a40a58c7a0292b54c6632cbd5a8e02f96a2ad4f18142ff85b6ad4b038c8c5517ba2f6087ab51c5ef08051bae3758506a73f0d1c9cf4f999f320b9481b56a18cc604d4b47d68f05215a7e237858aad3b4cc4169569b843a0c0c3c7569985224684068821cad2f0074066821d02691ab635886ad0f1d5a56373878f0d621422839c4af20e55a4e25990a8ad2313142658fa4ad1f0334133556ba4ca178cab5805f02695a362f2821cad170c9c10e485b90b620dab44c46f0d295a1e35386a50f1d5a1611b807cab771ca4add538b8e4e0d5a413c12702524a72164c82705913b463d291f88aef1e4c2aa86c10e3a4e2c2bb4ecf9da23b3c0e656838dc21b7c2db56818c964ff2951c7a525461b7c365870eabf71b8c28f870caabf1ea497754318a4637622bfc7970afd40663ce87568aff078422d857e9a2b557c80c4c4b8d9629ba037c6e30a0d01b6037800100d9307e0209430953f16642ce93d51a2a127c00f8402951b2a3460f8a9f054e312a675c3ff2b8e305e2f5878e952733acafd4a8d95260afc1548a8c9527305c1558a92acff4d7414a866d2b8d59f69ff802f253a014c14a429783f20a5ab3dc019004201e2a49d493192559e61eb83d30b5a167c32a8430acef1aa424c4d759aea59dc646835b195159de1b7835d1a4535d66588d751a5159d66569673a3f6349c1bb8d3ca3f70dbc8fd5671932a2664017566f8b4a55aab36c5990b461952552caa519260af45ff4c87880a01643fc404b994a321c0258c94acd70e54329875eacd30e3c91e56678c321952b10c829104a204c40c962105f159963be87710d1d55260a3938d2386556caa456638efa1dc434956618c0a17fc90f46078c02181c90f406780ce3a6ab2fc60b024b1e9434a411f824a001408f565d8bc61832a33c6192469313602486750b7608cca334c3d971231341b68c3ca9ab00cca6a52318c5248c2540c1d91501484e3739212892b1b9c24a54e7806a539a970c72525c1550e3779542aab717bcaad53ab871a4eaa296c5650a5959163409644acb737246e2854d17b559660f68588acaf039c3485655802e007c03d45df8bbe172c3064b3b9676334c2888cce967b14342898b3caca70064010807aaca323547ee84c1094e3fd25bacb751bd9593e6cd8bcb0a9a)) (q (ReplayFast.packedGroup 6 0x194432085b6a67f0a1c99f948a95bb0aec56e4b51a4ae16dc30d91a0962f2ee458b811b16a15baeb758b2aaddb185c30d882a999b15349084ab5956a33346704c5fa73e0ef43c744f598be115c63741618dba04ec0b084f49bef144c6fb56eb94f20ae45af56e994ce2c8c15f8b2aa2670504b70448b8dc6122a7bfcf7f20f616ec83c51318d961b442db4fd9871e49727eac45b0dad36763d4913298cf0ae46164af995f236746334fcf9faa44c47e784bf1fb144c626084c32261367615c8d9cadcf0af415f8c48a2931dd4415513fa29244fab72c77d05215b8e372830cadc31b8c2824cfb8f4a199255fcabf05460a8456e4abf99f60ae455f56df852a04d4b64c0e32b6d527e30d96c8a01709e49d74adfa016089c83c4ac18b56527a461c8c315be2b0267ec1b505292b7e15182a115bd2b0656082b919f9001e2df8006adbb16fc2ec8b1eadb71e7c34a56d78ee61e0c34a56d58c9609fab64d48b04c6023c14a56c5a3fe4742b5cc0c905295ad6065866108da1fe2b13c6490d25585e30d827b1d2d583e32492ad8f3e4aaa08fd2ad023d55ee041868eaad3301c5568065166d52ce377957aa8fb51f4a6c549f84b246da9e8c367058a48249e89380a92b1e842c3546f81d647329bcc6052d054dde10e926300ae46829b7c053047601ea9b4c209052906360b3836d03192ce62a98b38a6c7585c8e84bc18b3616ac36c4bb197622f1cb078bc08a3b0b1487142d9a6620b6219bc167066d123e0f3851c82ef05dc24785408fdb03e40984537875204e43f6441188224d2c29b53418cc2119434a47698ed20cea986c7ad07814b7e1c896aea5b71eb497751fd9c6a0b2e1658ea6a36b16fca41513b9bca498c34a51378b32169436c5133864e1b9438a45f99e9e17e288dc5a30b560b5cadf50fbac0e1f4a877c60b0d213ef630186090b6d3e0e2df8f829f7743ec88d84b51f913cf6899913b086a44da14bc1fb052d3cc6331878e9df3182c3d283290e293b161d8813f2ad238e637283089c134a343474e038a461c4a650cca106322d026f9c025002a04aa6d0c7a50d2535c627485249a9f13bc8fe47bb83e61eea6a0c56f0ae21a92695c43509de36a25f8c23b293d2e463c487770d1e10a434a4b7781e612dc241c69f090529265248fbd09663eea524c4cb096a43ba43ccb2b1722043c616486f8f5a1a3a42ec5230b0d21660d992168faf1b8c280476b90f221ba3b3c7d702b91c9636a86cd0b6d1b6e1d9866b0f1d199694686948007000c70486648d4b178c1ff466588a622e4001417b82f64dda28ec38f2659069e9b7874280075ad40d3800308a64de227cc1eb077d069e0d38d4087f707b42c241a78f4e000a018cbd929662da2001c0311a82069c01880030ac6114c20b885d035b121c6da41a7adba00c622980310b06147400185651e1a36ca018cf0d2681000e1fd80310ace158c5bb803107f615942b185671be6000c0d38bf11a9e045c0d68df9231a51bc7018664835b1cd42b383fb0ac600c40018d4f022e069c5f885651be6128c0d686d90d4e4c320d6c0030ace158c22985d10b9a1724b6a8df70cf23bcc728946f1e6212b47a141a78ace158c6a785670ac613e46d083ad0222060425186b90ed606b40d38767025e19946fc837f0d4919962b385631492292c2b28df30ac21c9436d863d0f1e35c437983151c7113e608881810ace158c5248a4b0aca37cc251876b0ac206b40d38767076a13e46fc87250db6353c097831f1c0638e4379878e83230c7c0c844f98d721a941bf83791a550fee78683fa888b178ca2443fba68200c62298031036a0fec6a0852123690fee2228453082e11241fd83d500623c340e4856100065a1c25185630dc61e3c39686650862173451285b6888f485c1cd44458062070c0de80030d721dac0d681a70ece158c3c1877d088e141c2908b69261a4b6c5ec8dcb0d4a0dfc69c403189f2114cb6484f90062216427b844525bd216622996268d4b156c9b492d68ccb17448ca80190b6d13e6a4a8030892719a41fd844e806300c422985831a8100c622980312d911076b4386a90d4a071428240318062105c24940318006114c20e86a90f06545c3328669006216da249c0030b92124c27c96c11cf513e642588592d723a62249c0030b9a3a7a20ec78326c614142228ec48063158c7868a248007114c27c841d0b06000c22984f91df21074b6d87731e7a5b5c75285690926369a001c45309f23be420e96db0ee63cf4b6b800300623a942b491950026010c2c281b30a0e4994b628da69e7b3cf49d356db8ad2159c6d496d7883a3c3477c56c59e76130c727537782ee00ba249d6c5097e5b5a20ec5690ac636b477c84f90062158c22996db07b25b742498a251e3e5b7c1fd87290b6e10749bb56df9e3e1124227841d03861bac2db56dd8ace158c6de56db9df2105c229885d1df13b160dd81c31d8a151ab64c4170ff14d8e281850103861e0c2274f3d8366161277ccd4109f2114c45c44f99c1215942b184f91b852c56224844b0f06070c28444f989f25b242298f3d1c124d8c77c84a316294dd63928546a6c713e4b6492df88a6217279ec44908961df49b1485d8a7e15043be937489f315a42b18e091d4a3be427c885c8c8f05f432344f99c123be4b64800300623a94392853f0a8a06fc25185670ac6) (q (ReplayFast.packedGroup 6 0x400451353cd805a008c014801b279a252c05a80ab2ce20acc47e548387ae0f648498529214d4f367b0816703020cbc1ac927f11fa02b41da802d004600a42d6801b2ce2099c1ce82b52aa21924515527f83aa49fc1eb82b3057e03744cc8a2b0c9a424c859909d08de18448eb8a2718e71e4c639537585720a8c9a5c07913614bfe4e38a072c0255b41b9835b145e4c844f852eb86b20edc50392e98f520f0296ec5d728f93be63728ef8a567152c9e2527f806a3d82935c5c31175461e2e29482a29347ac1f15143876e450a895c77b0ee21c427fdc0850c2a59227ebc3d307b23f748aa8f819ff612d48b54c6d93d61f4c5284a6187520eac4d64a5d87ae0f649ba4a438a1659424f9c46507aa0f5cb8a497b8ab2075c3c9850d0a6a4d2c2bd45b58a4627da234c3d507ae1984234844880f327cc03c85b5140e07ac4bd8a038f520f124bdc97b03d6008c2d393d92432087413b88b092f707ac9ec8023019225ec14a85a72e0e08724ffd3db00f525ee0f5877513fe0f1450191dd05120f641eb864727b204dc0f58775078a0d64977830f0f0600b40118a4324320524a8b85210a164ae463c893712ce245c4bd8972948700b401192190e16545c0a44a0381920ecc011828f27b65c1c14949ff83d600a42d6839f04ce45241e249f38b6a01e4503880924860e1c01485ad1e5a099c415878901924c143d192ef03d60ecc01685a702fe07349ec90d093cf10b407645b580f2281c0f280c9005202a49eb970727b216d24ecc3851fad25fe3d493de92df0c0c10e496182720ea4975939a929b14449854933805a008c014801b2ce121c61eb83d913e2191c51147af87aa0f6409c813b13ce1f4c525418d8722491a03cc8fd140e063492281e727b21ebcb8983b30b62008c01485ad0b4e01e433187ad091e461c13387332d42468410e8303256501e605a97132e3621c4b3c84770b6200a42d6801b248e0e14636873300f121c64388960923f147c35d485183ce0e4c93547af83ce4f320c6ca072e3616c401485ad003602dc98d894b10a2247c3d7896f12fe27643998933129a3a540c686630f5a4ba431e82770b6a480a499c9d92e3227fc522898707a60f6493f893300ca3e024ecc0230b4e1e8c92492df07220f143be81b52d160a524bfca070052006c05b896f2e36247c4a5885107a60f5c4ec89f312fe27fc3298477086127feb4d8a6092ff00b41e9801b07b21eb432692ab13ee1bfcaca497b92f615344bf49f3940e00a400d80b71296214448f896f13b25c6c3d789f308ee427a4fbc02d07a6006c1ec862c93e7193451783910da61d7a4ecd71b0f5e4c6c1d985b10b5a0f4c1ec87350e66253474a818d0cc61eb432692ab237a46cc270496fae3e09dcb90418d83a627640c6896f057a27fa4ecd221110e23244bf82bd14b9247e014801b016e252c428931b0b6200b42d69247225609dc1c8972102fe1ccc03c897690a354f49b981d326365c6c3d78851148627cc4ec80bd123e28ec501491f8ac62324443889124424b741ac971f123e27dc0b48536a5bb4f4c49192dc94875c6c3d7937313f6290a7e8c66314a719349fe4a438ac628ec52189ea94770cac96f49fba5f62322428d37303a64c6c4fd89e714762984428818d0fbe20649f382c513a128ee01683d707b220241c895b913a2294c496810f06ca3f423d7c3d307ae114c218864d0f5e297422c8a368f5f115c22d8a3a80f3008c2cf85a7003615ac1e381ef0f5e01e43068c79043a434497f572187ae0f649c2853f037a1df48d0571f87ae0f649c2853f03621dc41e2569b8a9a296297fc30323c14ba63d6866326360ecc2d880230b5a169c996930d036206d40dc9385026a1cccb4d52dd93ee05949c24e29836a4b0a521c9d712ba24cc18a8139021e4bfa4a6c94d0aa61564529494d92ae152c4a94851929a255c2a5885112a525362a9855914a621469c281b127b11fc63f8855b0ab2290a3f8c94d0aaa255a35dc6e32a2d18b609584e2834f0db40b3871d074e1e4432c8459017a15a42ad818d25d2069c3ef862d1032214444b86bb067a4b7471485db0fe15c7637185212a2d20261eb83d910115c6e33683d507ae035422857198b62167c36c571787aa0f5c3308450a2a745a48a984b322dd5c563308448ae2705cc9c24a3187aa0f5c05d80bd146145f621685889fa70f541ec813902763f4a3b0c0d50ec13f5e8be92a49fa727843e98a3e946328c43b089b29fa33f447eb85291fa55c4619383c0ab9f0c9c3728309036648628b9c6912b9e1a3a878c5990b4a17fc7044ffd9ffa43c41729172ae1f46249c15435955a0ae46574bb186f22ec25e3cbb1178e50d2164c71d05910b861708fab05c63e4a170c2e105da4112b86d383288a0a5229cc78f0a7254b2b85c5cd16a15c2623396a2ae0f07ac90c485b90b61182b82d06b044e4022b81c2a5157954b6356849e869354b41a4924eae0331141538c18adff11b434856fd88e64c42b7dcb8b0dae30fa94ac1d70a9a4a52a24c5eb0dc65122b7cc05525713e667cc907c92c726044b182a912e15bde2e6870cadeb185c30c878eade725c447282a712c5567e913959e984b309454782a7182933f667e83c4ade3198cb6d4c67ade2319ab74d6e9057a0aec5384c679a5a319c56656f1ade22b0c15e8c24ade30aec15f8a8eaddf) (ReplayFast.packedGroup 6 0x6cb388a19144e58b405492f3129627c48ba835f145e4844995854d106d0f0e00d802300f60f0a42cc277273d20763f18253055a25da3f1c2530dca1f8c515930f1369202e2378a268fc728ac011801b13321f8c03b84730fcf182c97e47e38c16092229ac7a907820e0c29a4253940e1ea403c8253253621640ad425384a6182c51542538492281c011801b04a64f6c03b47df8c9a09fa3dfc23b0c1915ee36e8a40825b04b449242db8f4a182c387412d825a0c3caaf82db140d14d62d8802d05af0b5cae7412d8046167c2d3801b00ee04b429a929b12ee0c8c18d8a070af6191e3068c788af70c3c3d292170366056c4ef4535825a01e4191831f12cd04b6096830f0b6200b429a80790632277c104857a8a6b14d44d8812d0b6200b416b86472b9e57fa39ec83f28a9191e09685b1005a0b5c47795cf063e281a2dac16b02ce26ca2bdc2d70f6114d643d89de878711cca9f412d825a0b6e18f89c6825b0c3c50387a9025a0f020adc6e5061504b61878a070f520f0c03c8383025a250449d8321126e24f49ed829d11c504b61ec83d70c8e0f5403c8a07061e292c3d483c3025a0e0c29a87d313160d640e882db021e557c2bd816902b620744de8915075602ec3df87df030d15ee4db8909053a26820adc10f03a2157c0b4855327361f8c3ef92210fb6221c2bd815b0f5e16d47e9415b8abe056c40580630a62148c39e890314621efa2bdc7930af50b6e1ec83d70c8e0f543e98a0714961ea403c89d7139a26ac4e5813b242e0b6c2af81ef03d6274447787930176320a29ac3590a6a1f9c43dc315138d1f9e0e88a6113d627844f289bf135a154c48f856502d20c844f1939b12d604ec3ef93db0f7e02ec479453592820c544a143c3870a0f0a096c02d0946006c096830f1496281c1ec83d70c8e16c42cf83d50db229243e98535022e1f9c4ae895312a21b0423d8ff48fcf00b4251801b025a16c42cf86d907b24dec52c8f3314a114d64eb8941139a272c0e881690a6a25ec43d89d10fce492c1ac92d6949316c41878a4b0946167c36c802d003604b403c802307a6169c1ec82d5043e3ebc52b831505e2250452481111f71295e2d8802d061e292c251859f0db2006c09689eb128626fc36081111f55292e5258a068ecf15943b34a31817228c2525c3872d5d1d9e08887668e7b0e941d5873c835f0eac0d74a47943e11ec4384a458ef61d6a520c47b2a6d28fe1ea83d707b23f947f484351fc527ce0ee950692af23f422b845b143224364f98a2a906f202422984552b82295a405c957106e24340b4880b0f7d28de0e881d911c527de1c28614937303249b449b5853626c24d9ca232e26252a4c5c5670aca291a493c3a507564d2a405c0bd0176202a40ec3d507b204ec09c8c6c8fff0f541ec89ad0fa626d20d7c65b035d157e28586bb0abd18b6ac4881c8abf142c2af87ff14964fac285802d07a6006c1ec862d0abe1ffc4a885ad0b4e167c2d88927005a0f4c00d83d9147e04b408891771fbe12947ed47ff8a16262c4fb87fe9317142c9f58a26923b0f541eb845308aa22a6aec8a1890d707543cc95ee906f0e941d580791371202e51b971b13711ffe492850f14391ff622a86590ffd1fc61bc939b26924ee23dec7a92549157e50f85111249138e372871087df043c4a542db874a0eac03c89aa83ef07043c741f583ee0b6c1f781f507a60f644e486bb09c61b4c4e5810913ae27dc48e971329ca273495989d087df0b6c01683d300360f6427089c902623f5a16dc08507a60f5c1ec90752126429c16d906706f60df42af90ae85b707dc82981f507b2429c1eb90931d1e0f4c83a808504d6167c01485ad1d1642bca41945907de219495384e1109a42cca23875520521bcc37e865520164e7c79841f7810a09ac01485ad07a60f5c1ec89c705b6419c83a9093214e07d407a86a3215e520ca2c886b10ca4a9c405884d2166511c814900b04ce01e4197831103ed1ec637283068e7b01e44d9461582e20d3a242d1432245104e2b3856509090fbe1eb83d9148220249c297130a7e29140d887710b0e1fc21e4d5c313150ce63d4923c86632ec45e342538046006c03d4085805216b41eb83d92126429c04290290662021481482530672419c1eb909307a641d413d90b30b8618441f091d7106e1cf445490b50c6a553c38092eb20a50ce61e99075005a006c01b8fa3067202d4095433987b2429c1eb9093005216b4198c2670c8e40044d04253810a40a401680230052006c13b967083eb0f4c1ec83ee810b0f5484283d9214e0f5c84983d320ea16c401683c903ea021430a84130ffa094c19782d7207a0cc483387bd06720fbe93d90ae867303d41ef8833107e21843d8833907de508a3dec3d320ea00b400d803723e63e8a209c3d72126185404283d9214e1ef420990018a5242ba298c3d320ea14c403c89b1140e00b4011802900364004b388299053a25dc9ed88fca00314c4503802d003640041c789c7129624940959546a00340042988a0700f226c49ba82ab12ee28ac79ec32b261914c61da85311e7a266483392ff0a623cf44cc9001815a23f279ec3d507ae0acc15a88fd14565ad42398a191e7a02ac1ba894a8a634f34438835907ae0f648008999015a02d47b09093214e23f44a5853124fd400615982b511fa28ac05593f71296)))) (q (q (ReplayFast.packedGroup 6 0x293446e81fd051e06f49ff877d06ae27d49c18a33034a009c00c80b704d6069c52782bf24922832407c7832b89202e3ba885c901331e412189748fff260c83647eb83f61f6613f862916711ebe0fe81fb07164a3a3b4c51f274d1d9e0fe81fb07121852377c39103f65b5235dc1fb0d17194c13f415983b201940ac42f98ed20be20aec17d02b9022600d83b1028e1bbcaf18bb301125782341c019004201da2dac32b00f916c62f2823b24f116b627b935c8b4f0d4c1a7859f8c464eb22afc22d201d14d628f806e858309bc1604531a8ee039c8e58051009e477a293c6830d165a1a25fc5bf009a34742fb8455111e47ac1f044759b962f642a98dc287af00dc1eb44699a92116c56443ef8f061dd438643d98dc217c21ebce5f07c50f566d98d791b7236c49e88d6487a73f7446a8a431f010f2600d872b0e5e5a9a1e1c4bf0952453a129c4bb097212948a8424d8aa2156c2ab8dfc82bb07f40fd873106ad04b647888f911da244c47a9403120902164618a8c80f701ec1b9837117dd01ee6a68379176d01e657c96e715ba2a62016d6e92dd500a610595d68047006c36686d527f5006e4e38925003600a403d802300f2281c0ae8797005a04e409d829f0ffd00b6014802d27b60932016c1dd0abe04b40429507022e042498587af2536036403187a90b6200b41e983d52e0e4bbc16a870b0e0640e47cc840718f201248da415d82ba289a011c029056a01ea00dc15d010a00a4135807b025a157c29886bb00c60f5c00d879906de0f0c981401b84a6157c298801b00460f221ebc2530abe14c40ae8085003600a40968023125a24a41e4c9ff140d094e014824d80f60a7c15b82b500f223aa0aec24d0a4622acb8e847502b909363d3855f0046006c29892a900ed02162af80230036114c1268531010a0fec03b424d88a601ec096855f07aa0f5c12680850f4e5c742918a1f124e249447e8a1d027611640ec8a191e1a112c9718a2301721d9c4a54085944e021403d424d88a60934129845307aa0f5c454425380f61154513424d8f4e5962042c91d12ad00a6126808500510936126855f00f604b41ea83d707b21f4cb8e891f162a277c50e8a19144e249409c879708aa094a042c24d0abe04b41eb83d90a4e14fc9c2971310121dc40d8858910e2252c5178a27124a0d94ade40298052157c042807b025a0f242918a271332287c492879712ae02d409d83ef13e50f262af8469010900a601680230052006c0569670849b157c042824d0a465c741e48475ae2611a600d802d026204b41e983d9143e249450e8a23022e11ec7e38fdb1fe61c0c2628ff4879311c40aec5231296006c01681312e3a04b42af83d9143e249450e813b146e043c799815d144621c43ec88090b6a0d9491092d7145d09361268a2684a7045c4f9424d92660f241268079140e4f6c94d8252879311a4229807b08ea01e450387a906564f7c29a83c9055626c223ac07b0ce204b42af867b12220afc1b9837106b62454471932111ed11a64bb937511f90f2603d87970abe237c47992cd11c5094e9ed87a9025a157c19c96691e5a20741ac8937130e56f448b424d88a604b42af867b015a02ac1e441f58656182c120407b924a28ac40582530046169c10f807b0c16006c0fa8a0706564f6c2cf41f5921a2864515880b136211a4126825313be04e44e381f50abe076c23a8a2f06e61e549dc880f293220b44a58117111a02a450e88fd0a465724513447583b6243450c856904a6277c09c8a2b101626c423489c70b6200b416a85ad12964eac23a835b13e111a605c80c32e2e2862126c24d144e158c014802d0046006cb3889c704a6277c2d882d5027207742348a2f0b5a252c9d5847506c627c22d6c927025a157c087936b02ca05a452e8a2288eb271c12989df124e16c401682d507b24eac8c689f1144605ac3f5920888d309345138029005a008c00d96711016271c03d812d0abe0df44da95bd140e51e44a5424d901600a42d68265005a008c00d96711362271c12989df145616c416a81f52e3a11a42918a1f124a28640988a1d022e11d451f847b148e288c19782c5049a0d8c4049713073e436a23ac01b04a6008c2d3880b043e01ec515860b08ea586a405c07b1456271c096855f005a008c014801b00f25aa422988372ce224a4405483794563f4403d47e38f4a4aaa323c4732cbd167e03b824683eb094c2d8802d05aa157c0fa80850a6201ec09680230036439c195823700ee281c14d89b1253228aa03dc023003601ec1298977106e1f8c01185a7043a167c323481d8f5220723f1c8fd0f4a008c2d3821d253220743f18a06903b157c011801b25de01ec40e8530906f4dd44bb481d8e1631e240bc81727b91f8e15089b084a7157c12983270652281c3f180630a621c2c3848a2b12ee0f5440e924d00c64be463c929b257a198c229812d0abe271c5138929106d1f8e12983290036008c03d825306520c9c50383d507b21f4c096855f0a621c0c385870912ee31e417e929b0fc6148c5138a2b124a287c3cd8663027657a434a47e3805a0f4c00d83d902623d3445389c88f5f23f40328976878704b42af813b0f5e24a44ce425394561f8c12983c312ee0ae447e481d91fa25dc032892487871f8c129881d07aa49341e1815b2536198c97c8837825a157c01680230052) (ReplayFast.packedGroup 6 0x7f40fd8165251e264440e901c89e704b421c8991054e23a221cc6bb02c90da60fe81fb02ca4a3c1b484f3087227b2279c1fd03f60594947812d0a3a0a7447a436983f613cc1b4901c8a3b490c0b244f389e604b428e829f12b1147609693430536251a279c26b093f009c00c80b688730a6c096416b825a0a6c14e88f882cb05940fc900902ca07ec80e82830259059621c816504d605ac0fe81fb06ee0e044078615128d10e60b2812d02d60a6c50a43ed8aa64e6a142c7190e361c74911420186b60c4428e416582ca08044d4898906e60cba100c1650056006410089d5016a256c1b8812b1262043c1424201816a0804197c1fb05e704b40fc901d05064022142c12d03f207ec7db82831f5908061b98379127d0596100816b03fa07ec50a899105e60cbc4f6815d069e0fb43b38a0f02ca276c2b2843902d6251c096802b03f200644e18921025607440878961050a3eb221cc553016a251a1b0c1fd03f20cca197c16b03fa07e419789db06670ca43d8432f82d60bd416289c285eb04b40fe81f903f6436c14190c485e705ac4c882f302d6264450a8767128e0dfc4e1420182d604b410094de85e702d4a714201840202d44a44201840205ac51682f3052e0bd40b3833313d90bd60b582010302538c51682f3052e00ac00c832f103e232c19989ed14221c749f387930ab21d0c17a82e513850cce09681fb0f2a0754150827f12da25f43149288865f1f940b582010302538c51682f3065e4f4c508432f8fca04b415093d312f90bd60958f9685e728b40b5820105e60bd450282a102590bd6096828112c50bce0b5818129c61eac0b582f320d2156c505846f0b110bce0b5812d05020a8497c96f2840308044c2812d02d60a8450a420183fa07ec1a7817102d60804179894706e624fa179c16b03fa07ec1a7817104020bcc1bc8991025a0a8c05688f885e725c41bc8934840305ac096832f05e6080417a895e865f0fb409689db054225a217ac1fd03f60d3c0b8815d12e225e449a879503aa1faa179c1f920110a5ea6f812c82d704b40fe802b03f207ec00c816b015a0cbc17982f512be26a4100829713ee24e4199898906fe043c0958fac852f05ac05682f5025a0bcc197895f040207f40fc898f052e262416290c485e705ac9a180ad05e607f40fc836085eb0bd4197816b268602b409689810532269a1f6c1fd03f207ec1a8834f0ef61f12197d3db02d50bd614f812c85e704b44f4829f131905ae0b581a786564ba20b5c3a505e60fb40b58913057a298a0b5c3ed2cf60e941799247065e10e4487816b14aa05744fe81fd125e274c032832106ce3dbc17a82c513d105ae0f0812d0176158c0fe81f9034e24bc4e98065064205ac7b587b1040227a20b5c9d3125e04b41d581fd005600643808327114e27a4084812b02721fa43b3816b13f910e61f682a502590fb61d282f3025a23941558980874b53740964361864e1ec2199c5b30b4216bc2d48918865f297c19789cf03fa07ec1b3837f13f227dc4aa432f92160cbc010801900ea3d6a197c97d00ca24aa17ac3271ee10bce0fd87de825b26bc0fc81fb116204b214bc297131227041b589d4852f0a5c1b3837d131d0a5e4d483631401069e0fc8c78825b26bc14b81a7025a21ec23b412d935e0bd409681a5106e0ccc22b887b121d04b617a8871135e0cbc0fe81f903f606949ff9203051e23943c186570efa243c05c81bd036a070c279835727b21e5c47c812d056a23a2096c8f903c623d4478856306c20bcc1f6891311da04b418886770cf6152c2aa850b07490fb60f183a9072a23b44708311058a059c9cc8677102a142c2ab854d120a0e9648093a7120d0bce1d481fd03f207ec87490df05e6433a1b0c0b510b90cbe19782f510e226bc0fe81f903f64ffc901828f0eea1df40de81b506ae0d844c0896d12e20f144b2849f27be0e4449a86d713090d864d7832f140a07ec0fc828f066b06d49ec432f85ea26bc19a82bf065e0ed40fd833310f60e941ac836110161a2c53143a5817a07840fc81fb27fe0a3c3c186570efa06f40e184f313d20e9418c892e874b1e6c1d284810cee19ec416850b104610ec21c83ed0812141c2a28a4d14aa1b7409e852c866b26bc15f81fd03f207ec9ff9203051e1df497689fc86670a5c0fc81fb240628e217ac1a7135e21c44be887b14b607e40fd81a5051e242c0da82bf27b22842179c333066a0bcc17a925490f707e40fd920290e326bc0fc81fb240626bc14b81a510e221ec41b890f08ae28e243dc5a10b5208840fc860d29d921c64d781a5034e296c15e890a906f069c4d7829710e220dc4854871834e26bc14b845b08b228d242ec8f911ea0d7c470483788aa23fa40ec81d12720d7c4c7481d86ba0dd44a2480f932228541b589ec9017269c509835d13f916262918582852f03543368296834f26bc0fc81fb034a4ffc90181a700421dd40fc8019253e01dc40485a103f216a4306870b047d069e4d793ff03f607e414781b50eea069c2118588834f26bc0d288fb135e4ffc3ba81fb03f20a3c0da877d037a161c28585450f0613cc40581fd06ae069c4a489dd0dba288450d89ef148215443b5c76b119d127e15b8082834f26bc9ff81f9270607ec14781b510161df40de8021038616cc0158545093e203c51e894f03a626bc0fc81fb2406)) (q (ReplayFast.packedGroup 6 0xbd613b819d00fd0a1601b83de8407090403e41f581e612d41e8416b8dce0504281402787ba20e441a889b0f6e468a00cc0190f4a009c33081f50d2605ac00c864d074907d600c8465004d05ae00c81f90c161a0a08cc12d03f20464141900682bb1b8c388411983f6406a05dc16907d9006617a8021003202ec03a85a103f216a43068c7912e904360e895ae8177008400c832b00ee572a013c02711f602ec0868453269a2812086ca1708ae289205dc32f11f5009e0968027055602ea061c2032336511a05dc0c3004e05940968913021a23e41c880ba821b04b415480268187009c086812d01860aa409688f90232238414f88e9093e23b436b88f482330594096838f0175043601386710186242c17a812d03de4f6415288e4818704b4155802681770a7c4744027804e28a41b0848101860464512812d02ca05ac19780bb07060434151896c821b07e40fa40bb83c2158c09680bb02ca0d641d588db141227b432d815d0f5e283c50a898302d215344648793050a0434948416b82ca04b44a28383054e251a08cc0c302d604b408c82a7132105ae0618027025a05ac14e89a282d70d8409680c3090205ac14e893882d704b40b5829d131e05744cf416b83c2158c09680bb02ca0d641d581690a9a04644c7899b11b20e1c32d89a9131223243c992910e36043642993f3110a104494a8611112e1afc0864119853a04b2061c48106c2009c0b28359025a0eac47088ff11ae242c47a81d70ad2030c32d815d120e05a42a6849f11d205ac1c3891311da23243c992910e36214c9f9888508224a54318862b112e043635e88dd0816046408685db0f75127e0ae89070a9a05a40b2835907061ebc47c891311da1e6c33b93f305d64a52240c3611452009c09681f911f60a8c153849f090225f40fa8a10893f07e44a381f51269120609688fb0546120451481f9093e1bbc47886d703ea2612478d32513a9127e47d812d054e2812240c361093d0da6305824286c328a4013802103f200641b48361130e182cb0d436182d60594096890b11f223a41508389072a239447a891311da1c74240836111e112060b28359025a0c44162957f09010da6514816503f20e3c0fa83a4804f04b4013890f05ea0a8c1e3832b1301009e4bc83691316009c00c87e7016d262e096828102ca0e941c889872de60a8447c436992f20da23f3c46f0fcd261e096828105465bca1b4c3691389260e09682a713850da62d085b306d21b64291897b8f5611bc2c146838d06090a1b4c1fd06d211bc0c7497996a628a24bbc5c90db125c62e3865492d72cec59e8b3f0a1e336a4b4c05d278d259e3cb92d4812b0254312826492cb41bc172903492c7034c01740af876a561c15980c915290276057809d11ed2586aad844d2d4510460b481d70821257622c943692b7012406e87c90fa11b9e280938d0dce0b521fad48107e9256602180fd09aa04c23dfc5e503f2172437d91bd2d0e1dae31185b68bfb17943df45fb8bfa16342fd42c780660b1a2f3c5e7182d15ee3b5857a8037006c67d495780362d424aac01b2e15254e00d913092a3006cb77494f803643c24a6c01b270d252e00d93789293006c560494380363ef2392c01b0e491ca600d872888bb006c22e4941803638220bdc01b02f5199600d8664927f006cb3e48278036209a49ec01b244905be00d816e8c0f006c303493b8036598249bc01b254524ce00d96829263006c980492f80365a9a052c01b014924b600d95e69257006c6b04927803653da492c01b2bc1248600d8f1e923f006ca5f491d803652e248cc01b26c9031600d80c4922f006c9fd49158036482a488c01b24ad243600d912e8133006c04c490980364a32482c01b236d230600d88c09207006c91c49018036487a47ec01b231d23de00d919091e7006c8c0402f803600ba2dbc01b0b6d23be28994fe91d71b9428f954885f320a4412881310320be2471c13b0f36253246fc01b237a188c39248dd83fa07e484448d5ac723d52467c77d0d2907de0df81f6919707f40fc96e28e8f16743a348c383ae31ca1e1c4bb078500a6038802886630ed4198441d8ade107235dd1dd0d7518de36f86368b131e9c2c4448b8a3e122a454c7a92e21223e331936890f71eb48fc48718dbe312a42cc08b10b1000e0018e4490bb000c77248378006387a40fc0031e4120760018f1c902b000c756480f80063b0a405c0031d011fae0018f228fd3000c78147df80063c523e2c0031ded1d9e0018f188e8b006c140812d25390db61b68744892316cc24847478b4a4e823a1c5532b2106460ed81908d77187c5df465784d6355231bc5a5292d16be1bf95bc87cf09ac1f3452d83a2562a28ec7930e8d13ce13b955487530ea440a44c38c6e476a179c4c32ab105960fd816505e50bd609682f5054e0aac50942f5abfa04b20b2c2f50156059221cc0cb0ff1059617a8165248a10e4279835b138913ce21c81fd03f60594947812d054e23d221cc2f503fa07ec0b2928f13da270c1b180b513210da6015801902550cbe153812c85eb0bd40b286531f120bd61b482f504da0cba17ac12d03fa07ec0b2928f131e10e447492431322537c40e82f506c226341628c8a887304b40fc80d9054e0aaca6e899103ea269a1b4c165025a0da43d19243078210e419594dc86d30da427980ad06d2) (q (ReplayFast.packedGroup 6 0x15b439d8dff0efe1ddc3ab8ea10cea1cec5fd4113839615ac0dc857101da500471040c1a38e00dc09040a996de078c1d380671d364a14060840901521ddc2b5856f0f0a15b438a838f061e133c031850308f60cac194964f0b4204bc5868e35156e044c0878beb17ce14440b088e3097e3bb2281c1e3074e019c1138e9a899f0e9c0f180671d36127c204838f074e3a6c94280c1015215ac2b785a1025e38d40878beb17ce1444776947d1c490e9e2b6856b081202a43bb81b9074e485cb27838f0b420c7c73343a78e02078a0e0ce9b093e019a060c0c1038e2dbc0dc84cf0a0616840f181cb03820e9c7128e4b02a21c0476743a78e020e9c71d81571c190e9e0a981551c2d030621584cf1c6a2dbc2d08409074e02a43c496db01823c6c297838e8183140c2d0840902a63884060838e8b4310240548b108a5f15ac2b8810f17722fac22a8bde81831024054856b0aea03040878bea8a07504c0f1447b881202a42b5856d08f50e961d28dd0899f517c0f1449f845a384a23dcb8d18ca1534631440983c611ec2e8840909623b3223dd46d0813078c68d80a908123ba4263812f1c9110dea3f94d88813078c68d85d108125054724440983c6346c26794b083c71ddc3bf83a70eae109c0f143a781520e9c20491ce874f15ac2b6824d074e15242a78bf8874f15b42b5824d17ea15545f941e3815215ac2b683a703c610dc23d824d0aae19246fd447b8ada2f5a21bc5490a9e15445fc864917ed078e1d3856b0ada078c2a885571b85078e1d381e3015215ac21b845517b110de2b5856d0ae22f8c2a48be083c7127c21b8d1308f613240f1447b9ca63c9c263847a893f12bc2568f2708f710a477a44379e6a3c5c26284291dd10e9e054856b037215b420491cf0ca6192473e83a717da2e7c15a964f05624f645c643a78efe1ddc0548409239e1d6c32486530ad615bc2b6857128c615346688de31b9e176c6f48797056a593c1c38d83074e059c23d843724fa2dc223dc56d0f120adc93b829f15ea07fcb5c8d0e881302a42b5856d08122fa45f544098ad615b42ac85531bcd0e3e054856b0ada35246a3854d176d02a62048e7d071e1ddc3bf84270eae108c23d80ab1d423a0c753873b0d0602a21c7c409071e346c24f84b1098e3c1c2128ee8893f102424f84271cf9127e24f80a908120e3c73e8ea1084610947418e710aea00dc2e18e8f07c61bfc38188351d36019c73384bd8f6e4a1445e40a9815602a42d0856b0a05127e20487351782527473e4409871e02ac05880a90b4215b42b8860f0c6210242978dcf15ea12f422b87351d062f04159842b085a36647388ea109e600dc2e183e31ff63972204c6310c1e02ac3bf87770ada15c4204849f1a8e34fc564854b08ae35347398e82881318c43078409015602a42d0856d0ae23a9c2808dcf15ea12f422b873b1d0610b475046318c1e15ac2b68d491bce14a424f8e888c1f0e3c2588f4708f70e3c23d8f3e8a5f102468d85008a072bdc6f783930566366a25ec56d15ea37ac1c982b31b310e3e2818e3483c70e3c0f1447b8a060e3c26484b1098e3cd42978ef4871f394c25784c51c9214bc71f41e38976392a054c50303c60e3c2a780a90b421e243bf87770ad602c405580b51566338c23d8393196a0afc67086490eae346c72484bd098e3ca4774842b23325b6a281c19f0b410e3e054856b0ada02d466e40a983c616842b685550a92140c30780a90c62337c1c78da28c630e541c98cb28c1f15bc2b68df5072a3362281cd53072a323a054c1e30a92168405483950ada3302054c1e30a1a15242aa85a106b215b466f80a90cf60c7c5be40a981521a0a0f1c1e30ada36ca0f1c60f03c602d466b41e38ad61684307863106b2072c2b7838d072a0e4c6468ca9199e32c438f81e30f36140c64d80ab15620afc1538cd518fa0ae44478c0a8c63334c1ca8dee8c1f152ca3145a18ada02d431885a10c1e1af466b854b19a11af62aa854919bd183e0e081b9034202c431886bf0b42183c35e85550a921ddc0dc856d1aa60dbc1e28da28d7b07040dc81a1016218c435f85a10c1e1ddc35e854b1a9a0dbc1e28d9e8d7b15b46f5837d1a8d183e6898edb1db210ac211842d1daa3b5c76f84ad0a524a9c307934f1d7d168635f80b50ad615b436e847b0d7a3b6421584231daa168476b447b8ad615bc2b68cdb19ba11ec66946bd8c621b7435e856b06fa1b9c2a78d488dcf15ac2b68d508dbb06e40e081a11a263a2235fc631037207040d08d13016a02ac2b586830d7e3b6c37786e719a61b746f746ef8ad615b466e8dfd06fa3542373c56b0a9e372a35fc63101561a0c2b586bf1b691b761be8d488d7f1a0c35e856b0ada15c42a794c68d7b15ac2b7856d1bf237f423d8dee8d0715c434185490a96375422b8afa8d0715b42b8865b08ae377232dcaf50aaa2c02318c0ab0efe1ddc2b585710eba10b4324862ba8023a0a2edc56d0ae248bc6e745a18a5212b46f345038dba0c4416296210771140673e85291d11127e2b7856d1a263a44b3b91fc890304ec4f9441189d6365c270440b8b7a3a9a1f6c6e10dbe1e0c05293fc87bf18ec32285b687a318fc1d5c64f12650e9622b84591bd90d860ee810f0ab24e749cd432f8f06142c19785010c0a36b45b08a170a2624242448da6865f36b46d4851116c1) (ReplayFast.packedGroup 6 0x4c9be402780ce03c40168e131ce2078c01680272945019e03380370239019e01680c100ce009c733802d1d3616fc05484a307c612f441a411d9c6a00b401380a90eee1e14a38870e81e3009c0168e9b250a02a43bb87850182019c116871528fa136473840c1805a009c5bd402d805a02a406084cd1d1203c408e811f005a02a406084d90eee1dfc31487570ada14a46e3411f8182109473e411d9d4210bc06040f1818203c439d842f1d4103c60608425085600b405484d91a8215ac2b685711e023c9c7898529086a531c6ed80ab0ab2502a060ce710182047c01d936f018203c408f811d02c2171401d80270152128c0e387850616048436286c311420b7c39a8ea11cc2171c07d948f05aa02d42d586550c16052e055807c8243171405484a31f690476016811d0151047e01680a901821374753811f02c2384c01a90b6823f047c07882df05d2030473091f71cd5047e01680a90182047626e8ea681e3009c73340c1804e02a40dc84e91d2239c40788e350596047471a8ea7038e009c3c28e91061216c401680a9094615bc2b685c5238e20e444d80c101de128434c86c4818302a425191c71072226c41e87d50b8a00dc2858789039615ac2b0856d0ae20304091814b029e060c0c286c50d920a5434e869b0e6e1cec4618b391a2206bc6ed40f19ce2009c05481b909d23a4420480f11c76394c71b86a105be42da078ce91004e03c408eced31d7a171408e40f19d2203c417582dd1d8d03c674880a9094615ac2b7856d024203bc07884a11c2a3b1c34c81510b8a471c08f88390302226c45a8b128243048405484a31c2a3b1c0a880c0824302a425181210d42102a090c0a9094638bc0a881210509102e2e291c728ea20e2204c409006e00d470644099c7e00cc70d41b98dfe00b601684090c16009c3bb81b9242e399c3c28027038e0c2c7d84409805a072c3c482950eee06e4013921701521e149f784bf07b702ac56a402d804e02a42b587850ae20f6c11d802d0c1611dc9f780ab097d0f6e01380a90f0a4fbc3bb81b9004e485c2b5856d2baa399c089c11306420c745ac4113964a0c7c622402d804e06e40fc80a90f12072c3bb856b0f0a15c490b80ed07b61a4c08994011d963c6c0ab952515aa00b4011871087b7072c0dc80ed0eee009c90b85e503f20f6c01380a90eee1e1443643db87be2544a9240bf807604aa035c5e50c19009e01380bf1ce201ac747856b081210ac74140bf893e009c03580a909460f6c20886991d4e17141ee883911361b1c39f84cf1cd5009e01381ff0816108403580a91ce202fc272847908f502fe0358e8f004e07fc93b9215017d10861ed8421093e3a9c2678e911cc20b8c73544cf8152128c1ed806b093e10442ce8ea70b8a0f7441c889b0b561a6426786c311421cd4750827d0ca9133e05484a3004e0f6c035849f09d610447478ea70b8a0f7441a87b71072226c34c81cb0ad606e433884cf1d362284a448ea11c261a240768e8301ba15d457544cfa50a17d224fc02703fe102a210c06b004e07fc05484e108171c0403343a7a3ce107a035c02700d6089e11b81c180a64ae2035c0270e1601ac05487890efe1ddc2b5856d0ae207042668425085610bc3468757097e02aca008f271e2e3c14a178f24838339c4709870b1d364a14119947c823b02a425183dd1072226c41e87d505ca1a8442a86c703021cd425f406b83fe1bfc0334027804e1c0c72c806b19e639dc2ee80270152128c747811d1ce20e9c74d85bf07ba20cc3d98d4f1d12528471a8037044e4d6208ec06b19e639dc013925b017f3a24277856b0ade15b46dd8dbd0a0215d42108e8280d7396401380a9094615ac2b68e13008e02fc747840b1ce2137c92d8e351d1203cc01981530da61c0458981c1030201ac3e7811c8817384c72c802708164a1424f947c88171c0474d43a78e02009a05fc703004f009c20583a7017e02a438584e101fa00fc055812a897f15ac2b684750a3215342a58bdc817f02fc2b5857108ee18aa05fc0270c1602fc1d381cb0f120a5432681b915460fdc99644838906323a1d3c40b004e0e9c05444839922152c64a447b8ada15bc8fe8d0d1d11102e21780be881315d469c438fad5a003c24140bf817e1ddc3bf8757004e02a42b7856d1d4e39647508e350b820e3c0f9873b081211ec73e840b079e1fbc41d8d411cee12fc738921509b63a242808e8f09de37d225fc0a909460f7223dcea71d421cec1c785c12392397423d8e851ced11ee20481f3079a177413791e4817f3a9c72c8ea10b8207cc2048161017e39f47428e77079a17743f7883b238e109473840bf9d4e05840f98ea1081602fa0b0c69f0d420584744440b8ade15c42ea85dd07fe39da05fc3cf08123a9c2e087ef112621a445b80bf11a63a2474882ca881318443098e7d239239721d3c70b09d50e3e34c869f1b2e3a220f1c1e31d4d05867488e60804f009c3c48777287d009e72c8e9b044e072c3c482951d4e078c20580a9094605842168e711d421cec013416182c24ec42138e83044e072c2b581b90ae2500433e80ed19e60e3c14180071ce10e3e2b88eb729363ad20b0c56b0ae23a0ca00867d0156058475041e39d362e442158e83085610bc21281cb0ad606e42b894010cfa03b40558cf302c23c44a4d8efe82c31ddc3bf87570ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x554442f88691ffa09bc815424f88ae330a0f9c425079e0cbc5f8940f29f6412c8269007085e10d40f985dd20aa0e3c285824e871f128c82c905520a60e3c2669050865f2fc4212832f079f10ac827432fa81e128ca7d803d065e443c88090c9221a4664269910b108a4422197d4fb281e412c82a832f09b2416a197c43520a6093e22983ce809b53eca07803d065e08f411d804d09de10ac2ba8425049e3f0c7e58fcd23320fd2127c4db09be13548929105223e443c12791288aeb3f1426f911889df0134197823b047a503c25194fb09de10942ba842b1f8a432c88184d503e617748899111071e10bc88b45758856441a277c04d065e08f42778425209913be026832f047a53eca07904b1f2a136c26a905320aa093c82843cf8aea0f3a1fac4531f923f042ba8435079f36b41fd85828583026c479424f886a114c3dd404da81e0b0426a84df09b6128ca7d804d085e10ac21290972132424c8479091212a41fc27785750d3e21d4450404da81e0b0426a84df09b60cbc11d84a329f610ac026908d217642b446e90b4809b10ac21783cf049e427c84390a9202242e421a869f03e601342ee86110b820fd2127c42b085e22dc8459081210619e430885c10e761a7c450824f0c6522de215842f116e42ac84d8679086a182c6d748b7916e42cc80781f30bba0e3a45bc69f0a5213bc23e886310c2210445b88a1235a510c80a48dda14a10d43dd42c188560b0246dc4bf00ed1eee69585750f7636b22c1c3c70b0a160c0da87750f560a5456a42c1a81e0b0419786cf1f3d23662c4940085833e7c197823b047a53eca07803d0582466426983fb084a23640dd85411f463e947cd8fa11f3a15d421a85291bb5236630593db02b654a4b148855063e264a160cfab085e0b0246bc0ff03951fbe072809b01be02b4038823b281e172c01e81fb287a23cc3f794d1124e072c07f88d72d72124448848d7a87a4eb4ad988d685830364197823b0442503c25194fb1f4a3ea47cd8f8f1c6219e40f9804d0bba0b047c881fb01be026c21280e511e63e74280838f1f41235e311828490eb21d428a48458aea13bc6a7884510ee1452463c72503711b3e2c4860b28010cbe03e93bf015600b4a0794fb08564efc0108053009e2304056842f11ae0fec46c87070dee1c042e5801d11a6039421280ab118e0cbc2ef8c81037e0eb425f432f8e02139438385ff0d2602a448486cf0106535c246955110d20cbc42f9039086a3f9a46cd55f190217fc3d2869301521e0c392871091af10bc05693bf0856013c02988c111ae1c1438592ef2c7d235e382870b25de1a4cac380828153197405448d3a75e0994ab385a31b42183229ac535281d231e215807d1f3e4efc055802c9187247c34948c1826a177c14a48bd98a6315c2888b2487d70fec03e43618d4247920a5c14b29f64efc028806f00fa0d84215909c86c34efc029842b29f6018c1f58dc116ca36f45ea8c53119215644448887117a1f6c9108d8d2abe0c3c1b08d3487d7230428883eb16d923066e583eba10213bc84d83eb214a427c39d91ac917b19dc111900c916b2af456c82a11529225e28c82d48a7b188420f41bf837e4efc028804f29f6503c03784e5038e14f40fb4895a146427c3a0906291272a5422b8c4e8187170439d80c2911f1ca42a2486daaae55122cbc3af079207321c7c5c10c220f3c294869f112a165c42687b9071d21a66458c27053233b242fc57508e9215669d8d3108aa34e2429c5590a962f5a3f7c09b09ca140401747ed875e1e043ab839c8f9f1984ae847bf82a208bc91547bb8b0a160c0d993f88f5f109cb5a478f8f4a182c955478986524d7a286c1e50a191e164b28f9688bb1174ad4477f8a26045c18f879b06e2239a16dc32b0c160b6c8f686e10dbe0f7c9fe477784b605e498c91a08ed7171cb2e473980b6015c0e54737820e1ad43fa41f58d3e07d22fac5bf0bae50ac15885f4840f08cc2ec8206826704cc38fc19303951c6e01d81e28ddf1bbc38d8ff5098a3f6a38dc4ad095e3f82377d62b1ffd0c0e1d6830306021a5c373c09103951b7637294388db7171c46096668d930eb4ae785610a321daa363c6c70d92055c0a98f948d933d640aa8f4a8d8f58cc7b04027804e25a2362c027258d1b0e01387be8bcf009c2f34531804e14c2293c0270a4d1afe01388de8d7b009cb4e46ad804e4cfa34ec0272b3d1a6e01396f48a73009c29c4699804e54b234bc02718bd1a0e01387ec85b3009c16c463d804e1b6a318c0271d8918ae01396948c1f009c79c45db804e489a2eac0270d59168601396868ae3009c675456f804e45ea2b6c027258915ae01394668ac3009c31e4133804e04ca297c0272999146601393308a1b009c9db4503804e2452280c0272781133e013890c8987009c8a244bf804e496225ec02723c1127e01391de88f7009c4634479804e49d2230c0272469108601389028823009c8de440b804e4712204c02709850b2e0139206850b009c8d941e3804e1a5a07cc02701f10736013878e8397009c0e641c7804e1ab439c41b992661c420d7c02703261a5a0c1c4350092217c2304161804e25a4201414f804e187c46f4027804e3a52090c05304764b9208fc45b18b904762d2859d0c1903c6b1e850d0a262d92060cd8d0a222d62054c63b0d25019e0128266805b) (ReplayFast.packedGroup 6 0x4b4480486710a5211b4b5194e120bd14a60038f5b276210bc2ec906b053a036480e88a5201208cc9ab85dd0ae9001e9d8842f0bb20a74044826b01ce03949ab80072686490c1e2966d0eea109c21c88ad0c8e14a4136902d2046408433e949a8c8f08dc9734007853a001c96880ab0c8d001e9d8829d01ce4d5c21785d9011241ac80e867d2b0e088411b90090506001a294d06b203a418482f97050a5119fe830843520bd191e323837505362eaa323cbc90c92470226fc5bf163d0bc604a9060853b0224ace93b1085e10b49ab85d90b6a0bc4136902d1eaa19f42df8233053a00d44ad84df20064084319c325289d0bc6044959d085a4ec49ab85b5085e17648358f5b05e216fc1198035064a090c4ad944f20bd176682e826d203d0a7602385d9046600d42df829c85e3491c1358bfd04c64cbc7ad86490466037455082f120d118460f58707078917dead993ad0c46118229ac67f18b1137eaba8a94899b0cac8b143eb8d224b42178ca9d0ab229ea14ec7f30bee0a743e44263807209ac8b1932f2481048617e944e811309ac13181210112025417880d907d63d6c9d8906d0a6a08fc266842b20ba137cb5a96a322e2417a266c3eb0a6a08fc13580892b66098c04a906105e213e483184392d4618cc82f43eb84d6022404a826320c20bc427c812107d605949d895b3275a022c07280e701be41b421c85a320c622b433c905f086a184447993fd099918ce21a8d0105363622318c0350305184660d8c468bbf0bac837408984c6048429a901d04de41b4217905d05e2036427c8089049208fc7ad803525a219c434490630bba417c213818320c117763d796a2811314d4044860b09bf137c178408984c6407417880e720c60394137906d085e417429a812120d609042ba808926b915d682f8529084e4182044d6a30112513a294c5bf0fa210d439e889c85e34ba4ace426382ca09b41398263205e0bc427c852925a2182c12480e72cbe197c49b96728a5314a4178454588f2087a178c2f1261a0fac1db95a489ab0154b0144858b7e10d48d283e085e309b41318273205e211c1e383bf078206d43ba842d084e40943fc940084c70fac1db816504d613549d78f8d0c3600740488263090a13e42a285dd05e2182c12085750c8d17763d287270c8624cc0e6840b0cbe24da178c26b18420e040558ba905320bc22a2c48509bf13e4968448584d613549d784850a8a137a2e0c4790b6d151630585448b072d0c38985cd126515d60b2877d01c6242494594f48a8b4734124453f82ca18042e38687098616da26ac4d50a6b1214294c4f92b0d1356135808b275a188cad9809509a913be23992d089ab4ff426a84dfa5d2211a26ad3fd04e63a741f584f909aa0a1420890b321820ba426f8f6702ae2d1226fc0e501ce037c2c287f910aa428a26ac4f902ca092407280e701be23cc8d784cd8c6254a2242c26b15464c348b143eba08e09b4139901b276241621b0c0fb005d0bc65c4829b170904868238223045e08c48048f5b024241aa0f9c1f305e229b408d8a6485e3044408b8a7e83e729d4564810f1509055605680ab294d030e75182d3027e056a026c9010ead00f6a988c9280430bc40f993db0c1610bc061802117e20134084842b11560d84458803d02aa58a442a831f13262d145a04155aa7606fcad38c92807b013406182f103e622ac04d80ab084a10ac9ed86030c1610bc010830f17e2503c2e5803d2332134c36986f1294e059413489312a520fac187962902aa19e424243618c06503c0fd943d0fde053c39241f385e2180c30580c300420c3c5f8804d281e00f40f991cd00ee013c266842b016e51e400f801907b625341478b9704ba020c39281bf2a520d8415a8ac2899b114c367448da61a50a48e688828297052c55643f591ee14221b0c2b3056e34b2178c021061e01f4aaf93bf17e201440ad8fb08187503c0618453015a1b3c03e42698e5214fa0aac1552c95030e2178021061e2fc4026940f094653ec01e842b084a02d405680c303e609a4269836107ea09dc8c1909f201a418c81d818505e22eba1fad09f2102423c84d9025213a40ec2948e07233e511a1b0d40f0856109405a803d061e02b40f9836104d10fae44a909f211e426c8318529030a2fd21b0c6ab015a0e3c16a42698212139484f826b04d209dc851920106c10f363b987830d250d8686e900d210242948d5903b0bba0f342e0873b06c109a60df875f2146418c0c287411775030e212842b085e09ac010804d281e136426681bf018609dc134875f25b2225484f908f213614a46a940c3a146427c847909b204a429429480c284d30084a0784d9099a02b400c80a1061e2fc42e5803d04d20fac3c1877d1262580c48886b7003e0b421f5c295009e580a134c0a1085609a4ae986231cfe0a121c7c01f2c050d4628f824e865f0244492424f81fe05220f9c15b00a201da0dfc2eb2149008601080ad294a07ca010c1f3047a008403e414b849e32ea010c1f3047a4efca7d80510a6a007c0268109281e172c21280e50e16008430685df0e021bdc38385a509ca06fc25084bf0f021512010d40f03e608f421593bf0e160fac072842f004202ac2e58bf1009e230400e88d3003e013408485ff0f4a1c0434980a909ca1df43c589091b02535c25f848d02fe0d441ac814b0106)) (q (ReplayFast.packedGroup 6 0x35ac18783b9027220a44168b9d10261f946db93dd05f6248c6df87691b890026003826b0012098c137842d000e00241df80950cc61a1c9019299026a33f430d85292c2d025613580070012098c04a8274877f0024003824304ea198c9889299015e04d213ac009000e09ac1318656801310b4004426d837a06d40d04009800e09ac13682750012171c2fe427580a6580c96780e50bdd002613680530072001c1d9816504d60024a65893f2c06032407296ed1056585c35683bf02ea03fc106823706a604841f5426d800e09d42e385e508661a1c1eb8427089a55ac1368f5b20c60e0633f80dd15c509b634380070cc60ecc2f2816507be168428c85d50c92532c2e3842f04d609b41c0932f0c6602c40de81b500ae0a1c01784c3204e05b46ba4381800e198ca65826b26ce49b42748611070208e4986443384ea001c0b2826b08da002496093571056022213ac42f04ea19c42dd8f5b20ba418c835803501ba16fc119895b20be10ccb5145bb800e16ec13a437586ea47045e4437586ee0dd45ee42758c52001c13580090bba3d6c831906b01ba08cc33e8aed18b203244159237243a03b4124824b1b92364c0e7830f04ea1e6c40083b88bbb09ac004842f000e109c22696a30bba022483892c91ebe428496e90808bbb109c226826b2dda02ac4159237243a3a5c2ec92d9056a58a46c88d8f1792153484f441f8c4a107c2ee853b0c4a497c2ee94d706a50a7614e87fe8c633dfc83d8f67217a18c485946338cc6059496189572c2e05c426143d782ca03241eb89568c6308cc163438187020ddc1ba8bee8c2349b427482e115920abc61443d78cc64b3c9a984c32c2d098e06482628703367c1c08bca858f13040a994d507ae20f400687cb058d17de7d482731f2d14d6045853526cd11a62348d4a801305940718617001117be33194cb007224fc1d981652c2e1ab40ba88fd01fe16c41a987710d2906fe0df8f9e8bd31e0c3ba80e30c2e56dc4a9870e8bbb022c312925f27e2107a2eccbdb06ea364a090c3b302411706577837715b110ce219885b29b116ee33196f1262259ca090c5cd12aa048432a446d8b8e186c23645a7865654922bac77d02ca00e40728071124e24b41a9453f807208ec94145358116127c0cc805b0a0514a60de853f015f149c0578c448a4f0ab41578ad889df190c3cf85270e921702266cc4505662a52236c2ff0ca9098e0b2826287d71dec3b8870e877f0704a9142ff87660a242f2820485e3029c327802f059e16da137c16504c2098eb6f82950c9e244436595b084c30344b0142078caa0816499842083075494a9a8656812b5494195809480ff01fc23b41218e9e168204ac3bf2d5e06d4b6f4089a80201fe9239524801356dc2f489532b61001e1358089012a04841d69343265a1eb499781b1000e56cc9d6808b04c201fc16585a7002e0bfc44b4007800e0a743ff8007a762001c04a868902424d0c004932f248e4d5c324818304da3d5406e8a8307022bba0c1cf5b20d203745418aeb0ab22bba090c007012a182cac34095800e022413581210b8e4b440c1842f0bb208143089163085a081c110823926ae09b47aa900301ba011c04a420784d60224003812125a208147ad85c70306407421785d922c610b4110823920c6402406e828300d108162e3823d294a1834921966c830709ac266924328d50486003808904d604841368273205e3a742fb4121800e02241358e6920da09bc2fb901c812b4a4c2e28701206101a6023803500d21f0c3e59197107a08142c688ba8013001c044823d04d6098c5514007811209ac003846d001209b4139902f1ece42f4ad993ad0466168c04a842b1efe41ec09080d909de21bc29a8243064a087c0229292824309acad9959d10de060a04ac00704d600241368273205e4eb42d58095212e42f42368f670466022c13080890d2246bc17890a326a6169c62c8121048500262368007011209ac8358f5b20da16ec33a823304de4074ad983eb10de060c06c80090856417401a94d9189a081c62c905f0c664022004c3eb0112001c236906d04de407413595b310de060c0f593ad0b4639a4b20800887d7001c836906b0b7611b47ad959d01b20fac215905d006a5364626820725a2417c80496ff2d450fae00383ea88db001c135852904da09cc8178e9d012a56cc9d6808b04c2425c2d1846d10de15d40738439235e428c456949b211514a6003826b1cd241ac836867504de407404a95b3275a022c13085a30a5221bc2ba80e70872418c456867f1b5d15d601c826b2752079c0b888da8a53001c236d59d2cae4b420c1c26b275a16ac2d1808b04c2458c1218325043e004c00f807f0fea2762090c0d905fa04848c2908b1f5200cc0c142f1800e1a44044826b099a213a004c00704d641ac7ad906d20c6417c06e826f189a407400482f0853b09b4139902e800f09ac14e80d9276210bc00885d9000e11b40f59343248610b4b369357084e59042ba826d205a3d548118529204115d68358f5b20c2417c294c67d046618c2236c007276210bc2ec8011053a0364294826d205a3d542df8233006a4b44ac38671048615d423696a329c240822bac26d1eaa08cc044826b26ae4d4c4ad90210bde513cb2082fd03ca169c5ae4529800e4ec421785d9053a03648358f5b203a16fc1198035114a) (q (ReplayFast.packedGroup 6 0x48619581208c4329cc15b8b6a8c232f6c0878b6a8c030a04096866b0cce1c941f745fd8f3a0a0409686f30c7a254a2fbc477280254ea2f7c621039916e636583a08a67220c25f9602824353cc04ad3db012a0484003826b0b7214cc120820d015617a642c8281025a0e841cb879d04ba254c3ab4533815614ca197c32f11ad13ee27d86b68a670a04096826b046e5ae4333866b0a66001a2dcc281025a001c13588b11056083410494570efa038c488933d0d561b2ca6d4095a7b6090c090809504d6001c333820d050204b405585338742254c6c045298de61bf40e64095800e20ac124809510b20ecc14e80c18f4e4aa204ac243041608241248121000e20ac42c94cb061e07fc0648281025a0ecc135829d09be025422980e901821b8c2dc40c1aade17640ee85270a6614a46af88171b190256ab785d903ba03241d9800704d654fc6f8809507420ad48b0879d01821b8c0e645b9839a24f43ce83a08a6b193c2dd4121885e048220fd49f0521048620f8221050204b41d9800704d614d4a92843306564f643d4953d239a09040c281b5041a082c8d080770c3616eca45939f007604842dc833f039a101c7cc87132892201c81c84a328a60f7229ac41f050204b413580c92dda01cc03893db0bd209040c281ff041a082409087130a1609ac003882b0a7e55bc26f96ed0192018c1d980e729960394b0b8503039614d419f818f080e04dc33e8d6b1b2636fca9481db0fba4f722f4c0c9050204b4003826b046e5ae4b6f80e312221d542eed6b90efa1e0c038807301920a0409683b32a1a0394479892d0a021ada2eccd91056a37222ebca891ad5170601281488b770a0409683b30c360a241034535850204b41d9826711ee14d229fc3450122522a29ac345039514ce15a89291b9114a66c987e11b21149e06082b523d103060608d9089bf34ec15a8d26899b001c1ac82b52a5d107e124832b083d10ce69d82b71589107e121820b050204b4003826b2a4a107c07182891222029c055809b278600ba20fc42d000e09aca928281025a5bb4121820d076637c438b8206877f2ee458b8b62876f1d343a981cc853b1be438481cc851b357c18a8b5884eb06dc0e480ec84e71de43c5868e84df24cc3874047808e0374abe41c18be22402044cf8b0112448a0c2c66b0bd1060e99e93fc82af17b44b740f38f3e1a3c07189090d964cf2057d52900fe0ad415b8ad1062a2b0a03fc07f056a0a32044c15702a23fe203fca71056e2d7a019c1ff0f8e072c47e856e80131e743ac4007806609ac0448007015e4e0c03f8135036a4cb409180090f1d02be004826b00660a74045818301e61794057930d265e08e405b801311520872057c0af04d6001c004829d050e00cc079853f1eb6060c044906d085641742e183b30a6a17dc29381230472411c01b846507c25a8c41e905f0f965182079c183001209ac00383b300660a7414385350bee022421580af20ba00dc144886f20d6149c338846509be5a8c2eb905e815f00241358007076600cc14e82870a6a17dc1448089085609cc0c180f3015e4c349978239217206145c582af150502be139800904d6001c14e828700660a24044842b076614d42fb818301e6048c11c80af20b1048e29384cc81e709cc955886f0f3e149c8fd83750a6606047bf90bd20f63d9c31880f3098e42e2079c037079620f467a87d52116048c2d680f32155060e003803304ea195c1059603030500ce0448007019200cc14a842b01d21dd41e2877d2532039c06c800905024b4c1108243047e1c043ac96731eb64024034905c80670224239803282df08740b788fd039500ce04480e901ce001c06480d900120a741d980330856280c969820b0472140c2fb81c1208e3d6c836905d0b861efa0e0c08901d2280c044800904e600cc074800701920a741d992d3041608e428190590bee02be1db82e71a4d00ce04480e901ce001c06480d900120a741d980af1eb641b483582330cea316410585030bee00cc626970920bd02be004808901ce03641398f67217a08cc23396a3211610ac0248f7f252641ea044c009053a022c003826b077e0224057938303824ea413794010703098409a426f80724b8c3ba960304c7007c49f41c1800e02bc0448009053a022c13580c901ca4a649d182950eea15d41e292d2815f02240299603001202240578691032308ec0e040af811200e400480af26de46ba057c039015e521427c40af815e001c9698d93041208dc5b58d6b0632411a057c009015e490c69d837d1b9902be13992d31b2608dc1db905881130efc004829d0116001c1358263270606440448663026a1a44b31869310f602bcab5879f27761804137841f07023d6a044c007270609ac04443bf801253ba0c8c00704c64e0c004816504d6032494c9353246e48746f893a3052a1dd43be80e312220d4c35586b50eb24fc4004837520da418c33c962910aa596c6e48b6b17b61e6c0c842638012001c768826284df09cc7b390a301ba1702131c26304de09d613586572a4a08e4974426f84c6060e135818284c7001c90e8df104c6002414e800702ca4b4c104823904de41b483190470cf254a2137d2d304d60dd45ae825d0c120bfa131c009053a001c14380ed039e37c490e92372a7e46bc04ac1ff25a637242ec8d9316d62f6c10482490f36) (ReplayFast.packedGroup 6 0x200c1358007018e00e42468e052572594c21780df01ce039404a842725f216d41d687ad25b64c4425f96a50cca197c32e819703c619241cf834110d2121438187250d5217d414c952715be45dc68145f5964a315c5c58b5b18a1121624680c7085e5be40c78f99080e40e47c185f5113a228c3d9883b07ba1214b4890988b6b123404a9586891b031c003826b0c221f8424682730a651236308864904d61f8406380070c2202542464533807255748e68532891b00e4aae80190f4a10b434a87dd0b6a12323eec78b00720e641d0819d097e1f72400c9330e191ffe3cf8e6c8feb471c95081f48fc3184467f86110c9209ac9ed87c1000d184630887e08fe71d542e6829f8d36195214dc12d053e0a6a3f7c09712791f8604a91d3012a521a14dc12d0536284a398c7312a811f7632293b1013e4e4c01746c58072557436247c38f8615823eac0c7012a09ac06f871b282e1f2604a91af18ea21e414c8cf11692043c5d645fd82ea072c07f8356818f031c04a8c9f018e0254124832b2b39170600e85c0818f02ac2fe8cff0bfa19242fe87d5012a4ec4003826b073e07ac23995a10136029c9a987c9262203b41ab9393018e07f401747d5800e17f413594908fa31e7c1d047c98ee2233a3d1d51f056e0a7c53546ddad8a470a32bc7a90db917f604a865722c654d42fe46e98026557439c466b8e72085a32bc611012a200a308d3db0bfb025496842d78ef60d0c18642b188f215ba0c2d44d036a56642d1856e812b02540c282b105ae4b3c03e42d7812a0ac40c282d700fa20ac45881eb0dd219ac90c945685630ac430885fd0cc6192443745fd856218440c280950cae1e8c41586e9243a1df433385fd1ce518460c2809505ae4b3c09142b1830a02541588663259e048c988842d10dd0ac604a865705ae061404a83b3000e09ac064882b116207ac37487830eea1df433596c921a25c1c25e8293032e00b463a87c92a560ac430847c9984e0ac469d47c38ef60d0c18447bf800e09ac2f687a30e9a1ebe1d982912342015c39d45edacda5b24b4c438580ae08721c0c7c3055e0ac453c4263803a098a0c2c185012a0ecc003826b0116220c01c92b91c0a544425f4345a0b640cc1728f94830b0e040038859030a1ea490c8327113e15820c2c385070206141a2828b10de025432b4345868a02541c281350cad0e16003826b068a022c1c08095019248749eb93a318f2114c1c38b2518b6309c5c5852d08e2315a1a2c381030a0254144886f0cae0a24143800710b2022c1c08095076609ac0f5921d070a1ea4aaf873b039a14a414e801f005a1ce436f86e30856108c1a2817f09d6499a1c2c385032e3a5c0e585a321990e0604a82d7030a0e043484435988a19ec62b42d7812a4b4a0c2c00705ae1d543a6875304d614fc30d8095050204b41d986490c9e10d41c3948b003a009406685ed0f06061448883ef2a260eec16881cb2c3a1ada2f6c281025a0ecc0e68295024217b410e443585ae192413580950fee02ac1358007072e0cfc16b8649012a1fdc32787550e9a1d4c30d8281025a0ecc49981cd0e1e0a24196892b06190b5e16b87af0cc60c0e216931085af09aca3580e32cda1efc3d780950766001c16b843503ce0e14a45949f002a00740668075043a0c0c9e5443587ce0abc1588a79064209aca3580e302be001c1cf81a3068e043c3d481cd0dc62bf421a87d1160510d62ac93c485af09aca3580e30b3a59b41d98007086a0e14a45949f003a009416b821c886b1f0c135946b01c60f9c0af8007073e068c1a387a90ac2073437187c9086a1f461e3829d1bb11f2608785590fa20adc63587c918711f465488a9b0f930c549e247c394ce0adc59547bf8f5e09ac06496df05125bf413580c92dbe1ebc04a8abb2cda5c1c93c47bb8cc60a0409683b30f4a24cc0e647af812a001c13583a10156048a39dc479043910d654e82b718dd0e06091847325a50cd6827904b086a41320b5d20102d5025604a873b07020cd4961473b812a001c135873b0f5e4aac3cf83988f5f1cec04a800704d619241cc479b898e1bba3b4c6ef09964a1a39dc73b0f1e025239dc0950702480c39d92c300ae4b3cb01473b8e760e0404a9203041a4b0c0de8663050204b41d987a50ed20d5c28c83de8ed31decb7b87408e7702541c09203041a198c140812d0766092439d829d0e83186439ec72b0b6d1cee322809487030254b07838084c7004c1314381812a198c1c0931110de1cec135873d0c364dccb50948b041a515ca3794288e7b02541c087ad0cc60ecc0038347039a21bc30d8281025a24cc04a83810cc6191443746319f46358c85a43818e7a1cec04a83810e7a18c439d473d800e09ac3e0473baa6a0254b0783b3000e09ac1cc8243012a198c1248347053a0834140812d27fa1e94294870d0dbe0f7a32dc65b0a92152c57d44898d6e140424481488e2f1eacb4446ed8baa13a2374c82b0eea4bba367c9532679175e97a83570e5e16da219c4330c420c542eb46ad95e2115457b44cd969a0ad458b84cc8cff1bbc7a681510bf119f628092688c8f191c26384c921fd191e87e84cb2251179e2628fca8807179c20145d9800e0d64ab785d909be19ec6c98d8d17921e5c08784808c673f2c89484b72239048637686e90b6d025604a812104820924318c20b2c05)))) (q (q (ReplayFast.packedGroup 6 0x24ba057c07f012a1a04014800704d6038c063810b075a0bd4a149219015e1ba4b46410b818e117a071c029018e048a048c0912a1d034613396a10bca5a5a03fc07f00520254003826b0b6a0ecc149870b07ee038caa88c750b720eec19386c52a72054c1c092c324060344b4640e384d6001c01483f7012a1bdc38083b30032022c42c846101c6198c333891105120a2c4688e9709e64f5c1dd8327067e0e1c00981a307ce1aec244815f26f6042a149c5b5076609ac04a807f0052001c15687a9242e0bd41c08293295a177420482cf0dea216426681cc852701fc0148007012a16d415687a9242e0bd41c081b507660074045950d056a0a4c8fb95ce881301fc0148007012a16d415687a9242e0bd41c083b304d652b42ee86c685eb06d43d480190c0a17fc33192c3026a1b2417a80132d190ab62da83b304d6025403f8029000e1fdc156866300fa532ca5686c708120b3a2eec8830d890ab615682b3055e2c8a156c02914e20ab453345b980fe00a409145b580fe117e0148c9e80ff031c014826b0b4e01fa197c42b031d02be1d9846110b20a4203fc095065e0ecc0638029000e09ac299823f00fe0f1c05785b90b6a17da057c029018e117c310407f865e09ac003809500520ecc299823f0412031c03f845f0b7202bca85445f84d6001c04a8029065e0ecc29986090c06006436394ad033e532c22f87750cce231a2ecc3b3052a0a4414280cd273d14be19f82d30b563a5a12ec25d067e04841864527805253ca197c26b0052031c42783ad000e14cc063802904d6213c3d180950656180c003823f09be1b1c19782ce89bf52b48fb801d2b9e087a236c5a10dd90e760f3942886af189c2db429b80d208fa044c225202100a61358007012a00a41ce808906ae13341d9829b10550d5e04483b3073a025400392cf0cc60a6e42c846085331d34b2281cc817f171c14f40898052200c044826b000e0254014839d0dee1a0434380ab0c920e7c2cb812d053225d2044c473015611b4135809500520e7414d88b30e1655449fb865d000e0ef4b52808900725be4b2a93bd017e594c22e8c7510d254ac14c8b471a0e1444682408988da09ac04a839d053622cc38081eb000e0ef4b52966301da4d4c04487b5073d02261ab939303fa0222236c39d012a001c1358859287a56cc230439daabe0a6c06483b3005209ac14b8095000e11b41ce81e5012e065c05184df052a4a6426644df8bca1ce40b7446d8192171cb769645052a20ac42c87bb08d90e7614d802904d6001c1ce92d2899b038cae8439d88e61f448fc42f18bfe165c210839c856b4ae4167429b8052561a0a8c0df01f223ca014d3db0051022605380c480d317942b74029812a02242e380c70536001c135815107660324b7686550ea61d543a6852f12ae00a411d85dc8053022400380950b8e031c13581512dda19543a983b30e9a14bc04d80ab014e10b414d9353072e00a4385823f041616e401782f10bad00a6044826b018e0a6c0a883b3012a171c00396ed0caa1d4c3a6852f126602ac1cb8427085a4d4c447953f0192255c22692cb085e026c053875504420364388823911620cfc01482b500d255ba15ac29b2b52149a034c2812e1a59fc016921300d2063c26f4069ac52215415a88a71f322ee4034965b1f6500a60038089012a171c063826b02a25bb432a8755053603243a983b30e9a14bc4ab893301560e5c388823911620cfc35b830f085a54fc213844d2596026c05384cd0052137c01780fd0c611336b86967f005a484c3188855099a3faa197d43d065d16e642c808b2c6a0a122dac3b3258219b4204c85905090cbe42c95b3050906be144823e8113031c14d8095000e09ac055809b011208ec07280df11e618240a883b32d7222c4280832f0f061df448885b90d6d054606392d08113026c05580a7018e0a6c04a800704d602240a883b30c121c2c332823f072e2444144820b25ea00ba0a8c0890156029c063829b012a001c1358b450e1608fc0ff87c70cca1df41cb95b32a72542c0a88c7523ee0d5c0d881bd035d0b3ea9c950b02a231d2044c0ab0b6a031c96880c92cfe0b3c229842b01d211c4ab785272aa20224144823f061e1762044c0072aa2216406483b30442036404a96b90822118410584090a060222167c5b5012a031c96880c92cfe182404d80ab014e0a6c003826b07f654fc014802f0bd21e0c3be839712224bd41678289047e1c0435b8491256a149c31884de8bd3031c04a860325a202ac003826b0bd220aa39ec7830eea1c422dac0ab018e0a6c04a80a7013623dc2da823b00e2039406f88f30c121b8c24591950dd61424b8692d08dd7004428045b58b6a031c14d8095000e09ac38286ff0fda222c332c6090dea180c2108285073a1846395872f128516d604a80c70536029c04d88f7091a001c13586e300de16d430484672d4608fc380839707420ebc2facd81084116d604d80c70536029c47b8095091a1b8c0378609000e09ac13a93530b6a0e5c2fa8701111517d63ba823f0e225a8cb1a9251124116d63718421074112362f186ea890b0ebc0e682cb0e7910262048f6100924212204d23120ea4a4c7b043418e560d5a063c60b012b031c246807d000e031c072848d012a0d04b2b91e3075a4ae425f81972caa039c3ea95b908121f221a0c48d012a) (ReplayFast.packedGroup 6 0xefa45bc79d0e1d22861d68f2d0b72228230ed51d0b4117be30e85ee89e313c45b148b58b7220ac64048b19a865aac5638455159522b6a8d8b1a84c716e41318c808d8b16e41db467f85c640ea089c67f02261b1469344bd8c7a434425e48a388420edc0b248a1876e490a44fc0fb2c49227644e8c2d151e0aac60a489d913a0a8c15e8cf0913b2b341528ab8912f3e7c852963120e1222e3d486e50fa9220e311861f0a511d0e087874290f301bc279454d8a9a32ba43ac79d0eb521beb8793b290d749a41e944cda582497c3b04317862e1332434c5a30b36183218bc317192e0c6c59a485f90be2de45bf485f8a1e37da42dc5570aaa2f72429cdb718a20aec6c548478ef61dc438648458f0620ee3be86b71241205e256916a90072c645ec47ef8dbe25423f6c59d0ca913d60038c7b29d2301a08fca9709ea2a5c4ae811e8fc3244414a4213842624623eed24f08f10946128919d288d1f5619395f48b2f1e942cb44818a221202011c1a500450f5e0ee88ee80ff01fc1eb452f84ee14ba0c2c28703090b6e3d182da8fa74ffc4a647d1800e55ea3e4c59b12911d1e2d587468f7f069448b47bb834a24120afc6b302bd1dde0eb9228819b03343bb47b588de48121efc7a307bd14fe13c853e8917050424547a3815200620d2c1a5003111e60ff84788d2f0eb434b479b83b6526230bc55310d515de1b385768ad7185c2b54769921217c23aac7551f7e12ac87c4357815200641ab4755894e13047e346ed957e1bb462441bf837e413a376ca99054e3072374c8b505460ae467c46db85c640fa362c323169d0cc619894051b291aee41983e28d432d640878bc88d2b12c43cd9150818f1e940fe8681018d19fe0898c268ccf56d449841838c16192c0c14665a8360c4418f8b548c8708144a98ada8c73040c0e546218f4a1c3a2fbc32b07351256168849505a517a68df90668b6b182c299457191ee14121abc90906ad14ce3cf894f0d1e19744a983ee89df4a1c3b492970ddd0de65da8d2706f234f2139c331187902a605680a884df182c2778b4b030609bc120418396961e7c139818289df1e7c34a85330d21060e9fa894f030611ec4a9426f83fe1f1c3cf86430c7213bc13745338cbe4cf449b875502c911ce657857108e910ce3d2894e87af14cca848cb8815311cc05443b1966e32646558cc2815302a4041c0070106597a054c0070152301a166cf59044a401a14bc6631bc9057e1a182d281a31ce410d40a3812e028c017408981123d8a054c0a90762088437285b50bfe034423d815f052e1df434086852a7e232c4a991f0852f02a437283b101a211ec2da85ff0c0a5c1c11082970409057e37283b108f617fc30297070f4a4ef4b2985e9040a24ec484815f0cc63d44ab382cd01560e5a068c4730f4a088405485b501a20bc600380830d2503462ff86052e0e1b943d283b1000e1a24340869b081617a4a9f842f084e02ac46592f905e224bc1eb86a70a321754090830d061e1c2c4b084e101a210ca2f4c7a50dca0ec434d86812ca624bc28c9521257116d623985dc8a1b0e84286839881a3142c9c684f2815311cc3d280070bba18142ff80d1075a4d0c97786f7132a02a40418205090a02ac1cf40d181a216d22eec7a50d2a16e600380828b6b001c65742a1828a1fba068c473000e03443cf80832c4d034623980ab000e0c5c1da80d127ee2694285843281a3088406892990156001c18b83b5054216e40558007062e0ed42d385b50a9a0e6482340d18f4a07e489d92cf0cc63b44b7692bd231609ac06845b984420ed419642a1854230845ca917518fd16d6003850b0f4a13cc371871116860b2c2e486cd0bfe31da18bc323062e2cca2d3ccbd132e330a2b8cb9b06e2322a2afcf610abe42c22a6ccc706f22e6a299c37306e22e9a293d04720d608d47ad44f3966e541466142298f8e398c1148e0e89bf1aac48444cd980a2c6c18c8c00893707fc10c84798f8e11e223accaf0cf6330a22fd4b32ab61f4a219ccc7166e32bc5cd88bf19791026398939309350f5e34385c70d124a642f283d687cf11d44298bdd0a9a371a1c0cc5b18ae15645c542f582f61502167d3cf17190ad62ac8bd2855b2e2c5928c5b184e16bc62b4115964a316c6198c2718ae314409c811480371e94b6b801b0b9a1c3a14cc7250e190a4e2ab8555172509ae499859683b30ebc0e5415f82ca254c3ac41518a922fd2091cf5504e23d6a090c3b10b6e048428c95be81c71a8485240af8c46073204ac7a50e1a1e1c3d2870d2da61dec2b8407f86de0dec1be8bce805303940a84007812a00a403f80af01c6458c468800702460c9cb2287be8247001c0718029015e025403f88d122c61ea490b81b52c8a4682003c0e3005202bc1358007012a01fc46887a922c60ecc2e380190c3651ac499829881c709ac003802901c6048c1d985328247038c1358029015e213c1d68533000d042e0ec8a8681c702bc014810b01c654f4195812325824dcc23b94010866413a091c09501c60cac11f93d9036a180c05780290f4609ac04a807f0db6001c1d687a9085e109c26f842d02461bfc37a82850d3619bc22585ad09d219fc8e98db6824702bc01486c70f45042e057809500fe171c0148019000e09ac30d946b02160bfc2d3823e82174c5c1c3884e81c702bc29340c78a32)) (q (ReplayFast.packedGroup 6 0x182c10080a9059a198c1e642cd8c1608047d8817906b21e9420e869308a60b3421a42018c160c4c100462b800e19544364273985e308c6158777170d08060bc860b0152080413e88f084031e9490b81e7118e18142ff860b083a02a400c80ff0dea080434284210f6108063d2921703ce182c20e869305e248343d841798c161e940548019261a080434082732406186c0bc892e84e7182c054864d15450806305930d1f62231c30285ff0f4a02a400c867101fe1bd4003890b0d0a165c21081cd0d7a1ca41668201121e480c9c181350f9255ac7c381c3125e18ac29284a3016a09cc323490f93763092485d30d0c1602a476883cc918f17fc30587a50152006437f80ff0b061a042d080a490430ecc1d683cc80c3051403044c38a3e11b49c441798c9a02a49868821293e130c0de8179026a4eba410d2031545191e87b86471ee1018606980608c8f412401a8be52099011e023837991ca0de22f3c6471f7e179c7e640afa87a02bc74b47b1859a0ab2374d1d907c11afe2f8848489bf049c0c98027005d074e0e98a76893307840eb8a64883b08fc20e850b0c9a01fa20ec50b047e03fe07f93f516850f36374890e81ff25ec07f43538baa1262109c66304250d061a0827706a5011e87a90c71ee243cc02390f681ff02a400c858308660f3407f4283985630bc5c38821184503fe14187a501fe44ac39e84de81ff0a0c30280a9003203fc48486ab0f620c4a07fc6f1083a3a2c30280a9003210cc3d286bf0642165c90188c712161ec40ad80ff2235242e189828289bf1584189441d850617cc45e954306250a0e05480190866160c14183cd879a1a1420e890a879b1814054801908661e9476883cd0d26498cadf84df0e21242e3d280a9003244ac38885611296242c10c441d8d0a07fc3e386050152006421987a50de21b0c2d083210b2e108438a892f08164b0c0da81c3285238e4751816d2c090a0e82987a50be622f437187112a86309c30280a9003210cc2c189130d0a10742cb892f05a61f246198c19187e0b1475d90c30d7e0a0c86c49138152006421987a50d26183432e88c6921f5c0454a490d845e3d7a485c2590e2913e69c684f889e3198c3e940f181e213c247ac5cb2829161664386a48b07243448580a90032160c054801900fe242cb228689078e16140da81b711ea4684551417f803e05fa485c90b121b01fc1e3890d08e21fda486c07f078e0fec3fb490b80fe11bc03f87ab05e1241e21688b8920b06d42c34903952a311415f8c588e67188c39948ff88f203422f5d6a30bd5160e31d8582840330146008bff0402300a191c32320a523ee1c38c029127224c62b48f983f61afa1abc77b0dbe0d5a47ac61b0f4a18142ff894b0e221afe35f83208eef4bec3bb48af81a64b922f9c5f3059917aeaa183ff297a17ac18547158bca4dda306cb2518ae144c628417f803a05fc39c45398b9601aa293d5bf24c5141e30f8623082113e68668506809301248c3448d884a1122205d2e5003e446a1c0d189219a01ba190c6fb0de210842d08976862713e4189840a845302a4562407f80fe1ae41908007180e330c645822924a6448427985a70dc61b4c38a8cc70f5232bc65688af0a4e23d4660422980fe001c60382291986265419085c9070202a42ff95691ee63dd42d386cd0da6242466384110a961ca4660438180fe17240038c0704522cdc19095d1023a183482984f30d8e178c37886fb0b9212343eb814109ae503436c853925c204ba190c31d000e322c1908b36863b001c603431b88ce5b3a03fc31b20a61c4c56d873d225601fc18e831b225640641c080072ad23dec7ba954b1ef123d6a6483a0870302a418d8381000e13cc37187110f5218bea808cc48bc3172cb2e4381980e02a48959019117a2c9462b8c5b18b2144c3178c51224e152c1c094c918a9102e592831518650c762f085ff08161b7c1ef431386420c4c5aa431ba2561cf4003831d0f52158418d86558caa0c841898b328cab2c6c18a8c008bc321a42e386550c1a17841db48ad8192566203fc07f115a23c600388f086372cc45ff831b190922b6974811289f3345c5a7831b184d0c8e83382e9216901fe89584f910ea0c8c0558007191601fc823432389f2044a18ec323063a22b2478d5691eb123b6490844882a309342aa815091cb23946ca837f17911fb62d587ec91cb0dccac2407b80f6362a22ac8e508aa2c1422c8dde88ab115422d8af2838336040e040e381c640ea3c2d07d05c640da170c2e10f09098e03e80a911da0eb413148ed80fa039495c84bf0072381447887a9078a02a405688ec91e301f40548263a57202b413148ef917a0ab2476d51109e919ce0b2819f0ce50a7e34d829f2b62081a471c00711c523a60548c810b725ae22ebc1750bad239e0ce8197039523965838e0108ae3782471c12d12be0a944d3478d8f1a18e2377c02f0c7303fc31c46958fee04d455144ef89de1bbc264869491c30cb43d386e50e1923464688b2891bf1e1c3bc870e91bb345481848db9a7a34844108bb491a32344584488391061c9246bd6b909e9234e0038c8a91a32c7459086d71659233e0038aa490bf217c5ba48cb8b72073201ecd27000e00f2191cc8916620c8c5ff48bfabb61aac0ecc10301fe0764169431d86420c7459a474395021d0a45dc1f3057a) (q (ReplayFast.packedGroup 6 0x2462320c65b0c8d18d68af9165095e456228ec23d04c501960328263065602b4032827b0a3a2b522fbcac52c2a34ea2decf8320fa16f483c4403819e113a0bdc17b0805023601780cf01190f661ec88a28a3b00e41319603046e007c36d445d875a0ecc56a444184f2513a186c23900d50b5e270807b094109e6960827884fb1eec97a86da84f32344b51859908810196032870b04fa4fac056865304fa01942e3830d04f21e9c3208dd908ba5914035839b065a1584b0982d688bb00642e382390c0617dc1d7874108c211743378463117111763d38905051d0c3613e80650ca61c049238635061a1ddc216858884fb02b405a80650ca6147413e81650b8e0c3c320842d014202cc213832b0ed60474035870b11da1174a00865111dd147613e827b016a109c15c85c7047214743fd8ad489bf066426f4651a01a08947af451d82ca180c1bc888f07ce41a203dcc9d09d5019603d806504fa491a032c27d00c9124e62d96fb18ad019603d83390c821944329816500f618a418788a90f520cac9ef83c5036a1ae4032845328022084437851d0a162004249845b05463422249ca7323aa1444392849315cd14763f7845b1b9a2dac5ed85af1a75019635c816500ca142c28e88008d732bac4458c568a3b1ae447089070f6214745ed82bd1715241e6e682bd18b523865418aef0a3a2b12032c2ad00ca2bac445c2bd1b9101963f7888b00ca23843c98cab2672345c0878bbc91c33734a7c8d6c91170af45b547ef95062bbc53985af15890a4e14982ce8db71d1414746478c8e2bda1b3c36706ca361a323cb050a9e2bfa2fcc6c118b501ee13e80ad00f617e231ac0b506f101ee056807a861b128c0978fce80f72b5403d8703120e222a03dc30d00f6194c44587a70a460cb417e863506f21b6c834463583d245f2186c07b11c2222a03dc88b00f61c0c483407b911608241068653061a1fbc291827b016a0de409790690db6191c31a84ef00f51b6e09782e10db634ca3f7c7a70fde1c32487cfcf05c234ca481c0b3005d0ae648182b915da0aec56c490b806a00dc7a5488b84f6222a102c1fb041a0a2410248fb84860ca4a2746ef83fe1f1c0fd82870416095c37748f1857e35aa445c0b5015a10b4329827d06f22b54960888a86bf3484693835f17690ae615e82b91b25234696096a30f7659bc1474417882e493a404c21f0652086a315c243065215ba2fccc790486240a186c1f910110b8e00a813111fa03ec186422d8c560b8c2fc9005045a4102463cac51a4e0afc69d488ba802418a436d55b042e379402b845090432a5462c845b18ad033e0678962902f015c22747dd86b62f0a3eac40928a215323b9c77314891ec669d8ac5057a309a3d5cac508b634e22a6c54d20c5005600a94328eef362c6db82bf15c91cce5648d29057e352a373d38f230a1acc9da469591fa0c3203dc07b0dcd19fe3ee821a8c0f19fc30386948dd3148420046e7a0d236e45e985531b650f0e2ea927084a7094c1e146db9a7a156c5da4695a0e641f233fd0bb2d2641da20ecd4d0a96351a129c2530cfe131420e467f84a6205c8aa45498a9215546a942cf859e31922a0cb6318a2019457243c3a2a60f0c8ab84a722d905ce0b985408ccb2fe42a78bf28cab1c9c35e4647ac0e339c8ff45478a8e41a231acce7272d18ae7b490bf045a405a303c4c5095a42b22fccf6905c63d5a1b3cbf906ce2f122ecc4e724020b822a6c67f2149151e36d90ba893b419c85a82e3207907660ec82d4883b12bc8a64409a0c642941768f9e86971ba431a40678c460d2c03382d888071ca42a343758ab62e3a159cc45152a0acc6034161888605821abc9010eb109ce01381cb02c2033c017426b800e568a047c08f0dcd08ae00b8ae08227176c9b3407f81f6183a023c07f0c9a011c123811284470dd42a64113808e08ac18e40ffab8e1a3a03fc0472b0601fa023c23f00fe011c1e385c70d021eac05480190c9a18ec135841f1545011e30580470446044a023c07f08de01fc111860b01fe1bfc76882730f561a4c6c08b530a421814291812f008e09dc1ab85f9093a10241cd435781521bb2023c5f300fe1eac349860b01fe1bfc6c08b530446011a139c0a9154508c630391f084470f1c03fc2310c9a088c03f82470f4a02a400c843327ea1a3c07f870f0cba1c9413983571f6109ce03f82470f4a02a400c843327ea1c3c347865d0e4a03fc1398357aa861492139c07f048e1e9405480191eee10cc9fa870f0d1e197439283570229088e118864d0f4a08c49ef930d07060e44445807f048e1074054801908664fd4348868f0e1e114c32e87250c8e088c13943178a4a100c284423180fe091c003841d015208c434a81c302b60c5c7bb8c0684631e9412380a91116485c0da81e7026a18ac2ec4223845e088c1188f6c8bb34c341ac8247000e02a47bb8c01181e2c6c5458b830272158c436810f0b5e4e9447d8c1284e723442ec8273062a30d461885771875191e3d2921703ce01fc9e5868f06ae091c20e82ac8bb330dc615831516510a36a0d8665051910d625192690bf10d5e05480190cba197c36742cd86961cca100d565166d05e637083568247048c7b3407f8f4a02a4305807f02b61b943ea81c3026a0f3203fc60b0152208430580a902f2080416686810c9a01fc2ec8aa2859b) (ReplayFast.packedGroup 6 0xc7c1b882e71d9200a2071c01101f218e407142a98dc60fd2071c30b01c6225a015c26300e6032c07282a90dfe1bc4160802500561bac2b8844501960d3422742c184c60b040558263055200449ed834d059d0d5e05480ad0fe610c21a6c0ad0b710b3e0b284110e96248a154c01104c608f49ed8603059e01cc03880e5069a00bc056812d000e0aa21a6d6c309fa1cf2167c0e501961e3413180cb00e2039401286eb00e6182401583572d9e111424594490872098c06580e500561bac11d9383069a1e0435b82ce869b098c07280250dd600ac9ed80a9005202b4277834c86af1e0c496883a859f10644a1429385260b3a17ec07d0b050a7ea278817043d08166628aad08b6330a032c64b00c905de5a395f914e504f639c8156818303041ab813d0e1602ac217807bab7201ec097413d861e030419483570a32081409e93db01d104f605693db021202a491b80ab26a604bc01f8427085e56e4a47844d091605dc03d850b06f214ec09e829f05fa58a41de964a840b02ac060851906ae4f6c19485350c7e193c10287530e9a00b42a24205815a4f6c055935304860e5c8fb8205271514d605687c08a3303840604473969e34e469e95d5278a34d21abd3db018200fc05680ab01c204ac097948f09161624468875f04460d5c385800709e612746454357815244fc14f42b189e611ca070c03f01560382074c0ad015255c2070c0e101d2078a14fc0071989030615882390a6a4f6c30186090e160ca437b87070182059405480ad053e02ac056816506ae088c39b93530eb2146400385d919151d661118165084a5adc44784e524020b84aea90688e6f02b421584eb0a311b162dc96b9007914667e785188cab02a4470810f122914d69ed852f815a0ac437b87c10d8a22e2235c007196a558c67042a993220aa444541ed83da032c23580ec80130594537884707a2002224cc79d0eb2195400442fd9a722ed46938ccd1a6d0ac605582b127b60bf405680a9048656c41fd95710f3a02a4106882b0a6a244a1fdc42f0ebd0bf615880ad27b60e5c393879d0652090c23c82fd0a5e0fec43883ef05aa20aca2d43fb856202b49ed83970e4e16e414e42fd8f360ac405693db072e1c9c3ce824303f24d4c9c5808b2c6a07341e8875685631e6c48282b1015a0bf40f58325078a4874907824326a61dc4a2e818506a90bf605682b1120a1e6c17e8223048654fc39b96e107f6126427380f120cd1266054842f227e139442f906685fb1be43848329015a241405495710b721262158c9050f3602b41d0824305fa07ac90e82b0920b02b44908904924702b41d04921815a243e9ed83a089331264415490585c2234a3cdc42d12090ef63cc879a85630ef41584905a7b624120b5c16b049d241623889048cdf09dc33749058486241405689212e12211c00480ab0856088c275906701e205ac48749218156142c0568453061e14ea48cc847203124160568904922f1df442c882a920b1f0445cc0ab1171238600389051731146605488e0859b146416681cc922b001c0548b2e83831d5c86b81c0827b359c5b2813d16a90d36003834c91c3001c2dc8cb119aa5ae41548c7c8c5f001c31747598eea1df43ac47dd894a12ec8ae47558eaa3eea1bcc37924de0d7e1af88e106e21f72489c1650ba60d5a486c007197922d605488b4920f43ec8e8429b85360922482d5ad17490d36ad58cd483ef07dc1a680ae91df410c860405f83f2017c0174437a25a44f47be90cf086e43d2476c165120221d22bdcca7197a326465f857b19812386af58bc891b31de499948d5800e540a29dc00708e50e9e6448bff0576324a082c493184d024e08280930a760e9a468c3a111730e5c39390188d5b2e8435644a19826156460741d383a2074a03fc48500fd0df6b6e906a86c70d8c1be8c42838f071cac084a08a973034607854b1825228e7a988d504e2591a0b5d38d02d51f8604f87ba8f9316e49b4884e8f0b08249c1472b8f0a4172148d2c3070a0a4231ec5630ace15a46eb4375921a413a149c29306ea31c2214c4290c9a0192310c953126618f230fc479043d1426098941d0a1108ce1198f4a8b47193432d45499266188220ec41d0a92355c2a78d50829f168c0a743418e560d022ebc1a50fc116a601585d686df0dbc6524185837a0612219c5a908650d860d287c88517187c14541fd83fa0d82445c0190152269a244c1c309110456189811481871aac061416f83f205ba17fc1f905fd1b263d486c88037006c348425d83f60972332c45311b100ce0fc80328aeb037c2ba4133807e04ca0a7c1fb029d054667481510cc9107620e8d488d5b338c66e855317450e966e983a50d5921b655a8aaf1566116466547fbab6256da3f7c295083e06f493743a588b60e921b7c36f06c60df46bb47bb8252049c01747b1845656e23d5c7ab06f60dc465a47ab97460dbc5e6450981ee14222efc5b9083e213a24cc06703990bb60ee849882070b54169810324c10ba6003949285170a2cacc42e785da0b9c2ef8f9685cf0ba41738faa85db411c82d82ed1f290c2e82790a505d2418a108c211061515162a28242845b08b4b2344058ff2112c33484048ed71eac69d474197b22f542888b0e8d7346243b0886c8563057cabb82b0896f3fdc8b784b722d119be97a839a8cb710bc03246478416))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb40b980bf036e034c22541b7a80258dc0db854d061646141938329056506deaea909e82871df4a6294ba8227015c26d843129ca00440cc81930032027c3dd8739007e137c0cf933b099e137426881130b72100a089d40102264fc483287d5112a06da089d4bb0a7a0a1414e925d2cea10da06bc03f0285015e21180110a62137426d84d1003200fc06b870b0e0a1bd402b92f701a6044c00e8b7309be16e42284113803200fc13480f7022600ba134c011007e127c0a1c0250227027c09540d3803200440da81c3010e034c0894057802210b400c860b0bfe1a143028047090a013413480af028606d40e1808700ae044e3dd8112828700448d0867f003a016c24f40d7885a0fdc3d881992676064c008853109ba136c00c803f0ba6146406b933d07d649740a1845d0c4e033c1fa41438032022c0178739008e09143fb40d789ba0fdc3af84d10f6205cc0cc933b032600442988019007e1be438480d7011600bc39c8143254a05c6121832c82871ce40a1869503960a2c16640d789a21ec41fb81992676064c28f8523002214c422984dd09b6142c00c803f06c6021c3a280cf01ae4bdc39c82750ce205cc0848f3d06521b9c0b8837c86c7146426d84dd0ba613443d8817307ee066499d81930a3e148c008853108a6142c00c803f0212072c04f802f11fa1ce43738171090614ec97b867106c63cf41be4363861e1d7c28f852308a60d8c29a453b908a11421b1c75f0a460d8a241c75f202608b4451848286c7309c2a383630a9514d6b238c5718b62c94629879309010df6187875f065a012c110847508e64024091872b006a0df228cc7b10022006401f809f09bd117600c933d07d6114431383f58a924bda1bbd147227a44d489c94b722810726008809f099d06de64a8acf056e3562076c7a50e210046008837707ea07240db842b01d90fd61fa83b3075a02141bbc51907ea0ddc0e48779036e1e1c29a870d047a415c22e4535807e510426d812f28d252d498487c68a330ddc56d944111bd0fd63c58779287e182c28c808d07e914663e381ff033a5104385804687eb1e2c3bc8693085600421bbd4190021037e05480de86d7580c02983f486bb0324076404b86de012c6978c9506ba3492025c73500960dac1bb8d1e82e305c4373834e817f1c1437a80be80933d64825804920b5141e060824889c7138cacb8b8689c7043c53e408f8b82023a250c7a9064e138a1bcd34511890d2e34f94a8811b193404680a9003218ec497408d811a1a0434385a10baa10bc1a5408d8c9a0ecc3e381ff075a182c046434b84a613844864303847214e214fc147088100ee01d9192833b008403e41618b860d2a068c19d02c2239a046c8e915450186131832700560eb40038671111602a42dc80d10d121c04230870b0bfe18641e4858b06f255a47af8f610296169c279937f053e122c0309213011a06cc058839f2659034601585b9060500ae2dc802b17fa1fdc06891a10bda06d490c40d184c6186c4b880d104eb31e418e40d1acda186c4b8802b085a001c6038bfd050e0ecc3fb93cb25924344068924703de14fc0e540d1800e0812015c42d0c52001c05582631736109c015861b27623a5c90e92d90c5e304c6088c050c2e3032015c42d04c609d49a9966d116a03442508c79005617ca068c5b9116a20ac0f580d08943001c58d82630b7220ac0f580d92cda304431480ab085a109c2178b9b257610e49a684a103a2302460792b70ffa43548a590e1114a3e1227ec4dd299d11163658942875f01f402343958d9625021c9c93b2cc906865a981a083ef1c9ca9941a1888a0ebc9a38cef0b021e841c981a10ebe4cdca7580b50e0621440fb81bd23420f6a1c9d34708e20e541c9444d8072039c2b643bd8eae0ef43918721128511162169346883321fc1f14405833e1d7a1fac24104c50ebe05a83ae877b0fac3ab42a182ca0a821d7ccef0a42001c3d0819f268e10b43ae872319de1d7c26e88d929d64cdc0c984710032118c2c089530dfe1c0c989946901ee1a7420085f1041a0e761ce8c0687270e4ca92439d8442098c9e54399a342213a1bcc92f108d0d5e9f0847686870eb401f81e2859f0e7c1ce8398858316742cc94aa84df027c47e42078b724ff442741558cc656da0a7c343073d0466195826e81f3067c19c40ed84c603b204dc383020901ce268941c80e30c9c08a402b8ad625c2010c263047a01cc03893db00560084a0780ab08ce032c21280ad0136101421c851f09161cf401794a702c9037e06f8cb68057039c01540e38b72081a06fc0a9194100ae01582630c124f6c05480e30022037c2d98165034a577c208874b02aa1b6206fc263047602ac07186f100221bec015860927b6180c07c832101be1b2c4a9891d0bde141c1ab827f0b71037e00880df04c601c403980a90db21874a86802f023215d40569304823319bc1d040f984c602ac07186f100221bec07280df27b6180c03887250da6053c34d80f9294e0e6c04c872f0bf903e606f82630c1208ec07186cd0bae4f6c054827f2ae1038e055802b04c622ac11d823d04c64f6c05480e301f2592cb14880310aa02b404d831f021e0e5c08c83af00523e5207cc0e501be03e4008871a81f3098c9ed81bf015a02a436240e38136059407280df04c64f6c05488f301c6592cb14880310aa) (ReplayFast.packedGroup 6 0x12661b18498859b0d8c16644df86c617d214dc3630535136e1b18882838f0d8c0e3426986c609a21e1c36307850a661b1829886a70d8c1a9428b86c60a2a153c363054d09ce1b1827280cf0d8c03344d986c623fa13ac36304e905fe1b1817e842b0d8c10a44d186c618e2267c3630cf9130e1b188e6897f0d8c2f740c786c6031a1dbc363076d11b61b1846c80d30d8c034449f86c61cea24bc3630a510a761b1829c89130d8c335448586c61ce20b7c36302dd009e1b1802689070d8c361447b86c61af2239c3630d3511861b1869888bb0d8c34142d986c60b6222bc3630c1d11561b185da88970d8c2ea443786c61682218c3630add10861b184be88230d8c23d440b86c61182201c36308410a261b18410850b0d8c14241e386c6078a0e6c3630399072e1b181ca849b0d8c14486c282a305449e4824d1bd615646f341ef89b24c520ebc00718f62ab41558cc483470d947cb418d838657c205fd247078e0e1c0f79579260e52540d0818d0df2068c2dc80be83471c0c1958327070e07bc9f081a10a42075c2858007034632f42bd855119810fdeb4785d682270d8c08940118022098a1fac58708ed0fb6279847487130e2412a827e87d70e241a743df86c606941f6860b0f1e1e94331870f0b420294106824087b3142c981425784124d7c12b8666879b191c3e943b38a3e241a0fdc663243207ec71443af8f3a1b4c1b186e30a3e57ec388802101810eb60878d32836f08840db82bd2e050eae110826318f1017e9ae848b00bd0e962dc9525105603a21cec043291d09f612a827c86f3147c3eb434f84aa0d3c0de837886fb082c36d437796c62c2408d8b1c86c70ecc1d680e886bb02a41d742f38bca149a138cfa904e23e420aac35d20f5050e0aa82f3099212c48b5407980f213c43764125828604921aed01f04e24172190c6e309e50c5e0039435180d00a63be849729750046008802882670044099430b86ba4aea070c01101c104f63c3813c80cf1dc403342ff8022140a171c3b501d1075e3d091ee83a7075c0e940098152002205bc03f016e0b6e0cc80110e3d0a9e4038316853318ac124428b898613aa0e2c1c5091109ee1bf874284eb1724190426b8816498a134c03f09bd099633982e2846f23ec12441fb83f61b22114c5e30b09019e3be8066842b172447c418392a640620bbc5130aed03a6074821515aa09ac326826b016a2b541e6826b046e060c56a83cd179208a487784531b2a14b40bb418395aa0f3413580190c96060cb4085b50e06360211bc7e71b21085613583cd15aa08dc114826b079a2b5400c87a507da099410a817684cb08a413583cd15aa00641328aef0c96060c2da80b521de0ca42858a8308a64e64569426595aa0f34305801904d60fb43d2822906e6099421993fd21de197422982690cee19ec2aa850b05322b92134c229063e05da132cad50c9a09aa12ec31115a508a6b0f8ac4842b09ac1e68ad514a6077c18f82a700322b541e6826b042a342ca03882d111a1e54305865f0cba19846808229046f1f9caf94229ab92142c289870d0e4a340a10ac60b0c96060c2da96650e061d5a072cd391a62215422b82288117309c67682a31589002613d821528d60394010808b04d20024010861b03f61d4c400421581ca09ec327821504c602ac487421584f6022c2ce80e5004209a41458263046e186c19483ef108e5ae4a4f826529e103969d880e50c3609ec45682db13ce06cc286864f03ca0e5c13a82150512097213ac08b04f6186c45682db04d23e34184858304f6039430d88ad05b6279c0d982750a190b6e0f589e681cb039492180e505fe186c13d88ad05b63e340458269061209d42c1430981820cb217fc27b262e09a415980e485b70394327827b04d21fec10a931705671c9c43a4215852a08542dd428b80421c4a045c8ab05164ec41d986530b72585c393829d0516585c39393b10ca616e400383b301160a141ce408ba7620a2c04582748517022c072d3b1076609a430d827b12e2141c015408b84f64ec4145826928d6173c1d980c903f6585c04580e485174ec4134861b03f60eac06486530b720a541138021116d09d61d982690c360304124823f0b8e0bfa072c26301ca249c4798029039605042808d7084cb099401282d484d3173413d946b03f617343ce861b0e9224cc7c688ca848f2da4b068a72845b128c43542038406091a0dbcaed1a120a8c62c4173874a11542aa854f0c82376c22c8dfa82ab0bcc25b41438e160232089c28508c2160a069c52100dd02fe1cb839f075a0eda03fc1c306120e1202bc03f10ce015c26e8019002200fc0c9819f03324cec04f84cf09be1eec39c94e500fe1d7cad887730c7e19243278403280215f41ec87210e4e1c2c4a187d52c76309a03fc0110332064c00c809f0f761ce40cf933b099e015c26d84d1017e011c03f84310f4a1c2c91681430d1901fe26d80bf002206640c98019013e1eec39c819f2676133c02394e5007e137c02b84d1084e05cc38584db0c8a1374023830f09a2128c00c81090a3e1be423980d30b4a01fc0aa862b265a31e4159407f8f4a16f4b8a8671003201fc35f854d045a1cac44983dd05b620d402587b70bf60dda069c6450ed20f7a05fd4e5002206640c98019013e1eec39c803f09be067c99d84cf00ae13742688113084e)) (q (ReplayFast.packedGroup 6 0x159c0f680751b51002e0058e0b007200142b48565008a01d66d584870a7a369a022c0011c82000c21f8e43085a3944298926a8073000c2b485670ac6118a005c00109aa3902002c001000a390401c84d5000a391c25385670ac6002a01cc0051c8e129c00185670ac6039c005c54b001500d601f801f0256003e02e801f007e064c0cc8272800b202c2b385631d0e129c0028e11006a002e28a85650ace21cc43b886110720f8c23e40058002039cb688e748003000400282db095e1ecc419800f00161d9c40f8837079612e440e400b8002001400584ae800b000400285690ace00e403a80931e5e207c72780e701fa00640f783f3008a472c01741ef8002024c005881e812701d4002803b01261f7ca1080028127512c005c00f05b6104c211800a80eb003c00082db00ea3cec04984c71e6d01d600780010982024c74c400f800207bc42e8ef106d6512a000c1ef00ea000402a884b1082003a000c0750846104c16d800100171ecc41983dd00163c221eec843109a15a42b288570b1e1032005cf0f1e16170c25c83dc800301d421185690aca159c29a840107e60fc400580010b1a0f84419883f081e38740c88eaa80eb104c16d81ef0ad2159c42e87670fd6170c1fc80390042207425c83dd10661ecc20083f3102a011411d807488270b6c0f785690aca159c216842710ba1d9c40e87e90972104c2c7858d081a46a41f844138ad215942b388570a8a0fcc005840e87f307bc42e88370b86502429a436b9086213402ac42d0846015477942db85b6202c0f7803b085a108c7798ee32d82212c420944b07f10b6e405836b0b7e0b6ca25436b8a763a6216dc857084639ea0f7c005001b00ec2e896b70856134c3ef4005801a00140f7842b0ecd07be00280f5808207bc01d4005801a001401d8eeb05b638f426e80f485b70b6c00680051dd621742b496bd10c6210429d836b1de2039c4028e1886d714ec2008ea90ad23bc44028e192d0a0daa16dc005094603d41f284b11ddd03d600680051dd6217416d80f510c621042008ea90826154470c44138076159ca1683f98dfe3bc216dc1091d8203ec209400d800a0034252881d08563bba006c00d10ca21344318841000a15a4007842f08561fac40e842525021fa2007d44b09763bc2006c005007615a42b285672d7a11fc23e800f001a16542c983f91086213420a83e528320b6c42e4413a6260f9671e842b000500162b485650ace0f94253841308fe11f40028548882715a42b388630f72210441c83f107e61634a5743e587ca12b479b83e5095a12d4251841301ea218c42084c48827104c29a87b3106653642a044139c4e393401c8413269e203a209c0e7071e13f21f2c3e510661ecc43085350802512cb5e854e87cb15942b383e508250f8e2c883e289fb13f401d43e590c6210429a840107ca512c2a7c54f098b512c200803b098a1bfc727881f1d6215460739464898b14ec25743e590c6210420085350076024c2a783e50dfe38aa1f2c0930076131401b809310c6210474c8401032210b41f28eb28a9f388c75781911e751526006859122920fca2a0c53b1e8114fe381803a8a7b130425c8e4c8a771bfc01d451ba33e03d2265c7a70dd24a7c09744c989625af2231cdbd08c636a2262c6ff103d12ee20085351d52064470c44b3a83200ea257d44b0a6a38aa209c47d08fe164400283e281eb1a8c07a8412883316fc1f140938a7e4ac201dc03b0856202a01dc03b1cdd0156b608ee2807700ecb588ea48077015401d80350aaa024c405853d084610647a185491e15106675285c507c620e44408833107e14f42b2856308321574787873f2d9a3b7428d8eb88127015401d80350a7a3a9425784b30996154443096cb01263a7a259c055007600d475285c50d7512be29e8ea51c9a10647284055901614f47528ef3095e3bba01dc80b0a7a3a9402a8ef31dde00ec257d6bb05b7108c771403b80aa386477785551d4a12ec26484af1dd638f401d8ee680ab15547528055098a12cc29d96c71c4e3cac01dd3950076014402782da80ab3a4c29e8ea500aa00dc20c8e2d0a7a3a9401b84190aaa15047a481911d6600e42b58efd0a9e10022b5c5552651150601c8ea5006e106429e854126523bf202ac5550a7a3a9474f8e331c2248ec9ca946510fa015472b87b3080239d22aac80b0ad2158c003847108ce02b466544198b8a10622a8c5350a9f47ac8e340939d4a17141f188391102202c2a4923b1e563c2c77d80931e6d106620c923a8a9700d401b8e0a8997132c2b3856329ce054c72d4549a55e5b02210c5690ac618f42438dd0880315a42b3956080ef108403b409389ee10fc200863d0126160401345458ad2159c425883f108220cca5783f28a83534c29fd1eb2895057629087a702b914f6216880a8a7713142658e4c8a6b15a42b396b28a632124b6043a7800e0e9a297c157097914a60878c412c3230d2076c11d0dbe03b2293c0f12aa51466056890c893f121424f4507807e117225bc5e919150e662dc8398828712dc0a192331f550fde10683f6838300641218e5503810cee0b3833a8a0734cc2a088a6896f050c25b8fab095e3fc2280c38b04aa1a2a1b1c10f1f2d0c261b18308811f0d8c04740d186c60342226c36308990a861b182a081c70d8c07144f186c614ba060c3630181) (q (ReplayFast.packedGroup 6 0x10ac05484d5008d040e23296a30856142c091804729f6040a091c0a909aa142c23296a3085600d404a8243024500d6232842b0f4a02a400c80348247142c23296a308de10ac01387a500a202543d280a90032250463c86d50c19040e5a19449008d025638094fb008d00d604a85ff0c0a1a1493286a508161bdc9ea8729003e118401a828a800300045c640b78c6e24ba028c4370d521984b17404fa39a01449ca804f016d03d6054801927aa15c420d93d50a0a070cb6c40f3a4021392071c0a90032112c2db87290c46480c0e340d7844a3e3a068c58103e1031e054801912110196140812d12210156aa8812302aa0b1c1388f96808749140558019008602d4032805504c6031c2c187010a661fda063c05500ca02d402180ab248a1c0c00c87f70dfe03ca02ac065016a0152062c52f09b101960628065248a19241ed405384820924029861e818b019402180ab0b9a1d243a780190c7e1882000c0010a51024e000853680eb00049d240678ea21d2c0e6406580ce4ff403380b5008602ac00c92450f3a1b4436581f700ca1c8c48083f7109d019602180670156125c144960a808759ac0558043248a019442740438086019e05a85b8808702d4033804300ea4d8410490d70ee60e3420f406780ce010c03a80ab0032024c1e883b681271e741de4067816a01d43af80670b4a08343f78295230a09b2033c773008601d44768609116d0196324807501560064118879f22e5010e0218649248a02ac02180750ca60ca400c884f0b721e7431f864f07a2038c1db81cd0b4a08343f780670205010e03a80ab0032019403a80ab12321be406380d100861e7400c80c50381010e03a83290f3a024c2ce82d30b36034495680c7016a010c055924503420ba474b8007258221b419740d1816a01d40559245040d031eb3589190df21e740498075015600649228cc9040e16e414e84030e421c8c1fb40c5841a137a049c7272b35021e24282428087010c20240658c12180c37b84de80a301449ca4043885e02ac0328075248a19243278043010e23b4106884e810f010c32780ab00ea1dccad888ed0c06090cb6885f08087021c093864f0c7e192421780ab00ca010c03a9245071a066c0ca87530e9a072c049805b0bbd024e00c93950126090c4a1832912664e3c0e240878c9210bc055806500864914043838d002a522c1cc409384720c0423c938f029216dc49984fb1001021e217864901560194021924507320accb0b4043810e02d405592450c92010c00c947b104e213a043c0ab00ca4914324952481030a1c0b74075816a02ac922831680ab02ac92286490fed01162858878807b0c3c003804500aa0744088803d156645fc2ab85130af206a4443922103160d644549335155500f60229707008a0ca4022803d0152015400380750efe32ba03ac007181e338415d8cb4807b02a42dc83a7137200f202ac045000e29a4b83800701522d042dc8b35122a0aec4dc8b1a808b128c187800700aa011403a8b3f0aae29a40c0800701522d044b382bb110e2cd491081eb1616058c3d48359078901d6003830f00aa011425185b900ea2acc0548ce105760a9465a8c7f03d620ac00494cb0f520f1434b86f90dc61bdc4b5954e80eb04440e8917f0aae144c0d48579110e48840c44055861e001c02a81d1022201d48bf85570a2606a409c8579154e221c910818b06b232142d7877f1946490c64b4075800e2acc00380a90222128c0c085b9025e3244195846b0f565ae47cb822707420e5c2788727092d01560038b3f0aae0c3c0038a6901522d043cb8967112220bc59895cd06562cd2022cb1b181e5934600403b8076372c5ec855b1b6900ee42d82b51b7100e601387a50da202a400c8394804f10b4013864d0bb9009e3d280a90032182c2ff808d0d0210bc38586f50b2e11ccb0b80c706ba01fc8d082f2801b1c0c30340058b9210dc2db4003832e0342000c0031d1a14ec0008e751016000c7468039000a003401d85690aca159c74c8e871d26009c2568e33007e13746d38a1b1b6236cc1fe843f05e900e601c800d00c6000c2b38e8d1d32399427b85ad046a09146294005800a03d47374039800614fc746400d801a3842013c4b52d7e0f2a002c0030ece10ac7754003804e3a6401d8701001a000c00284c10212142c2b285670d8e384428b8b6716c62d942438e86804f0034001802702a63842006c00d1015009e0018005098200dc2b385631cb61062006c081000239d2002ce6f000610ac40e8569085e109400687eb0fd24a048cf84c88007000c1f28003000a0664013803a800b000c06b803b000a009ea0c885d007e00eca0f948f1dce3b0428d8054800b001401f803b0ad2158c0cf819302ca009c134941f08ba12cc773885d1dde110c25284cb1ba100160008ee108561f12001c03b000a000c01f84d7008a01d401c803f0076135c35492710016006407e9469005d00e601d84d70d5249c4000803908a901d60f492b4808b00ec26b80fd00ea01140cc917880eb00ec26b86a924e2002c00c80fd281a00fc0008087019e00bc210805909723bea022c03b09ae01140dd8132808b00ec26b86a924e200040e5803989fe39d2005c0fd007e4ad433981930332028c06281450395000e0028003001600e429e85650ace158c6de81ad1b8500e607385690aca) (ReplayFast.packedGroup 6 0x156110808b00fe0a8cac68a72809b00ac006804d0f524f7c38086f70e160c9c05484330442098caa980890006162c32880e50166015490080f50e82043c08d84e516c5015645380dd02a629ca026c7a927be1c04302802d025e37cc00180a900321a4c48480b303fa1242006c22104c61ea400693df009a0c9c030870b00b200b4097968d015a01546ec94010ca1016602680610e02088408e870b064e003413180590112498c03585e52d1a0c0c1c082c1003e08b403c84eb0a0501e63d480790671022606b8f4a80b30134030870104421c2c193800d0f524f7c1318059077e03cc69d88a70c62054c5b54059809a0884193800d0f524f7c15e82a500b20ce403c807f968e2eac0878cec80f30d3413b89170f5d016602680610e020884385800d0f524f7c13181f300aa162ca00865100d60b040c7805880c300343d493df0442098c03c807f00c222ec1198fa680ff02b4006407987560134193800d0f524f7c110802d025e085c03081eb01920d0a030c04d0442098c02a92c92862500202ac7a900aa11dc1dd93e080bb04346e640599a760af4562404d8442098c3d4804c801b088413187a9001a013697783c700b20172006c7a9009a01541dd82210b72098c0068c790e16235c1fa400d8f52013402a83bb064e0884131806108ee233c9f0800d0dc21b7c0ab86f30dee0e140ec94691a310036026822100c211dc3d4805507764f840039569119e0c9c2dc802b04c607340af807907ea51a43858521043a3d9c7b283c30b3219d4a0a800d19a901e63d48263114e1c0c2c3406188e21ea402a80d908a6001c055842b01c22e6c01e80610df21bcc275851880c316e40e6891709e9015692383c503d611da026c3270442098c003804d25921944931921d2ad23d7a026c007269a246a015c22104c6001c3d4804d00aa01e4015806100fe4fa448d407fa59219442e3830c80f30154026822104c61ea432d8061a5de0f1c02ed40106e9015632680a9009a088413180070b7204941e3814b06e901361108055085201343d188e280ab088413187a900b21a249e5404d8852088402a80611bb20f440264059a5de0f1c23b405584421be42148061017e01364508e788097000c3484047801220aa01cc12f03ca141a01ac4a3099e0f4a00ec4e306ed00162288761115d000e00180050f4a009c3e84003800a11bc21580030f4a114c05480190c161a1401a8039003a480c09a81bd036a113402381130dee0f24057401d804e1e9405480190c0a17fc026860b04c6044c3bd83c90e5200740da83852432012c2c1807f07663434292805709d1012e2ff860b061e1c2c27c804b000e0fb201cc0270f4a02a400c86050bfe00143058685006a11bc215800300721c2c20586f70b3e0f2439480550162027cad4805d04c6016438a832701d10176270844b05ad0166305835304a6149c62840558032102c394804d04562dcc418821b00aa0b641cf80070d5a151c0448bfe80ab0c9c5514039800a1a14215860b0c0a17fc3d280a9003200e414286f5079201441ae403981520bf201ac6ff0e020bf2002c42b004e1e940548019016a02cc0508433006a182c302868500721c0400282150de20a2439680550f4a0b2c305826b06b901563d282cb082210cc02a8290807300e401a86850c16028405980b508de108c232842b00060674305802700b2017437286f724c6011a02ec7a5015200643028433009a182c0e685970e2256a4394932704fe0e6c25083bb24c6038c270825302a2022462840598c16009c3d280a900321814219804d00b2165c388805d04fe0a44193839a80bb02a400c8027086618143d281cd0e52013413b8259059a24bc35884e104a605442a38d3280b318140548019129609640bc4039804e1e940548019006a1814219804d0d0a182c05080b3016a10ac38582850dea0f243948039008e014402a821d0e2a05fc13b92e901a1015621987a50152006447e8e3903f60b34b024051843209ac09040398c16067201ac0a1016602d4237842b0006114c01a8039004e1e9434780a90032174c48483ef00a210ccb32865d03061f8c02a86b501d2195c6f283ab184e026c1704055855235c2028c0a90032464c2e9948f123d00e601387e3007100d601387e3006a00e607480a90656582a01ac0a90032009c21987a50d1e1974392966503061f8c2378003006a00e41938d9d115214941c19362807337941d58114806b009c3f180e8803b1e9405480190cc64aac8d08597015d003e34a832c80071194093801f003a02a400c8003262609a401640038246000c381870b085611942378103024e016402e801f002602a426a830f2d46009c3d2800f09ee147c2778039006a130c3478c79048636046348c65164e30a42d78b8c807302a4194832700f100d6013875f085613bc237845318f205c4187832b265e2d8c61a8c650526138cac9400f8246000c3858465004e1e9407f4003824600d421584652d46025401c81230de61e9402884230206049c02e801f003a02a426a8027003204b45e091370db23dfc2af83ff153e4b647518133030202d4001800f04ce0152099c42b08ca11bc081812d2d46025401c80a909aa157c1218293215d04b621584652d4602543d280510152009c00c86d51281015602a84b6824f009c3d2944524ca1a3a091c4652d46)))) (q (q (ReplayFast.packedGroup 6 0x182c11085e5043e16c40128017000e00bc2e591950b12017c9d99401015a246a017cf95005e4d742768f5901ba416c82491c7106620f443087cb03ea01b482894270d8d00be01780dd1eb100be02490488053007cb4686090052128c00b91950bcd00a600f85c90946179410f8017005207e4017891100661bfc03387550df60a24037872906a500ce2e49194805f128c2e480170d52465437f8754805300cc03c805b0bca00a430592e5043a01440a387b50a4900a601980291a6600cc01791b100d63e5402d803502ba01a4b4681490c12005c08091951e9d01a68d8802f006a057403c805b03f204fc03f809900d101fe017806b2362047429c843480d300a40d993d904122a4a01ac033005e01e4035802900b646c40e181b303f201a40a3813f0a4a1284044803500fe03b2044c05b027e01e401481f90a7201fe1048099152501a603f8033005e01e48d8806b0052016c0e181b3037617940fc968d00d218243df86df01121adc3948901083a18ca044c0790366016cb4693d9006646c40358f9503f204040a48099013a023203fc03300f246c40358f9500b6070c0d981bb03f20c1426882d505a201a404c86b32636588c046403380b601e401985e5043a04fc18281f901324b9401495cf18ce02cc10940338c1601e4014805b036606ec2f281f927b200cc2188a93027e0262019c0330c1200bc03c806b00b6070c0d982090f7e1b7c03f81c50ee21df4236407f86a21d1a019c07903664f64304860b032200bc014805b0386415c54982090f7e01fc35a824f06f200cc1f486ee80ff1b7c0c881b30386182482b860b00b646c42f281f9038a1dc448086112256148c28f876b029205b421584470662418a017c02900b6070c0d9802f00fe0644044860b00ca4f6482b8a9281130194972407f983e00be03c805b036606ec017814702825a3403f8068805f172403c805b038606cc0dd802f2d1a01a43df86a70512016c017968d00f217240e181bb036601a43df86cd0dfe46c40d9805b005e5a343ba921702920404305806b00521d5428c8732805f07e409f807900b60224050802e811302cc03cc02911a501ae01f805b01ee01ac0fc802f014200aa035c23b01ee016c8d881c3036606ec0fc806b053600fc17f802f0386468405085b880d70c1410495cf01d100ce14f935c805301ac11d860b00b646c40e181b3037617940fc8029060a134490082d5117e0b4414d81490d661abc019962304aa4b0404c93d50a3e14840978477280206fa019c06b005246c40dd81b304760c1414d805b0bca070c268803302d60b54357859d0b560b4445f81f908824f6439e93ed0c860cfc12d82e70646001c01785a7208e04a411140338366070c26882d50d6616e41424029a36200a41a280f700f100a60e181b3037617940448017004a00cc01485b9049a4682014d1b1011203dc00b85e50366070c0dd8025006604fc0a081010b9201ac02d81f90f7e1a9c1a086ff049a0194365828925825adc014875502f60f52046c1f3169a0afc1df408980d6182c02d91b1038606cc0dd85e503f24f6404480910b7209d4032808d0861024698991f52b720bfc369861506de411a046cf950f92028c32a408980d606cc9ec80e900ff1bfc2e4805b038608243df814900ce1aa43eb406ba36201ac2f2807f00b6087418292e5038601941a2406b8bca01fc02d821d060a04fc8d8806b23ea26ea03fc5e500b6087409f93130bca016c10e8305027e051c97291b103663e541a2935100fe41443ba8663242e1bfc42984ab20a501fe2f281f904e901e64dd91f5068901ae02d92e5038601962e4824d0d9a01948d04037806e3d72033d44f049a110202cc7dd22b612a48b34041983e1094020842b0b961f3c02c84390ff208a400c848b019d0186308828480b31f3c224405180a2023402ac0031da101463d2802725550136247802b8056001418e402b862e02a446a400d8de6019c36586d1122100163d4822104c6003400283ab005601342dc80510d7246249e58055078a06d4211844e80ab46242dc83bb00aa133418d8bfc80ab1ae41c38055258208642448349093501563128091068e127a028c04d0b7200143d486e50cae0c9cae788a90ac2019c939814e809b00141108263009a0c9c9e5404d801a088400283ab0d72013402883910f5211e41c1841680a3003400283ab0442462402686690f520f140da8055089d013611080050756003435c8219084621ba015c005001a1ea49a0400580a21ea40159217036a0134006822104c60014227955b0be50016006804d0056088402882630be6556c211800480a300ac026800d04420164232805080b34b043d483c110de21642b04051801a013496087a900560f04110826310d2014408983471d2d014600692c10f5200ac13b83c08057013400687a904420c9c028802b270621bc02ac4230d710146232812523750136006866d0cc200ae0db800d0442098c06581eb1b490036015800d00961ea402683c10056003493983c700b201841c1860501520064219822104c617cc93192e50dca573c00f802d00a23a8c342837501ca01ac11780551f2901ae7ac94c11e95018605480190442098c2dc811307260f241cf4059801a00ac001887a809b003401587a904420c9c026829700061a4a026c00d00561ea4026800305e1) (q (ReplayFast.packedGroup 6 0x35740878315027205647ca807186563102037c8c9110a206419391d105864f9c6bc406d80da079c9ec8c5080db088401c4001800225fc4864001878e491c195800100722a62000c32706560c3c5b18039185200ac1c1800080cb11ec007405f83ce1ea4a3c921924e6017c62c402f82ce0c7c0ea837102720b1417c83b90ec61d94316802e807300144294009801200e421685a30105018610693828013002403080648013196c0148009074901962d1952480c30cac01c405f800a0cb201cc0390cb600aa02cc37f06c5013e0e982ed02150136038804d009e148c381801d025e3eac05f8057984e17e4628404fad3e3162026c04d18b100d69dc882d0fca156cab94033806622ca013c37b1f2d00467a2904e801f0d14030805e8017002c9f58027002206640c984850156003c0cf8165007e027c3dd845d006a4d541ed40358006003a013c32b009d004605a80ab0326066401f8077001e02ac0278369085a0cac0108206801f02ac005800f006a004402b8027065a067c0cc933b02ca064c01f806f04de072a02bc19f0332003c99d8165032607240cc8193033e003c01a8165010e1f82013c7a5004e226434686cd0daa031a01ac51d006a013e05a802a806b004438080c10c16005605a9524801f003c008c19f0f79003e0cc803f00ca013c37b803f0332004401a819f02ca11540079469065a099440480810616590c00a400f8dee4d3c2f2800e809f013c01f934f0016015c02c85a524e21664a61819f2d6e094c078849d1a6501960e1845c80b3067c0b2803f00fe5074b7040578156004401a80850016013c1f781990326004401a803f269e530c0cf805901aa50042a6805680b3072c868829480af1d1407e80591a65013e0cc8193002200d401f8043226e1bcc37e845d28d20cb4132830b018a202414386a70746005603695248023066401f845d002a04c40278043226e1c04008838f033200fc22e8015009e010c89b87010022002ca0e8131226600d4a61805701aa5004078909c80af06640278043226e1c040c982988023067c0b28193033200440648298809f00540cf8165009e0044060404f801600fca0e81312266067c01a934f2986015c027846901e21272027c057001600fca0e819f03321174a348035269e530c129842f080a580c47a8847298a013c06a823707de123202cc0590c69015e0cf803f269e153401a80b505d100d60cc803f08ba04c401a80271b41002e005870b0095002e05580b50015013e0b985471161002e005870b007e015c0cf8199009e149422e924700560ca412181850749015e05580b500ad002e05a800b0156015a005c703033e05940c98199007e4d3c03980650016025c00881cb0182032407c845f061101ce0cf80730e121c2c95283db0097009c0254073833e0664501852100e501fe04f88f680e702d4027803f269e067c0b281930332201c385809f11ee072c06a80730a120634b51807f27c60cb203fc329048608dc143844080f3020c015406f8e8a0212036c19f04fd019e09e8066805f0d94017406b86fe02ea009c01306f901960d98064806b02a401a4069830209ea033c4bd09b101960e182a080c30b7c1758f9280bf3eac82282dd0689016e562825d15b101260498890808f373457782ab1a1500f609c8074803f007c07440398c9a00aa01bc1cd24a6085438840358cc61984ac0402180560caca92801f805616e44dc8035003e00dc9ed800700862e6c0548b37040233146578cc302721e645ce851900420ebc1584037a60e007e0038b37115600dc01585b92d72083441581a5003e00e426d80c08073007c01b802b0b725ae4105882b0192069401c921b04920bfc241842b008e13aa01cc03d006e079401081b3005616e4b5c89b900564f6c00384672d4600e201ec03703ca00840d9802b27b6032401e40478e0a018437a80ae807b1434111906280730114100822308e900862dc96b9000e532c22980a912365b3c053805e803f007c2dc96b9044e00ac01093db1372011c00380390402445200fc5b92d72089c015802100c600dc9ed820d105626e40d2800708a603ac01c801f11e6122c2798201195e1e641d8401f811e097c28f801e807302a46624037819200e428c803500564f6c2dc96b91372011c003804901562e6c08880372a2a001c5cd811100564f6c01e805a806f00ac11c8036807b03640038fef007a08047ca405b8152338465b8ce501be144c8ba404980564f6c05480070042089c662820101ce445201bc0071f2a0c645544035800e16e401589b9193100ce3ba91a6805302b4014402f82ce4e42014c00727b600146034025825e2d347ca401f8e4a1c4a00bc01f0bca5a3410f8029002e16c430585e503f21bfc36386fb0de209340338b6325821c940328b61097e06d406483570669005e00b83cf003e16c4b46822100523e5482d8f5920921714012802f029a00cc8e380491072036c44d8035020e0d14a089032806b41548248f9520b6471c41c889b106621842e2905109d22ddc0fa852b1aca0d2c17283a8806741249ae942709da1fd4828402f8052416c82485c51f2a03bc869801f0b625a3411090491eb2416c7ca8037068a041c82891c7106620f443087cb03ea51cc27694252095009682d90490b8a3e5407786c716c6227c1a290d2802f114c014801f2d1a) (ReplayFast.packedGroup 6 0xe61ac835b069e35fa01ac3b5118e35ac1888aed0572004c00b8035007a01b46e68139007100d61da88c71ad60c448718035033e2f6a01ac3b515da004c4638d6b062200ba009c3b52a4a0ae415f81df05c6095413c804700661e246b580131b8a05f401693e5118e48041618dcd06221e541dc882910264e046df837900da00d43bb4013876a011c0198169057e5494009838b118e37342a987f100d9004e1da804700660afc1719525057209540ef8019019a01241aa81750026240a024c2550e4e37343ca87d8808f0ed400a404595de010c541403d80860004004801b2a4a03a4466830f007700bc01940378f9a00c6128843c801b000400d80430066231ca9280e9001a0c3c0048329119a00be0368021801e005c008813911e2357a00bcd73057e35fa007cad315b200bc56b400d801a000400d88c72a4a03a400c823f0492082422282e7001e0e2c168828d002d0036000801b118e5494074800d0a021e7400c80210c12180c222890117010086a8c8241041a1b3c010400d8002006c0218033118e5494074801900120ca41c788cd047a01b4168835f021e3e5c006840711de19d46c98d7f005e35aa010c79d12a6019200dc00101d2182c331801b0ffe001c6458caf01d2198c30580792cea114c3c7805100120904285820919320c4438b847480371934000878f01d1000600094792a7a0464003801b00f22cdc6618b9b198e322c229852c8037000400d832b0f5a0f7c326860b2cca014a00dd3d903660caca9e81191e7a1eb430580191df2573c3728657009a083c355801b00420e0c05291ff2cca250423286d5054d00862dc87c3059d000601d803700420004a9e947915d635a40188bd902720c540088d7c80770004a9e8d38806f00049b98325078e01ca018c00700e64c6c6614021800254f45b44011821e0d9403a4001800e00046458001169e0cac97493d9039e51e401085732802011c51d83831a622b146908bb526e634f405e81671a2e0124464400186564ba4a3c803114760e0c0008b6b14e62d5c5878fd516d90006018804726e60cac9748383147651e40108573280211dc0008bbd17b62f445e18bdd062a19643cb82c50e3a1dbc872849517a90006018804726e60cac9748383147600842b9940108ee00046b686d71ab50006087832b27b206d4a3c8139062a45fc7ca80012c12008c0084031a7b206d40d99479004215cca0080070b72075c6628b3717364dcc14a879719325a8c02292cc8043001c01885b903ae322c6628b3700c21e149608c992876081466180210f2e51e43d48b9b259a142c19080368063011c3c2935b007654f44bf8a3b15d634e45b480311ad235f45ec8367007900ee02392c104964d6c2b9804f007629cc1238b5703c225fc51d8b0f26462db2027c5730ed625fc51d88da8077011c960824b270607fc9ad878500762b4c56b8139062a0b1417b897f147620445418aef10360cf201dc0470f0a4d6c9c181ff00ba4b0412c80610cda035400c897f065628ec01d88890fb6204c0278d6d177a3f546ad404f8f5204e418a83d72bba0bec9ee8001058a00dc28f8d7a807715cc91f857f00760f9c28587252b76013a02ecd6b1afe017c51d805d17b5011e0378a3b008d01be037953d00e501be19587932bee07742fb8fd900e2043c2ac92e9070601bcaf686d726da0db416186792b9e35aa039cdc92c222baa038ca8317b60aac5d5406f9afe2b5c1558cf680db2d645b582bf14e5007e056801e80b30e6c1988f96809f250c389404d86520842014c6a11a4d007e014801e808322f405b860c80730be49dc403397b62a0c15f8bc8805b0954398400b80520c9c195870b001200b4019800b0072480424c83d309ce00043388005009900e6016803305c20cac0028c26805b00b4019c70125d100b6974870b00161ea4952807a80174ba4195802b001600b498680090e021c2c19380510856307c0798032805b00b400492e8805b10ac9a681a70bc2002c3d4923d005a25fc98d93b325d209fc38083fb049600e44588005050500e62048005023d00b600587a9247a4ba4380870b064e00b4170920102861394000402d834e1ea491e889c80171ea491e81a70b96059497480090e020c9c4ac842b00160e74016812f2d1a01041e288c3036a1994460854d1139009e01f81e2803b364c22c8ad8800301b45e9800100da2d8c0278ae5003a36d409783ad1b6e116c3cb8b63004e0c3c195848100723182013c0271f2a116c5b182bd18520c5461a852d005631a41c888a8804f3e5422d8b630556340c0d39373004e14442bf8889110e1f6c9108359000e53f40c3816700e64c6c1c38cd6804f35bc18a8d44803b00046da806d17a600746818ae5055636da00ec05900de01b403881a7007204bc605801d004e30a2038c12f14764c6c01c801d1852068c620405980de01b45728db716c604bc0d3807100b20af46144071857a31a2037cae51b6e116c036806f070e0e0c0388077191a2c2ca468cd680ef36dc15b8ae480e30adc5cd406f825e2f4c1ac8db70dc61ea403783270dba4d8c8e8850b0bd60b0c2bf8885103235e419d8719039a19b41558d0280df36dc5b1806f00ee36146918d5d0722043c18a8ca91f2a0abc03840779a6635945b1810f06b200f618a803c80df116c46488890fb601bc4fd80739a46))) (q (ReplayFast.packedGroup 5 0xae44a18609001a4e0c00b8d5f118e004c01f827d1ae64e3c162802d051a40ca016c00d0002005c6af82c5001e362432c82b9061e1c0401e90451b2a1b043c8871d0eee1dbc31b8d8c8027000446380e92a4a0d8400c82b91286003c00693831b12196400b8d5f005a0c3c380803d00da36543c8802f0d42045c00987771ae618dc38e876f1b1900be0078001001a36543c888c701d24e0c6c4801d2a4a3eac36087770c6e36342408d9129ca4f8402c81b504aa0a3a016c01700020034016828d00523e52016c00101d254941b080190572250c0069383001e010c0098d951ae61e4438e8001118e003c0068d890cb2005c6af806d051a3e543b781171b1a18dc3bb401780020ae407487890dca0ca49b0820f2c0606ba009c2552dca588a000c00f000200ac0028a9505563064009931b12fe0c9c61383c725be2084249401380020014015800f152a0aac60c931b187e30cc4bf8b8b164a309c18981390021003e0068d930002001462c400d876a01b41da88c7001a004c15c952505c6003c12a878900b600ec5779407105a208c3f2882910262b4c9ad8221002e0b0c1f5802d006601ac574401795da2b8c32c827905024e04aee8ae703fe1f3414780b9038610ec0699400801f00340098aed076a231c15c822105c60a040038ad706b6003c960878915c62b4c02d8659058a579400b8829105a209440988231032150c904806d0272577417c87cd035600c2009c3b503b601b2007c00d076a231c1258013001e01b200bc3b5118e0b141ad800d15da00dcaf28aef104a010c40c83370065003e5698ad7076a076c00780370089004e17183b52a4a0964463800d15ae0d6c57687990572006410483290dca056c9b8830700da080c09b823f063e1824061806307b206e2006c3b5118e549415c82e30032077c15f80350026005c1ad802f0496096401c820906521b940ad9371060e01b41018137001a08fc18f86090186373403181b90f2a0f6201cc3b51ad60c4401b80391b9900de162831106b60b24a03402f876a231c009801706b60afc0ef82b904420b8c140800725821e246d78d6b017a0c44162802f17b6010c6e6871d280e500c414882d104a5884409882310321db4904958f00da00dcaee4013857e0ed4463952505720b8c12a80130f1200ec1b98dcc80774f941c58727036206f41a7931f117e1d6a01cc043007500d601f83b5118e2bb4a9282b905c600d407d8745079a1e0c01c938f00264c741b8803280730ca412b4035876a0ae4171803504120cca01ac3b515da0b8ca9288c70072004c00b810903be35ac18882c5006a059c5ed80431b9a501c414880d05dd) (q (ReplayFast.packedGroup 4 0x3c015827f01160e0c03e87ad0ce2001c2158685002247d422b88dd1f3223bc309890b02c100462329580801f03a4006c001003600ac326805480030004006800f1ae6005c6af8ad900da04e40098033118e0a34008401380020052007c001057203a4009820d002e5494006801904aa003c11c86090c22588c14680291f2a00fc09580fb0b51003e00082b9001e0024b05400f803a000415c80e92a4a4d6c00b800f001a0a3488a8477016a00949f08e03036a008a00ec001057203a4a9288c7001a4d6c6c4801d002e0c3c01e838900da3654019802911ca53f46c8802125e200b42918600805b003c000800d0572005c0749525118e00f46ca8791071200a4019806d0eee04bc3608fed00d2108c96c8d8e8043003400080171abe04e4074952504aa09e40da81c327c2034c3bb8d8d0a1e156c4b940138002549415c80e90026008412a828f04c2090a010c00f0002003415c80170026231c016803d1b2a1e440368009061e03a49c18d890cb200746af8d7300420b1438e8bc90ede363424a802f29ca11dc87590ec805f005c00082b901d24e0c006802d061e35cc00788c7007a36543c88d5f1b12196438e876f1b1a1254036802117920b1400e87770d8205dc8228d910e061bf494f402d80020ae41208013800203a4a9283610032) (ReplayFast.packedGroup 3 0x3e0034000801b0056003c3d6848f00064c341e392df0706022c002849308a64afc44940038002012c007800b0006000400d82770055000e004830f0002006c015800f091e09fc1ac838307220eec003802700061a4438080050002006c006802b001e123c54a8c3f2a9a2e2c59280751f5604e409d8057186623ac629400380060002003c00f0002006c015800904fe0eec1c883830f5a123c0de800725fa59942298067075611bc0824007801e000400d802b001209fc1c8830f0f5a123c00c8701000e22cc8dc865d000a1c2cb4f80410559001e000801b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35491 : (runProg 6 (evenMask 217) (s35491,get4 s35491 0) p35491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h36 h70 h76 h82 h88 h90 h100 h102 h110 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z7170,(R u1 Z3 1)⟩,⟨Z922,Z4510,Z922,Z922⟩,⟨(R Z1813 u100 100),Z5195,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2680,Z5870,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z206 1),Z3746,(R (R Z7258 u18 18) u82 82),(R u1 Z206 1)⟩,⟨Z1129,Z4757,Z1129,Z1129⟩,⟨Z2107,Z5324,Z2107,Z2107⟩,⟨Z2886,(R (R Z6207 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z4022,Z7652,(R u65 Z447 65)⟩,⟨Z1375,Z4897,Z1375,Z1375⟩,⟨Z2236,(R (R Z5465 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u124 Z3112 124),Z6600,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z671,Z4242,Z671,Z671⟩,⟨Z1520,(R Z5053 u76 76),Z1520,Z1520⟩,⟨Z2498,Z5684,Z2498,Z2498⟩,⟨(R u127 Z3256 127),(R Z6844 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R (R Z7193 u18 18) u82 82),(R u65 Z26 65)⟩,⟨Z970,(R (R Z4570 u36 36) u100 100),Z970,Z970⟩,⟨(R u102 Z1951 102),Z5221,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2743 113),Z6004,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3795,(R (R Z7275 u18 18) u82 82),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1187 24),Z4783,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2135,Z5349,Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z483,(R Z4078 u76 76),Z7679,Z483⟩,⟨Z1408,(R Z4925 u76 76),Z1408,Z1408⟩,⟨(R u124 Z2274 124),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3151 127),Z6643,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4296,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1552 u90 90),Z5083,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2529 113),Z5739,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3644,(R (R Z7224 u18 18) u82 82),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4656,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2009,Z5251,Z2009,Z2009⟩,⟨(R u102 Z2789 102),Z6135,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3861,(R (R Z7292 u18 18) u82 82),(R u15 Z318 15)⟩,⟨(R u24 Z1205 24),Z4810,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2151,(R (R Z5377 u36 36) u100 100),Z2151,Z2151⟩,⟨Z2984,Z6411,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z551 79),(R Z4136 u90 90),Z7720,(R u79 Z551 79)⟩,⟨Z1479,(R Z4949 u76 76),Z1479,Z1479⟩,⟨(R Z2343 u110 110),(R Z5562 u90 90),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3197,(R Z6691 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z750 79),(R Z4374 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1654 u88 88),Z5127,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2546 49),(R (R Z5778 u36 36) u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z7109,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3697,(R (R Z7240 u18 18) u82 82),Z139⟩,⟨Z1070,Z4720,Z1070,Z1070⟩,⟨(R (R Z2053 u36 36) u38 38),Z5292,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z6184 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z383 70),Z3978,(R Z7470 u110 110),(R u70 Z383 70)⟩,⟨Z1294,Z4858,Z1294,Z1294⟩,⟨(R Z2183 u110 110),Z5412,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6535,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z590,Z4192,Z7824,Z590⟩,⟨Z1504,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1504,Z1504⟩,⟨Z2401,Z5601,Z2401,Z2401⟩,⟨(R Z3229 u110 110),(R (R Z6759 u18 18) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z767 15),Z4444,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5167,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2622 113),Z5836,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7136,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3560,(R (R Z7177 u18 18) u82 82),(R u1 Z7 1)⟩,⟨Z948,Z4522,Z948,Z948⟩,⟨Z1871,Z5200,Z1871,Z1871⟩,⟨(R u124 Z2688 124),Z5943,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3760,(R (R Z7262 u18 18) u82 82),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1168,Z4765,Z1168,Z1168⟩,⟨Z2112,(R Z5329 u90 90),Z2112,Z2112⟩,⟨Z2897,(R (R Z6212 u18 18) u82 82),Z2897,Z2897⟩⟩,⟨⟨Z459,Z4032,Z7661,Z459⟩,⟨Z1390,(R Z4904 u76 76),Z1390,Z1390⟩,⟨Z2241,(R (R Z5470 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u124 Z3116 124),Z6611,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4258 u90 90),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1534,Z5062,Z1534,Z1534⟩,⟨(R Z2504 u110 110),(R (R Z5709 u36 36) u100 100),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3260 127),Z6873,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7197 u18 18) u82 82),(R u65 Z30 65)⟩,⟨Z978,(R (R Z4578 u36 36) u100 100),Z978,Z978⟩,⟨(R u102 Z1962 102),(R Z5228 u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2753,(R Z6016 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u70 Z287 70),Z3813,(R (R (R Z7279 u18 18) u82 82) u110 110),(R u70 Z287 70)⟩,⟨(R u24 Z1191 24),Z4787,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2139,Z5356,Z2139,Z2139⟩,⟨(R u113 Z2946 113),Z6255,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z503,(R Z4100 u76 76),(R Z7684 u110 110),Z503⟩,⟨(R u124 Z1429 124),(R Z4933 u76 76),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2300,(R Z5535 u90 90),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6656,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4310,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5091,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z5762 u36 36) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7051 u18 18) u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R (R Z7228 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4678,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2024,Z5261,Z2024,Z2024⟩,⟨(R u102 Z2793 102),Z6148,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,Z7335,(R u79 Z334 79)⟩,⟨Z1261,(R Z4819 u90 90),Z1261,Z1261⟩,⟨Z2155,Z5390,Z2155,Z2155⟩,⟨(R Z2991 u60 60),Z6450,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4150 u36 36) u100 100),Z7730,(R Z562 u76 76)⟩,⟨Z1483,(R Z4963 u76 76),Z1483,Z1483⟩,⟨Z2349,(R Z5568 u90 90),Z2349,Z2349⟩,⟨Z3208,Z6703,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z754 79),(R Z4396 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1659,(R (R Z5138 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R (R Z5783 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7113,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3704,(R (R (R Z7244 u18 18) u82 82) u110 110),(R Z164 u36 36)⟩,⟨Z1075,(R Z4735 u76 76),Z1075,Z1075⟩,⟨Z2064,Z5297,Z2064,Z2064⟩,⟨(R u127 Z2849 127),(R (R Z6190 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z394 70),Z3986,Z7581,(R u70 Z394 70)⟩,⟨Z1301,(R (R Z4863 u36 36) u100 100),Z1301,Z1301⟩,⟨(R Z2187 u110 110),(R Z5419 u90 90),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3057 127),Z6548,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4202,(R Z7833 u110 110),(R u15 Z622 15)⟩,⟨Z1508,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5613 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z6763 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4458,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1756 102),Z5173,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2633 113),Z5844,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7152,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R (R Z7184 u18 18) u82 82) u110 110),(R u1 Z18 1)⟩,⟨Z952,Z4538,Z952,Z952⟩,⟨(R Z1894 u38 38),Z5205,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R (R Z7266 u18 18) u82 82),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),Z4771,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,(R Z5336 u90 90),Z2119,Z2119⟩,⟨(R Z2908 u88 88),(R (R (R Z6218 u18 18) u82 82) u110 110),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z472,Z4040,Z7667,Z472⟩,⟨Z1395,(R Z4914 u76 76),Z1395,Z1395⟩,⟨Z2249,Z5499,Z2249,Z2249⟩,⟨(R u124 Z3120 124),Z6624,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R Z697 u6 6),Z4270,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1541,Z5070,Z1541,Z1541⟩,⟨(R u49 Z2511 49),(R (R Z5713 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R (R Z7038 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R (R Z7201 u18 18) u82 82),Z35⟩,⟨(R u24 Z988 24),Z4624,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5235,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2771,(R (R Z6102 u18 18) u82 82),Z2771,Z2771⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3829,(R (R Z7284 u18 18) u82 82),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u24 Z1195 24),Z4792,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2143,Z5366,Z2143,Z2143⟩,⟨(R u113 Z2955 113),Z6283,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4118 u76 76),Z7696,(R (R Z509 u76 76) u90 90)⟩,⟨Z1452,(R (R Z4938 u76 76) u90 90),Z1452,Z1452⟩,⟨Z2313,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2313,Z2313⟩,⟨(R u127 Z3166 127),Z6667,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4332 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5103 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z5768 u36 36) u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z7062,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R (R Z7232 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z1046,Z4692,Z1046,Z1046⟩,⟨Z2029,(R (R Z5270 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u102 Z2798 102),Z6163,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,Z7356,(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),Z4827,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2166,Z5398,Z2166,Z2166⟩,⟨(R u124 Z3002 124),Z6476,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z579,Z4168,Z7758,Z579⟩,⟨Z1495,(R (R Z4976 u76 76) u90 90),Z1495,Z1495⟩,⟨Z2355,(R Z5577 u90 90),Z2355,Z2355⟩,⟨Z3216,Z6747,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z759 15),(R Z4408 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5149 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z5819,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,Z7120,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z173,Z3719,(R (R Z7250 u18 18) u82 82),Z173⟩,⟨Z1085,(R Z4740 u76 76),Z1085,Z1085⟩,⟨(R u102 Z2071 102),Z5309,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2859,(R (R Z6196 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3998,(R Z7628 u110 110),(R u1 Z414 1)⟩,⟨Z1343,Z4876,Z1343,Z1343⟩,⟨Z2198,(R Z5428 u90 90),Z2198,Z2198⟩,⟨(R u124 Z3099 124),Z6559,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4210,Z7846,(R u79 Z647 79)⟩,⟨Z1512,(R Z5037 u76 76),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5639,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),Z6818,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4476 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1786 u36 36),Z5179,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z5851,Z2645,Z2645⟩,⟨Z3467,Z7158,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R Z7189 u18 18) u82 82),(R u65 Z22 65)⟩,⟨Z965,(R (R Z4560 u36 36) u100 100),Z965,Z965⟩,⟨(R u102 Z1900 102),(R (R Z5212 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2731 113),Z5991,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3773,(R (R Z7271 u18 18) u82 82),(R u70 Z276 70)⟩,⟨(R u24 Z1183 24),Z4777,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2130,(R (R Z5342 u36 36) u100 100),Z2130,Z2130⟩,⟨Z2912,(R (R Z6223 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z476,(R Z4058 u76 76),Z7672,Z476⟩,⟨Z1400,(R Z4920 u76 76),Z1400,Z1400⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z5514 u90 90),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3124,Z6635,Z3124,Z3124⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4276 u36 36) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1548 u90 90),Z5077,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2525 113),Z5733,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3637,(R (R Z7218 u18 18) u82 82),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1005,Z4638,Z1005,Z1005⟩,⟨Z2001,Z5244,Z2001,Z2001⟩,⟨Z2781,Z6123,Z2781,Z2781⟩⟩,⟨⟨Z300,Z3843,(R (R (R Z7288 u18 18) u82 82) u110 110),Z300⟩,⟨(R u24 Z1199 24),(R Z4799 u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2147,Z5372,Z2147,Z2147⟩,⟨Z2965,Z6343,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),Z4126,Z7709,(R u15 Z518 15)⟩,⟨Z1469,(R Z4944 u76 76),Z1469,Z1469⟩,⟨Z2338,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2338,Z2338⟩,⟨Z3190,(R Z6676 u110 110),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z746 79),Z4356,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1629,(R Z5112 u90 90),Z1629,Z1629⟩,⟨Z2541,(R (R Z5773 u36 36) u100 100),Z2541,Z2541⟩,⟨Z3324,Z7097,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R (R Z7236 u18 18) u82 82),(R u65 Z127 65)⟩,⟨Z1053,Z4708,Z1053,Z1053⟩,⟨Z2040,(R (R Z5274 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u63 Z2814 63),(R (R Z6172 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3911,Z7411,Z353⟩,⟨Z1287,(R (R Z4849 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2176,Z5403,Z2176,Z2176⟩,⟨(R Z3016 u90 90),Z6508,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z586,Z4178,Z7818,Z586⟩,⟨Z1500,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1500,Z1500⟩,⟨Z2364,(R Z5585 u90 90),Z2364,Z2364⟩,⟨Z3225,(R (R Z6752 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z763 15),Z4424,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5153 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),Z5825,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,Z7127,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3735,(R (R Z7254 u18 18) u82 82),(R Z190 u100 100)⟩,⟨Z1111,(R Z4748 u76 76),Z1111,Z1111⟩,⟨Z2083,Z5316,Z2083,Z2083⟩,⟨(R u24 Z2875 24),(R (R Z6202 u18 18) u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4006,Z7646,(R u65 Z437 65)⟩,⟨Z1364,Z4886,Z1364,Z1364⟩,⟨Z2218,(R (R Z5454 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u124 Z3107 124),Z6580,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4234,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R Z5044 u76 76),Z1516,Z1516⟩,⟨Z2476,(R (R Z5665 u36 36) u100 100),Z2476,Z2476⟩,⟨(R u127 Z3252 127),Z6827,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4498,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,Z5189,Z1791,Z1791⟩,⟨(R (R Z2671 u36 36) u60 60),Z5859,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3506,Z7165,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R (R Z7173 u18 18) u82 82),(R u1 Z4 1)⟩,⟨Z935,Z4512,Z935,Z935⟩,⟨(R Z1814 u100 100),Z5196,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u124 Z2682 124),Z5883,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u1 Z212 1),Z3756,(R (R Z7259 u18 18) u82 82),(R u1 Z212 1)⟩,⟨(R u24 Z1130 24),(R (R Z4758 u36 36) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2108,Z5326,Z2108,Z2108⟩,⟨Z2888,(R (R Z6208 u18 18) u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z449 65),Z4024,Z7653,(R u65 Z449 65)⟩,⟨Z1376,Z4898,Z1376,Z1376⟩,⟨Z2237,(R (R Z5466 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u124 Z3113 124),Z6603,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z678,Z4244,Z678,Z678⟩,⟨Z1528,Z5057,Z1528,Z1528⟩,⟨(R Z2501 u110 110),Z5688,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 Z3257 127),Z6847,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7194 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u24 Z975 24),(R (R Z4572 u36 36) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R Z5223 u90 90),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u113 Z2744 113),Z6011,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3799,(R (R Z7276 u18 18) u82 82),(R u70 Z284 70)⟩,⟨(R u24 Z1188 24),Z4784,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2136,Z5351,Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,(R (R (R Z4081 u36 36) u76 76) u100 100),Z7680,Z484⟩,⟨Z1411,(R Z4926 u76 76),Z1411,Z1411⟩,⟨(R u124 Z2280 124),(R Z5525 u90 90),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u127 Z3152 127),Z6647,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4298,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1553,Z5084,Z1553,Z1553⟩,⟨(R u113 Z2530 113),Z5746,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),(R (R Z7048 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R (R Z7225 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4660,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2010,Z5257,Z2010,Z2010⟩,⟨Z2790,Z6139,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),Z3866,Z7320,(R u15 Z320 15)⟩,⟨Z1235,(R Z4815 u90 90),Z1235,Z1235⟩,⟨Z2152,(R (R Z5378 u36 36) u100 100),Z2152,Z2152⟩,⟨(R Z2986 u60 60),Z6423,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z555 79),Z4140,Z7725,(R u79 Z555 79)⟩,⟨Z1480,(R Z4953 u76 76),Z1480,Z1480⟩,⟨(R Z2344 u110 110),(R Z5563 u90 90),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3200,(R Z6695 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),(R Z4378 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1655,(R (R Z5128 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u49 Z2547 49),(R (R Z5779 u36 36) u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,Z7110,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3699,(R (R Z7241 u18 18) u82 82),Z141⟩,⟨Z1071,Z4726,Z1071,Z1071⟩,⟨(R u102 Z2058 102),Z5293,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2841 127),(R (R Z6186 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z386,Z3980,Z7567,Z386⟩,⟨Z1295,(R (R Z4860 u36 36) u100 100),Z1295,Z1295⟩,⟨(R Z2184 u110 110),Z5414,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6539,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z591,Z4194,Z7825,Z591⟩,⟨Z1505,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5602,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4448,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1736 u36 36),Z5168,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2623 113),Z5838,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3454,Z7139,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R (R Z7178 u18 18) u82 82),(R u1 Z8 1)⟩,⟨Z949,Z4526,Z949,Z949⟩,⟨Z1886,Z5201,Z1886,Z1886⟩,⟨(R u124 Z2691 124),Z5959,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3761,(R (R Z7263 u18 18) u82 82),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1171,Z4768,Z1171,Z1171⟩,⟨Z2113,(R (R (R Z5330 u36 36) u90 90) u100 100),Z2113,Z2113⟩,⟨Z2899,(R (R Z6214 u18 18) u82 82),Z2899,Z2899⟩⟩,⟨⟨Z463,Z4034,Z7662,Z463⟩,⟨Z1392,(R Z4905 u76 76),Z1392,Z1392⟩,⟨Z2242,(R (R Z5472 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u124 Z3117 124),(R Z6615 u110 110),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z694,(R Z4260 u90 90),Z694,Z694⟩,⟨Z1535,(R (R Z5063 u36 36) u100 100),Z1535,Z1535⟩,⟨Z2505,(R (R Z5710 u36 36) u100 100),Z2505,Z2505⟩,⟨(R u127 Z3261 127),Z6876,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R (R (R Z7198 u18 18) u82 82) u110 110),(R u65 Z31 65)⟩,⟨Z979,(R (R Z4580 u36 36) u100 100),Z979,Z979⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z5231 u90 90),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2762,Z6019,Z2762,Z2762⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3814,(R (R Z7281 u18 18) u82 82),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u24 Z1192 24),Z4788,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2140,Z5360,Z2140,Z2140⟩,⟨(R u113 Z2947 113),Z6263,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4106 u76 76),Z7685,(R (R Z506 u76 76) u90 90)⟩,⟨(R u124 Z1438 124),(R Z4934 u76 76),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2302,(R Z5536 u90 90),Z2302,Z2302⟩,⟨(R u127 Z3163 127),(R Z6659 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4316 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5092 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z5763 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3663,(R (R Z7229 u18 18) u82 82),(R u1 Z100 1)⟩,⟨Z1023,Z4680,Z1023,Z1023⟩,⟨Z2025,Z5265,Z2025,Z2025⟩,⟨Z2794,Z6152,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z335 79),Z3878,Z7336,(R u79 Z335 79)⟩,⟨Z1273,(R Z4822 u90 90),Z1273,Z1273⟩,⟨Z2156,Z5393,Z2156,Z2156⟩,⟨(R u124 Z2992 124),Z6468,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z568,(R (R Z4152 u36 36) u100 100),(R Z7750 u110 110),Z568⟩,⟨Z1491,(R (R Z4966 u76 76) u90 90),Z1491,Z1491⟩,⟨Z2351,(R Z5569 u90 90),Z2351,Z2351⟩,⟨Z3210,(R (R Z6731 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z755 79),(R Z4400 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5141,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z5785 u36 36) u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,(R Z7114 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3706,(R (R Z7245 u18 18) u82 82),(R Z165 u36 36)⟩,⟨Z1076,(R Z4736 u76 76),Z1076,Z1076⟩,⟨Z2065,Z5300,Z2065,Z2065⟩,⟨(R u127 Z2850 127),(R (R Z6192 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z397,Z3992,Z7615,Z397⟩,⟨Z1304,(R (R Z4864 u36 36) u100 100),Z1304,Z1304⟩,⟨(R Z2188 u110 110),(R Z5420 u90 90),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3061 127),Z6551,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4204,Z7836,(R u15 Z634 15)⟩,⟨Z1509,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5614 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z6767,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4468,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1762 u100 100),Z5174,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2634 113),Z5846,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,Z7153,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7185 u18 18) u82 82),(R u65 Z19 65)⟩,⟨Z960,Z4542,Z960,Z960⟩,⟨(R Z1896 u38 38),Z5207,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z5964 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R (R Z7267 u18 18) u82 82),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),Z4773,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,(R Z5337 u90 90),Z2121,Z2121⟩,⟨(R Z2909 u88 88),(R (R (R Z6219 u18 18) u82 82) u110 110),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z473,Z4046,(R Z7669 u110 110),Z473⟩,⟨Z1396,(R Z4916 u76 76),Z1396,Z1396⟩,⟨Z2255,(R Z5509 u90 90),Z2255,Z2255⟩,⟨(R u124 Z3121 124),Z6628,(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4273 u36 36) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1542,Z5072,Z1542,Z1542⟩,⟨(R u49 Z2515 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R (R Z7215 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u24 Z989 24),Z4626,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1977,(R (R Z5237 u36 36) u100 100),Z1977,Z1977⟩,⟨(R Z2774 u38 38),(R (R Z6103 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3830,(R (R Z7285 u18 18) u82 82),(R u102 (R u70 Z292 70) 102)⟩,⟨(R u24 Z1196 24),Z4795,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2144,Z5368,Z2144,Z2144⟩,⟨(R u113 Z2956 113),Z6287,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4120 u76 76),Z7700,(R Z510 u90 90)⟩,⟨Z1464,(R Z4939 u76 76),Z1464,Z1464⟩,⟨Z2317,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2317,Z2317⟩,⟨Z3175,Z6668,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),Z4344,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5104 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z5769 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7064 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R (R Z7233 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z1048,Z4696,Z1048,Z1048⟩,⟨Z2030,(R (R Z5271 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u102 Z2799 102),Z6168,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3885,Z7361,(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R (R Z4828 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2170,Z5399,Z2170,Z2170⟩,⟨(R u124 Z3003 124),Z6492,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z580,Z4172,(R Z7759 u110 110),Z580⟩,⟨Z1496,(R Z4980 u76 76),Z1496,Z1496⟩,⟨Z2358,(R Z5580 u90 90),Z2358,Z2358⟩,⟨Z3218,(R (R Z6748 u18 18) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z760 15),(R Z4410 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5150 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u82 82),Z5820,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3418,Z7122,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z179,Z3725,(R (R Z7251 u18 18) u82 82),Z179⟩,⟨(R u24 Z1091 24),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u102 Z2072 102),Z5311,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2871,(R (R Z6198 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z415 1),Z4000,Z7633,(R u1 Z415 1)⟩,⟨Z1355,Z4882,Z1355,Z1355⟩,⟨Z2212,(R Z5430 u90 90),Z2212,Z2212⟩,⟨(R u124 Z3101 124),Z6563,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4212,(R Z7851 u110 110),(R u79 Z648 79)⟩,⟨Z1513,(R Z5038 u76 76),Z1513,Z1513⟩,⟨Z2454,(R (R Z5653 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u127 Z3249 127),Z6824,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4484,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),Z5183,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z5853,Z2647,Z2647⟩,⟨Z3498,(R Z7159 u110 110),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R Z7190 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z966,(R (R Z4562 u36 36) u100 100),Z966,Z966⟩,⟨(R u102 Z1901 102),Z5214,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2733 113),Z5992,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3774,(R (R Z7272 u18 18) u82 82),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1184 24),Z4778,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2131,Z5345,Z2131,Z2131⟩,⟨(R u49 Z2914 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z478,(R Z4060 u76 76),Z7673,Z478⟩,⟨Z1402,(R Z4921 u76 76),Z1402,Z1402⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z5518 u90 90),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u63 Z3127 63),Z6636,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z709,Z4282,Z709,Z709⟩,⟨(R Z1549 u90 90),(R (R Z5078 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2526 113),Z5734,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R (R Z7220 u18 18) u82 82),(R u65 Z63 65)⟩,⟨Z1006,Z4640,Z1006,Z1006⟩,⟨Z2002,Z5246,Z2002,Z2002⟩,⟨(R u102 Z2782 102),Z6124,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3847,(R (R (R Z7289 u18 18) u82 82) u110 110),(R u15 Z308 15)⟩,⟨(R u24 Z1200 24),Z4802,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2148,(R (R Z5374 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2971,Z6402,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z519 15),Z4128,Z7713,(R u15 Z519 15)⟩,⟨Z1470,(R Z4945 u76 76),Z1470,Z1470⟩,⟨Z2339,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2339,Z2339⟩,⟨Z3194,Z6679,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z747 79),Z4360,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1644,(R Z5114 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2542 49),(R (R Z5774 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7101,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,(R (R Z7237 u18 18) u82 82),(R u65 Z128 65)⟩,⟨Z1063,Z4710,Z1063,Z1063⟩,⟨Z2050,(R (R Z5276 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u63 Z2826 63),(R (R Z6174 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u24 Z359 24),Z3931,Z7412,(R u24 Z359 24)⟩,⟨Z1289,Z4851,Z1289,Z1289⟩,⟨Z2177,Z5404,Z2177,Z2177⟩,⟨Z3018,Z6512,Z3018,Z3018⟩⟩,⟨⟨Z587,Z4186,(R Z7819 u110 110),Z587⟩,⟨Z1501,(R Z5005 u76 76),Z1501,Z1501⟩,⟨Z2367,(R (R Z5588 u36 36) u100 100),Z2367,Z2367⟩,⟨(R Z3226 u110 110),(R (R Z6753 u18 18) u82 82),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z764 15),Z4426,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1712,(R (R Z5154 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2608 49),Z5828,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3434,Z7131,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3741,(R (R Z7255 u18 18) u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨(R u70 Z1112 70),Z4751,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2084,(R (R Z5317 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u24 Z2877 24),(R (R Z6203 u18 18) u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4010 u36 36) u100 100),Z7647,(R u65 Z440 65)⟩,⟨Z1366,Z4888,Z1366,Z1366⟩,⟨Z2219,Z5457,Z2219,Z2219⟩,⟨(R u124 Z3108 124),(R Z6587 u110 110),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4236,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R Z5047 u76 76),Z1517,Z1517⟩,⟨Z2477,(R (R Z5666 u36 36) u100 100),Z2477,Z2477⟩,⟨(R u127 Z3253 127),Z6828,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4500,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,Z5191,Z1808,Z1808⟩,⟨(R (R Z2672 u36 36) u60 60),Z5863,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3517,Z7166,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R (R Z7175 u18 18) u82 82),(R u1 Z5 1)⟩,⟨Z940,(R (R Z4514 u36 36) u100 100),Z940,Z940⟩,⟨(R Z1815 u100 100),Z5197,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2684 124),(R (R Z5887 u18 18) u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R (R Z7260 u18 18) u82 82),(R u1 Z213 1)⟩,⟨(R u24 Z1135 24),Z4761,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2109,(R Z5327 u90 90),Z2109,Z2109⟩,⟨Z2891,(R (R Z6210 u18 18) u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z450 65),Z4026,Z7659,(R u65 Z450 65)⟩,⟨Z1381,Z4900,Z1381,Z1381⟩,⟨Z2238,(R (R Z5467 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u124 Z3114 124),Z6604,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z690,Z4250,Z690,Z690⟩,⟨Z1529,Z5058,Z1529,Z1529⟩,⟨(R Z2502 u110 110),Z5692,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3258 127),(R Z6865 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7195 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u24 Z976 24),(R (R Z4574 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R Z5224 u90 90),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u113 Z2745 113),Z6012,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u70 Z285 70),Z3810,(R (R Z7277 u18 18) u82 82),(R u70 Z285 70)⟩,⟨(R u24 Z1189 24),(R Z4785 u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2137,Z5352,Z2137,Z2137⟩,⟨(R u113 Z2940 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z485,(R (R (R Z4084 u36 36) u76 76) u100 100),Z7681,Z485⟩,⟨Z1425,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1425,Z1425⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5531 u90 90),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3153 127),Z6648,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4300,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5085,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),Z5751,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R (R Z7226 u18 18) u82 82),Z88⟩,⟨(R Z1020 u82 82),Z4672,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2015,(R (R Z5258 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u102 Z2791 102),Z6143,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,Z7321,(R u79 Z328 79)⟩,⟨Z1236,(R (R (R Z4816 u36 36) u90 90) u100 100),Z1236,Z1236⟩,⟨Z2153,(R (R Z5379 u36 36) u100 100),Z2153,Z2153⟩,⟨(R Z2989 u60 60),Z6428,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z556 79),Z4142,Z7726,(R u79 Z556 79)⟩,⟨Z1481,(R Z4955 u76 76),Z1481,Z1481⟩,⟨(R Z2345 u110 110),(R Z5566 u90 90),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3201,(R Z6696 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),Z5134,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2549 49),(R (R Z5780 u36 36) u100 100),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7111,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3701,(R (R Z7242 u18 18) u82 82),Z158⟩,⟨Z1072,(R Z4733 u76 76),Z1072,Z1072⟩,⟨(R u102 Z2059 102),Z5294,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2846 127),(R (R Z6187 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z390 70),Z3982,Z7571,(R u70 Z390 70)⟩,⟨Z1298,(R (R Z4861 u36 36) u100 100),Z1298,Z1298⟩,⟨(R Z2185 u110 110),Z5416,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6543,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z618,(R Z4198 u90 90),Z7826,Z618⟩,⟨Z1506,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5610 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6761 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4452,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1737 u38 38),Z5169,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2624 113),Z5840,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z7146,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R (R Z7181 u18 18) u82 82),(R u1 Z9 1)⟩,⟨Z950,Z4530,Z950,Z950⟩,⟨(R Z1892 u38 38),Z5203,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2696 u100 100),Z5960,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3762,(R (R Z7264 u18 18) u82 82),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1174,Z4769,Z1174,Z1174⟩,⟨Z2115,(R Z5333 u90 90),Z2115,Z2115⟩,⟨Z2906,(R (R Z6215 u18 18) u82 82),Z2906,Z2906⟩⟩,⟨⟨Z465,Z4036,(R Z7663 u110 110),Z465⟩,⟨Z1393,(R Z4910 u76 76),Z1393,Z1393⟩,⟨Z2243,Z5485,Z2243,Z2243⟩,⟨(R u124 Z3118 124),(R Z6616 u110 110),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R Z695 u6 6),Z4262,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1536,Z5066,Z1536,Z1536⟩,⟨(R u49 Z2509 49),(R (R Z5711 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3262 127),(R Z6880 u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R (R Z7199 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z980,(R (R Z4586 u36 36) u100 100),Z980,Z980⟩,⟨(R u102 (R u70 Z1966 70) 102),(R Z5232 u90 90),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨Z2764,Z6023,Z2764,Z2764⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3816,(R (R Z7282 u18 18) u82 82),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u24 Z1193 24),(R (R Z4789 u36 36) u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2141,Z5362,Z2141,Z2141⟩,⟨(R u113 Z2952 113),Z6267,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4108 u76 76),Z7690,(R Z507 u76 76)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4936 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2303,(R Z5539 u90 90),Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R Z6660 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4320,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5099,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z5764 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),Z7057,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R (R Z7230 u18 18) u82 82),(R u1 Z104 1)⟩,⟨Z1025,Z4682,Z1025,Z1025⟩,⟨Z2027,Z5267,Z2027,Z2027⟩,⟨(R u102 Z2795 102),(R Z6155 u110 110),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,Z7340,(R u79 Z340 79)⟩,⟨Z1274,(R Z4823 u90 90),Z1274,Z1274⟩,⟨Z2164,Z5394,Z2164,Z2164⟩,⟨(R u124 Z2994 124),Z6472,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨Z576,Z4164,Z7754,Z576⟩,⟨Z1493,(R (R Z4968 u76 76) u90 90),Z1493,Z1493⟩,⟨Z2352,(R Z5571 u90 90),Z2352,Z2352⟩,⟨Z3212,Z6738,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z757 79),(R Z4404 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5144,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z5787 u36 36) u100 100),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,Z7117,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3716,(R (R Z7246 u18 18) u82 82),(R Z166 u36 36)⟩,⟨(R u24 Z1078 24),(R (R Z4737 u76 76) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2066,Z5304,Z2066,Z2066⟩,⟨(R u127 Z2852 127),(R (R Z6194 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z3994 u90 90),Z7616,(R Z404 u88 88)⟩,⟨Z1307,(R (R Z4865 u36 36) u100 100),Z1307,Z1307⟩,⟨Z2189,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6552,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4206,(R Z7839 u110 110),(R u79 Z645 79)⟩,⟨Z1510,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5616 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z6776,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4470,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1765,Z5175,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z5847,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,Z7155,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R (R Z7186 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z961,Z4550,Z961,Z961⟩,⟨Z1897,(R Z5208 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2719 49),Z5980,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R (R (R Z7268 u18 18) u82 82) u110 110),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R (R Z4774 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2125,(R Z5339 u90 90),Z2125,Z2125⟩,⟨(R Z2910 u88 88),(R (R (R Z6220 u18 18) u82 82) u110 110),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z474,Z4048,Z7670,Z474⟩,⟨Z1397,(R Z4917 u76 76),Z1397,Z1397⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z5510 u90 90),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3122 124),Z6631,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨Z703,(R (R Z4274 u36 36) u100 100),Z703,Z703⟩,⟨Z1546,Z5073,Z1546,Z1546⟩,⟨(R u49 Z2518 49),(R (R Z5716 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7216 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z990,Z4634,Z990,Z990⟩,⟨Z1978,Z5240,Z1978,Z1978⟩,⟨(R Z2776 u38 38),(R (R Z6104 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3832,(R (R Z7286 u18 18) u82 82),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u24 Z1197 24),Z4796,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2145,Z5369,Z2145,Z2145⟩,⟨(R u113 Z2958 113),Z6316,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4122,Z7702,(R (R Z511 u76 76) u90 90)⟩,⟨Z1465,(R Z4941 u76 76),Z1465,Z1465⟩,⟨Z2318,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2318,Z2318⟩,⟨Z3177,Z6672,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),Z4348,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2539 113),(R (R Z5770 u36 36) u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3319,Z7067,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R (R (R Z7234 u18 18) u82 82) u110 110),(R u65 Z118 65)⟩,⟨Z1051,Z4698,Z1051,Z1051⟩,⟨Z2038,(R (R Z5272 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2801,(R (R Z6170 u18 18) u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R Z7379 u110 110),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),Z4838,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2171,Z5400,Z2171,Z2171⟩,⟨(R u124 Z3005 124),Z6496,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z581,Z4174,Z7762,Z581⟩,⟨Z1497,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1497,Z1497⟩,⟨Z2360,(R Z5581 u90 90),Z2360,Z2360⟩,⟨Z3221,(R (R Z6749 u18 18) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z761 15),(R Z4418 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5151 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z5822,Z2594,Z2594⟩,⟨Z3420,Z7123,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3726,(R (R Z7252 u18 18) u82 82),(R Z188 u76 76)⟩,⟨(R (R Z1101 u6 6) u18 18),(R Z4744 u76 76),(R (R Z1101 u6 6) u18 18),(R (R Z1101 u6 6) u18 18)⟩,⟨Z2076,(R Z5313 u90 90),Z2076,Z2076⟩,⟨(R u24 Z2872 24),(R (R Z6199 u18 18) u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z426 1),Z4002,Z7636,(R u1 Z426 1)⟩,⟨Z1356,Z4884,Z1356,Z1356⟩,⟨Z2214,Z5436,Z2214,Z2214⟩,⟨(R u124 Z3105 124),Z6568,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4214 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R Z5039 u76 76),Z1514,Z1514⟩,⟨Z2465,Z5656,Z2465,Z2465⟩,⟨(R u127 Z3250 127),(R Z6825 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4490,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),Z5186,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2668 u36 36) u60 60),Z5856,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3501,Z7162,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R (R Z7191 u18 18) u82 82),(R u65 Z24 65)⟩,⟨Z967,(R (R Z4564 u36 36) u100 100),Z967,Z967⟩,⟨Z1911,Z5215,Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z5999,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u70 Z281 70),Z3793,(R (R Z7273 u18 18) u82 82),(R u70 Z281 70)⟩,⟨(R u24 Z1185 24),Z4780,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2133,Z5346,Z2133,Z2133⟩,⟨(R u49 Z2917 49),(R (R Z6226 u18 18) u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z481,(R (R Z4068 u76 76) u90 90),(R Z7674 u110 110),Z481⟩,⟨Z1405,(R (R Z4923 u76 76) u90 90),Z1405,Z1405⟩,⟨Z2269,(R Z5520 u90 90),Z2269,Z2269⟩,⟨(R u63 Z3128 63),(R Z6639 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z711 70),Z4292,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1550,Z5080,Z1550,Z1550⟩,⟨(R u113 Z2527 113),Z5735,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7045 u18 18) u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R (R Z7222 u18 18) u82 82),(R u65 Z65 65)⟩,⟨Z1016,Z4650,Z1016,Z1016⟩,⟨Z2003,Z5247,Z2003,Z2003⟩,⟨Z2783,Z6131,Z2783,Z2783⟩⟩,⟨⟨(R u15 Z309 15),Z3848,(R (R Z7290 u18 18) u82 82),(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),(R (R Z4803 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2149,(R (R Z5375 u36 36) u100 100),Z2149,Z2149⟩,⟨Z2972,Z6404,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z531 15),Z4132,Z7715,(R u15 Z531 15)⟩,⟨Z1471,(R Z4946 u76 76),Z1471,Z1471⟩,⟨Z2340,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2340,Z2340⟩,⟨Z3195,Z6683,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z748 79),Z4368,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1645,(R (R Z5117 u36 36) u100 100),Z1645,Z1645⟩,⟨(R u49 Z2543 49),(R (R Z5775 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7106,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R (R Z7238 u18 18) u82 82),(R u65 Z129 65)⟩,⟨Z1064,Z4712,Z1064,Z1064⟩,⟨(R (R Z2051 u36 36) u38 38),Z5288,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z6176 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z372 24),Z3951,Z7416,(R u24 Z372 24)⟩,⟨Z1291,Z4852,Z1291,Z1291⟩,⟨Z2178,Z5408,Z2178,Z2178⟩,⟨(R u63 Z3037 63),Z6527,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z588,Z4188,Z7822,Z588⟩,⟨Z1502,(R Z5008 u76 76),Z1502,Z1502⟩,⟨(R Z2369 u38 38),Z5591,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3227 u110 110),(R (R Z6754 u18 18) u82 82),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4430 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5156 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),Z5831,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z7132,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3742,(R (R Z7256 u18 18) u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R u70 Z1122 70),Z4752,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2104,Z5320,Z2104,Z2104⟩,⟨(R u24 Z2878 24),(R (R Z6204 u18 18) u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4012 u36 36) u100 100),(R Z7648 u110 110),(R u65 Z441 65)⟩,⟨Z1369,Z4891,Z1369,Z1369⟩,⟨Z2224,Z5461,Z2224,Z2224⟩,⟨(R u124 Z3110 124),Z6595,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z660 79),Z4238,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,(R Z5050 u76 76),Z1518,Z1518⟩,⟨Z2478,(R (R Z5668 u36 36) u100 100),Z2478,Z2478⟩,⟨(R u127 Z3254 127),Z6832,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4502,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1809,Z5193,Z1809,Z1809⟩,⟨(R (R Z2673 u36 36) u60 60),Z5865,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3524,(R Z7168 u110 110),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3553,(R (R Z7176 u18 18) u82 82),(R u1 Z6 1)⟩,⟨Z941,(R (R Z4516 u36 36) u100 100),Z941,Z941⟩,⟨Z1817,(R (R Z5198 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2686,Z5930,Z2686,Z2686⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3759,(R (R (R Z7261 u18 18) u82 82) u110 110),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1167,Z4764,Z1167,Z1167⟩,⟨Z2110,(R Z5328 u90 90),Z2110,Z2110⟩,⟨Z2896,(R (R Z6211 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z452 65),Z4030,Z7660,(R u65 Z452 65)⟩,⟨Z1389,Z4902,Z1389,Z1389⟩,⟨Z2240,(R (R Z5469 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u124 Z3115 124),Z6608,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R Z692 u6 6),Z4252,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1530,(R Z5059 u90 90),Z1530,Z1530⟩,⟨(R Z2503 u110 110),Z5704,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3259 127),(R Z6870 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R (R Z7196 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u24 Z977 24),(R (R Z4576 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2750,(R Z6015 u110 110),Z2750,Z2750⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3811,(R (R Z7278 u18 18) u82 82),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1190 24),Z4786,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2138,(R (R Z5353 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u113 Z2943 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z492,(R Z4098 u76 76),(R Z7683 u110 110),Z492⟩,⟨(R u124 Z1427 124),(R Z4930 u76 76),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2295,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6652,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4302,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5087,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z5761 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7050 u18 18) u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R (R Z7227 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),Z4676,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2022,Z5260,Z2022,Z2022⟩,⟨Z2792,Z6147,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z331 79),Z3874,Z7332,(R u79 Z331 79)⟩,⟨Z1259,(R Z4818 u90 90),Z1259,Z1259⟩,⟨Z2154,(R (R Z5381 u36 36) u100 100),Z2154,Z2154⟩,⟨Z2990,Z6448,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),Z4146,(R Z7727 u110 110),(R u79 Z557 79)⟩,⟨Z1482,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1482,Z1482⟩,⟨Z2347,(R Z5567 u90 90),Z2347,Z2347⟩,⟨Z3203,(R Z6700 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1657 u88 88),Z5137,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2568 113),(R (R Z5782 u36 36) u100 100),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3355,Z7112,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3703,(R (R Z7243 u18 18) u82 82),(R Z163 u36 36)⟩,⟨Z1074,(R Z4734 u76 76),Z1074,Z1074⟩,⟨(R u102 Z2060 102),Z5295,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2847 127),(R (R Z6188 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z392 70),Z3984,Z7573,(R u70 Z392 70)⟩,⟨Z1300,(R (R Z4862 u36 36) u100 100),Z1300,Z1300⟩,⟨Z2186,(R Z5418 u90 90),Z2186,Z2186⟩,⟨(R u127 Z3056 127),Z6547,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4200 u90 90),(R Z7829 u110 110),(R u15 Z621 15)⟩,⟨Z1507,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5611 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z6762 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4456,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1755 102),Z5172,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2632 113),Z5843,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z7148 u110 110),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R (R Z7183 u18 18) u82 82),(R u1 Z12 1)⟩,⟨Z951,Z4534,Z951,Z951⟩,⟨(R Z1893 u38 38),Z5204,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,(R (R Z5962 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R (R Z7265 u18 18) u82 82),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R Z4770 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,(R Z5335 u90 90),Z2116,Z2116⟩,⟨(R Z2907 u88 88),(R (R Z6216 u18 18) u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z471,Z4038,Z7666,Z471⟩,⟨Z1394,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1394,Z1394⟩,⟨Z2246,Z5489,Z2246,Z2246⟩,⟨(R u124 Z3119 124),Z6623,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R Z696 u6 6),Z4266,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1540,Z5069,Z1540,Z1540⟩,⟨(R u49 Z2510 49),(R (R Z5712 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R (R Z7200 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u24 Z987 24),(R (R Z4588 u36 36) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z5234 u90 90),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2768,Z6028,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z290 70),Z3823,(R (R (R Z7283 u18 18) u82 82) u110 110),(R u70 Z290 70)⟩,⟨(R u24 Z1194 24),Z4791,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2142,(R (R Z5363 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u113 Z2953 113),Z6275,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4110 u76 76),Z7692,(R (R Z508 u76 76) u90 90)⟩,⟨Z1447,(R Z4937 u76 76),Z1447,Z1447⟩,⟨Z2304,(R Z5541 u90 90),Z2304,Z2304⟩,⟨(R u127 Z3165 127),Z6663,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4330 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5102 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),Z7058,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R (R Z7231 u18 18) u82 82),(R u65 Z115 65)⟩,⟨Z1045,Z4690,Z1045,Z1045⟩,⟨Z2028,(R (R Z5269 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u102 Z2796 102),Z6159,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,Z7346,(R u79 Z341 79)⟩,⟨Z1280,(R Z4825 u90 90),Z1280,Z1280⟩,⟨Z2165,Z5397,Z2165,Z2165⟩,⟨Z2997,Z6474,Z2997,Z2997⟩⟩,⟨⟨Z577,Z4166,(R Z7755 u110 110),Z577⟩,⟨Z1494,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1494,Z1494⟩,⟨Z2354,(R Z5573 u90 90),Z2354,Z2354⟩,⟨Z3214,Z6742,Z3214,Z3214⟩⟩,⟨⟨Z758,(R Z4406 u90 90),Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5147,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),Z5818,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3413,Z7118,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3718,(R (R Z7247 u18 18) u82 82),(R Z167 u36 36)⟩,⟨(R u24 Z1080 24),(R Z4738 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z2070 102),Z5307,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2855,(R (R Z6195 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨Z406,(R Z3996 u90 90),Z7622,Z406⟩,⟨(R Z1309 u18 18),(R (R Z4867 u36 36) u100 100),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2191,(R Z5424 u90 90),Z2191,Z2191⟩,⟨(R u127 Z3063 127),(R Z6555 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4208,(R Z7845 u110 110),(R u79 Z646 79)⟩,⟨Z1511,(R Z5029 u76 76),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5632,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z6807,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4474 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1783,Z5177,Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z5849,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7156,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R Z7187 u18 18) u82 82),(R u65 Z21 65)⟩,⟨Z964,(R (R Z4558 u36 36) u100 100),Z964,Z964⟩,⟨(R u102 Z1899 102),Z5211,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),Z5984,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3771,(R (R Z7270 u18 18) u82 82),(R u70 Z275 70)⟩,⟨Z1181,Z4776,Z1181,Z1181⟩,⟨Z2128,Z5341,Z2128,Z2128⟩,⟨(R Z2911 u88 88),(R (R Z6222 u18 18) u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z475,(R Z4056 u76 76),Z7671,Z475⟩,⟨Z1399,(R Z4918 u76 76),Z1399,Z1399⟩,⟨(R Z2264 u36 36),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u124 Z3123 124),Z6632,(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4275 u36 36) u100 100),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1547 u90 90),(R Z5074 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2524 49),Z5729,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R (R Z7217 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z1004,Z4636,Z1004,Z1004⟩,⟨Z1990,Z5243,Z1990,Z1990⟩,⟨(R Z2778 u38 38),Z6120,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u70 Z294 70),Z3842,(R (R (R Z7287 u18 18) u82 82) u110 110),(R u70 Z294 70)⟩,⟨(R u24 Z1198 24),Z4798,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2146,Z5370,Z2146,Z2146⟩,⟨Z2961,Z6320,Z2961,Z2961⟩⟩,⟨⟨Z512,Z4124,Z7707,Z512⟩,⟨Z1468,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1468,Z1468⟩,⟨Z2319,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2319,Z2319⟩,⟨Z3189,(R Z6675 u110 110),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z745 79),Z4352,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u24 Z1617 24),(R Z5108 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2540 113),(R (R Z5771 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7071,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,(R (R Z7235 u18 18) u82 82),(R u65 Z126 65)⟩,⟨Z1052,Z4700,Z1052,Z1052⟩,⟨Z2039,(R (R Z5273 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2806,(R (R Z6171 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨Z349,Z3895,Z7387,Z349⟩,⟨(R Z1286 u90 90),(R (R Z4839 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2172,Z5402,Z2172,Z2172⟩,⟨Z3008,Z6504,Z3008,Z3008⟩⟩,⟨⟨Z585,Z4176,(R Z7765 u110 110),Z585⟩,⟨Z1499,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1499,Z1499⟩,⟨Z2361,(R Z5583 u90 90),Z2361,Z2361⟩,⟨(R Z3224 u110 110),(R (R Z6751 u18 18) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4420 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5152 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),Z5824,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z7124 u110 110),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3729,(R (R (R Z7253 u18 18) u82 82) u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨(R u70 Z1110 70),(R Z4747 u76 76),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2081 u100 100),Z5314,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u24 Z2874 24),(R (R Z6200 u18 18) u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4004,Z7641,(R u65 Z434 65)⟩,⟨Z1362,Z4885,Z1362,Z1362⟩,⟨Z2217,(R (R Z5444 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u124 Z3106 124),Z6575,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4216 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R Z5043 u76 76),Z1515,Z1515⟩,⟨Z2475,Z5662,Z2475,Z2475⟩,⟨(R u127 Z3251 127),Z6826,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4496,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),Z5187,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),Z5857,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3505,(R Z7163 u110 110),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R (R Z7192 u18 18) u82 82),(R u65 Z25 65)⟩,⟨Z969,(R (R Z4568 u36 36) u100 100),Z969,Z969⟩,⟨Z1923,Z5219,Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6003,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3794,(R (R (R Z7274 u18 18) u82 82) u110 110),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u24 Z1186 24),Z4781,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2134,Z5348,Z2134,Z2134⟩,⟨(R u49 Z2920 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z482,(R Z4076 u76 76),Z7677,Z482⟩,⟨Z1406,(R Z4924 u76 76),Z1406,Z1406⟩,⟨(R u124 Z2271 124),(R Z5521 u90 90),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u63 Z3140 63),(R Z6640 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4294,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1551 u90 90),Z5081,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2528 113),Z5737,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R (R Z7046 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3642,(R (R (R Z7223 u18 18) u82 82) u110 110),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4652,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2004,(R (R Z5248 u36 36) u100 100),Z2004,Z2004⟩,⟨(R u102 Z2787 102),Z6132,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R (R Z7291 u18 18) u82 82),(R u15 Z315 15)⟩,⟨(R u24 Z1202 24),Z4806,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2150,(R (R Z5376 u36 36) u100 100),Z2150,Z2150⟩,⟨Z2983,Z6408,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z550 79),(R Z4134 u90 90),Z7716,(R u79 Z550 79)⟩,⟨Z1478,(R Z4948 u76 76),Z1478,Z1478⟩,⟨(R Z2342 u110 110),(R Z5559 u90 90),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3196,Z6688,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z749 79),(R Z4372 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),Z5120,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2544 49),(R (R Z5776 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7108,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R (R Z7239 u18 18) u82 82),(R u65 Z130 65)⟩,⟨Z1065,Z4718,Z1065,Z1065⟩,⟨(R (R Z2052 u36 36) u38 38),Z5289,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z6182 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 Z380 70),(R Z3976 u76 76),Z7437,(R u70 Z380 70)⟩,⟨Z1292,Z4856,Z1292,Z1292⟩,⟨Z2182,Z5411,Z2182,Z2182⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6528,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z589,Z4190,(R Z7823 u110 110),Z589⟩,⟨Z1503,(R Z5009 u76 76),Z1503,Z1503⟩,⟨(R Z2373 u38 38),(R (R Z5598 u36 36) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3228 u110 110),(R (R Z6757 u18 18) u82 82),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4432 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5165,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2621 113),Z5834,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R Z7133 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3745,(R (R Z7257 u18 18) u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4754 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2105,Z5323,Z2105,Z2105⟩,⟨Z2880,(R (R Z6206 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z4018,Z7651,(R u65 Z446 65)⟩,⟨Z1371,Z4894,Z1371,Z1371⟩,⟨Z2230,Z5463,Z2230,Z2230⟩,⟨(R u124 Z3111 124),Z6596,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z669,Z4240,Z669,Z669⟩,⟨Z1519,(R Z5051 u76 76),Z1519,Z1519⟩,⟨Z2479,(R (R Z5669 u36 36) u100 100),Z2479,Z2479⟩,⟨(R u127 Z3255 127),Z6842,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z917,Z4504,Z917,Z917⟩,⟨(R Z1812 u100 100),(R Z5194 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u124 Z2678 124),Z5867,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3525,(R Z7169 u110 110),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35491 ok35491)
