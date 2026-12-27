import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s26040 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 14631329882) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651925158) (lf 9298276005921082507318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600517664) (lf 972885277557686280) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 1958079)) (node (node (lf 14161240211) (lf 13422362640) (lf 14161240211) (lf 14161240211)) (node (lf 35738222010401) (lf 9150593980134220103758) (lf 35738222010401) (lf 35738222010401)) (node (lf 66528037642343) (lf 1062930883167944724) (lf 66528037642343) (lf 66528037642343)) (lf 3506491)) (node (node (lf 51131384569869) (lf 8043681219631762702360) (lf 51131384569869) (lf 51131384569869)) (node (lf 120410416439435) (lf 122605478903828) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 1099008059235991588) (lf 16443662547) (lf 16443662547)) (lf 3449251)) (node (node (lf 15503515783) (lf 1134992876326748188) (lf 15503515783) (lf 15503515783)) (node (lf 48934106505241) (lf 1062972122102333528) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445854496202495295672) (lf 9003002007648207601732) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 10940022812))) (node (node (node (lf 303125) (lf 123158389456992) (lf 303125) (lf 303125)) (node (lf 16711622839) (lf 1135009369001164858) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 1044956066809085960) (lf 1990885) (lf 1990885)) (lf 141304157634784)) (node (node (lf 12282159251) (lf 1135030259721961488) (lf 12282159251) (lf 12282159251)) (node (lf 47834058006599) (lf 138555109113976) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 909820588183601188) (lf 1925227) (lf 1925227)) (lf 3162443)) (node (node (lf 8117414157133615939724) (lf 9150548914451132366872) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14832672909) (lf 107764957872164) (lf 14832672909) (lf 14832672909)) (node (lf 16712114405) (lf 8560172053591711318066) (lf 16712114405) (lf 16712114405)) (lf 89620398407696)) (node (node (lf 1548429) (lf 136347495432238) (lf 1548429) (lf 1548429)) (node (lf 1117015867454570696) (lf 1098955282677071880) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 9298289549712696230074) (lf 136352529055790))) (node (node (node (lf 13624254603) (lf 1116976278524854288) (lf 13624254603) (lf 13624254603)) (node (lf 138001394393259) (lf 15033172032) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258149) (lf 1062926485121433612) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 84628054252200188107210760) (lf 927825091356901400) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 48933166964805) (lf 12818087944) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788193594314408036) (lf 882808885621522468) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391835)) (node (node (lf 1269903) (lf 100066027552796) (lf 1269903) (lf 1269903)) (node (lf 185825116242003) (lf 828760194346844210) (lf 185825116242003) (lf 185825116242003)) (node (lf 16577781975) (lf 7969885253729721565240) (lf 16577781975) (lf 16577781975)) (lf 123156241842192)) (node (node (lf 12550824083) (lf 136347495825454) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029609626) (lf 120952453365768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719069) (lf 1135007172595253302))) (node (node (node (lf 5301985295) (lf 100063074762768) (lf 5301985295) (lf 5301985295)) (node (lf 1548475) (lf 13422690376) (lf 1548475) (lf 1548475)) (node (lf 7986815079) (lf 8560172032700990390284) (lf 7986815079) (lf 7986815079)) (lf 3440943)) (node (node (lf 10537361555) (lf 7379535382582227583000) (lf 10537361555) (lf 10537361555)) (node (lf 14564270277) (lf 1004384090159480844) (lf 14564270277) (lf 14564270277)) (node (lf 16040943823) (lf 990900775847247908) (lf 16040943823) (lf 16040943823)) (lf 3211625)) (node (node (lf 4362346513) (lf 109961632350236) (lf 4362346513) (lf 4362346513)) (node (lf 119311441748167) (lf 1098986069003329604) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 9003056046445689634876) (lf 136905775554777) (lf 136905775554777)) (lf 981891931351760920)) (node (node (lf 134152768077972) (lf 9298059833138968330294) (lf 134152768077972) (lf 134152768077972)) (node (lf 15101304989) (lf 990889780730806280) (lf 15101304989) (lf 15101304989)) (lf 974959) (lf 123156241842240)))) (node (node (node (node (lf 1335435) (lf 16644595832) (lf 1335435) (lf 1335435)) (node (lf 1515577) (lf 1008908577555349562) (lf 1515577) (lf 1515577)) (node (lf 15101305049) (lf 1098986069003108360) (lf 15101305049) (lf 15101305049)) (lf 8658067569)) (node (node (lf 10268876947) (lf 1008919572671741968) (lf 10268876947) (lf 10268876947)) (node (lf 96718788228421268288241696) (lf 14362214486) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 7231970434992514236436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193)) (node (node (lf 86322065875085) (lf 113259898847256) (lf 86322065875085) (lf 86322065875085)) (node (lf 1941707) (lf 1004413777510744084) (lf 1941707) (lf 1941707)) (node (lf 16846315731) (lf 7305793452179133595690) (lf 16846315731) (lf 16846315731)) (lf 3187075)) (node (node (lf 1908921) (lf 12214255662) (lf 1908921) (lf 1908921)) (node (lf 66526963769369) (lf 1099005867393450088) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255332411) (lf 8117540278809540624454) (lf 8255332411) (lf 8255332411)) (lf 89620667564060))) (node (node (node (lf 13355835527) (lf 1135030264486920288) (lf 13355835527) (lf 13355835527)) (node (lf 16711622809) (lf 981894675969933376) (lf 16711622809) (lf 16711622809)) (node (lf 1892547) (lf 666609713080860684) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 14429905047) (lf 6715317487938654404632) (lf 14429905047) (lf 14429905047)) (node (lf 1468229559387750471) (lf 1117010363386036310) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040960235) (lf 891810587452260388) (lf 16040960235) (lf 16040960235)) (lf 3293515)) (node (node (lf 270351) (lf 1008889886931681304) (lf 270351) (lf 270351)) (node (lf 12322920488879339913230) (lf 122608834625572) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147507) (lf 7453331383668640809016) (lf 8121147507) (lf 8121147507)) (lf 100066497314832)) (node (node (lf 61026049810471) (lf 13825065006) (lf 61026049810471) (lf 61026049810471)) (node (lf 1117015867454455960) (lf 891794094777597960) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 68727732019261) (lf 107214598045750))) (node (node (node (lf 13624369291) (lf 900805692213133328) (lf 13624369291) (lf 13624369291)) (node (lf 138001260044443) (lf 1008923970718318656) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564549) (lf 7231952416195958210572) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 119307817394325) (lf 1116976278525034520) (lf 119307817394325) (lf 119307817394325)) (node (lf 48933166964745) (lf 122607894986760) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639378441600868452) (lf 990895278289027108) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3318163)) (node (node (lf 1564823) (lf 102265050841116) (lf 1564823) (lf 1564823)) (node (lf 1089990970954113218) (lf 972882535221231672) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 7748515319844572790844) (lf 2039929) (lf 2039929)) (lf 138549404860432)) (node (node (lf 12685090995) (lf 8264979114614571089974) (lf 12685090995) (lf 12685090995)) (node (lf 53332555816989) (lf 882796790993436680) (lf 53332555816989) (lf 53332555816989)) (lf 139104664395965) (lf 13087752250))) (node (node (node (lf 9346855575561) (lf 900822184887795728) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091067) (lf 9150593976835685220424) (lf 16980091067) (lf 16980091067)) (node (lf 6912794663) (lf 8707836057283482812428) (lf 6912794663) (lf 6912794663)) (lf 3227955)) (node (node (lf 12550627475) (lf 9150422813661565763608) (lf 12550627475) (lf 12550627475)) (node (lf 1044953874296258756) (lf 882782499154460684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13577380161132323242088) (lf 972888576092618788) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342701)) (node (node (lf 15100813469) (lf 9298059818845317169180) (lf 15100813469) (lf 15100813469)) (node (lf 119311441649815) (lf 1062972120894373958) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283609) (lf 8707755023276515573828) (lf 141303956283609) (lf 141303956283609)) (lf 107212585173016)) (node (node (lf 31339772796967) (lf 119858981978166) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 891813885987192840) (lf 1826911) (lf 1826911)) (lf 2105591) (lf 138549404860480)))) (node (node (node (node (lf 873787397950750854) (lf 981902379597906006) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 66524816023577) (lf 8265042167208377647162) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272225) (lf 1062958370958917640) (lf 15101272225) (lf 15101272225)) (lf 8658034785)) (node (node (lf 1237015) (lf 14630469648) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 14630649946) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 8117450179329202356244) (lf 136904835915977) (lf 136904835915977)) (lf 3522881)) (node (node (lf 103914654638229) (lf 9150512885654113337368) (lf 103914654638229) (lf 103914654638229)) (node (lf 15906463885) (lf 1044957719029415956) (lf 15906463885) (lf 15906463885)) (node (lf 2007157) (lf 8560181056392919564330) (lf 2007157) (lf 2007157)) (lf 3539325)) (node (node (lf 163834346553387) (lf 1116992771199516718) (lf 163834346553387) (lf 163834346553387)) (node (lf 123709622509721) (lf 846753699786227720) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980599019) (lf 8707908146763358076998) (lf 16980599019) (lf 16980599019)) (lf 107214597963822))) (node (node (node (lf 891803995751956615) (lf 1135043458626453624) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 33539064422427) (lf 1135017065582231616) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925283) (lf 828739301008506892) (lf 1925283) (lf 1925283)) (lf 3490065)) (node (node (lf 31337759285257) (lf 85772107743256) (lf 31337759285257) (lf 31337759285257)) (node (lf 127008023109831) (lf 1117015860944175200) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 882806686598234148) (lf 16040943787) (lf 16040943787)) (lf 3490127)) (node (node (lf 188431) (lf 1134990677303492632) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 122610042732580) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896951) (lf 8707709980683172020280) (lf 7986896951) (lf 7986896951)) (lf 10939269136)) (node (node (lf 11142328850567594819598) (lf 14630469678) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961242) (lf 91262015537160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 68726792364093) (lf 963877534855512118))) (node (node (node (lf 1946296333) (lf 1134992876326060048) (lf 1946296333) (lf 1946296333)) (node (lf 9224227824150619963546) (lf 1117015860944044096) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 7231970430594467725324) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 7969822190145161576596) (lf 7600878297068635340824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729259970569) (lf 108858027065352) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484325) (lf 891820483057057828) (lf 16980484325) (lf 16980484325)) (lf 3473761)) (node (node (lf 1318945) (lf 900805692213428252) (lf 1318945) (lf 1318945)) (node (lf 8929206034056095482002) (lf 909834883244310596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 9002893916859104002108) (lf 66527500640313) (lf 66527500640313)) (lf 878301993096364056)) (node (node (lf 16443220147) (lf 963870381587300406) (lf 16443220147) (lf 16443220147)) (node (lf 1567320846287716380) (lf 891806189405683720) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 9445872513899808129212) (lf 107214866874426))) (node (node (node (lf 1224996691971768328) (lf 1135009369000722448) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16980091037) (lf 119860592590926) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 801722100888141844) (lf 15638257831) (lf 15638257831)) (lf 3506487)) (node (node (lf 14698373275) (lf 10201071640) (lf 14698373275) (lf 14698373275)) (node (lf 181426532761675) (lf 1004418175020449804) (lf 181426532761675) (lf 181426532761675)) (node (lf 1657395039200706664) (lf 1044953867785797668) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3457393)) (node (node (lf 1400995) (lf 119857237147676) (lf 1400995) (lf 1400995)) (node (lf 9076798002144061571222) (lf 1004423676739420234) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 7969939303522319876164) (lf 141303956185305) (lf 141303956185305)) (lf 1135014318682636312)) (node (node (lf 65424633258023) (lf 138550679928886) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 891816085010481160) (lf 778319) (lf 778319)) (lf 2056439) (lf 13826023502)))) (node (node (node (node (lf 565257) (lf 1135024764781297750) (lf 565257) (lf 565257)) (node (lf 1515703) (lf 12483166266) (lf 1515703) (lf 1515703)) (node (lf 942183) (lf 990907372917112840) (lf 942183) (lf 942183)) (lf 8657838145)) (node (node (lf 10268893331) (lf 16912449552) (lf 10268893331) (lf 10268893331)) (node (lf 178127595176005) (lf 136354475212896) (lf 178127595176005) (lf 178127595176005)) (node (lf 16712016101) (lf 8560280123490093989908) (lf 16712016101) (lf 16712016101)) (lf 3211591)) (node (node (lf 121508719730837) (lf 10201464856) (lf 121508719730837) (lf 121508719730837)) (node (lf 1941725) (lf 122606955348004) (lf 1941725) (lf 1941725)) (node (lf 16712114419) (lf 7305793456577180106802) (lf 16712114419) (lf 16712114419)) (lf 3441023)) (node (node (lf 1053944578863022218) (lf 113254932676654) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136904298930377) (lf 972854491231649800) (lf 136904298930377) (lf 136904298930377)) (lf 16846315707) (lf 1597486))) (node (node (node (lf 40133852274697) (lf 83567178874896) (lf 40133852274697) (lf 40133852274697)) (node (lf 94905178124558541550665754) (lf 1117005965339246656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 909804095509135372) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 84626873552489231146975240) (lf 9150287705672744402968) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486430125394151096454) (lf 122610042732607) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 990893079265738788) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293523)) (node (node (lf 1319063) (lf 927827290380156956) (lf 1319063) (lf 1319063)) (node (lf 15101190345) (lf 129749620613156) (lf 15101190345) (lf 15101190345)) (node (lf 16712130775) (lf 7969876246530466807864) (lf 16712130775) (lf 16712130775)) (lf 1335312)) (node (node (lf 1378164162030911539) (lf 16912449582) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 138003407855771) (lf 108856349065224) (lf 138003407855771) (lf 138003407855771)) (lf 139105067245805) (lf 100066497790006))) (node (node (node (lf 1286285) (lf 900819985864507408) (lf 1286285) (lf 1286285)) (node (lf 68723839311931) (lf 1135043453861691456) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 9002857861673805905932) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 1269787) (lf 819738702581776408) (lf 1269787) (lf 1269787)) (node (lf 119310502125765) (lf 122609640030216) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 1044942872669356068) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 6509830173) (lf 1008892084880932892) (lf 6509830173) (lf 6509830173)) (node (lf 65426915254343) (lf 990899676537126980) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643491687329514818043960) (lf 8117540273311982485564) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 927848735823216664)) (node (node (lf 16443187349) (lf 1135007169977516086) (lf 16443187349) (lf 16443187349)) (node (lf 16980353243) (lf 846774590507466760) (lf 16980353243) (lf 16980353243)) (lf 1056887) (lf 1335360))) (node (node (node (lf 14161191059) (lf 123151745286160) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 138552290541646) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 891794094777729044) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 51129237069837) (lf 1116976278525181976) (lf 51129237069837) (lf 51129237069837)) (node (lf 13893197963) (lf 1044912086343999500) (lf 13893197963) (lf 13893197963)) (node (lf 8255332435) (lf 1062970465587003428) (lf 8255332435) (lf 8255332435)) (lf 3178869)) (node (node (lf 56628540203047) (lf 138548935098396) (lf 56628540203047) (lf 56628540203047)) (node (lf 53332287348809) (lf 1044957723190165586) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360888) (lf 8707836088069808390212) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 837759151358033948)) (node (node (lf 93696104730989123407757334) (lf 9150593966940080570422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 1098981670956531720) (lf 1827023) (lf 1827023)) (lf 2023663) (lf 113262784806990))))) (node (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925142) (lf 900822184887844922) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095537184) (lf 990899676335603720) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 9445859000902036996286)) (node (node (lf 14161436819) (lf 1008916274136809488) (lf 14161436819) (lf 14161436819)) (node (lf 70922862567481) (lf 9298167932724164952142) (lf 70922862567481) (lf 70922862567481)) (node (lf 66528037642341) (lf 8117333085738890510356) (lf 66528037642341) (lf 66528037642341)) (lf 3178813)) (node (node (lf 85835946946058649289785356) (lf 8265042148516679974936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8634058124478159274122) (lf 1004403881905946644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 6936804525309719674918) (lf 16443662515) (lf 16443662515)) (lf 3473785)) (node (node (lf 1035927981061849222) (lf 9298275991627431346204) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526426882073) (lf 1099000919121363032) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 8707908145663846449220) (lf 2056315) (lf 2056315)) (lf 13087506460))) (node (node (node (lf 565269) (lf 1117015863829921888) (lf 565269) (lf 565269)) (node (lf 136901614297241) (lf 9298276008120105762874) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876131) (lf 1098999263142838280) (lf 1876131) (lf 1876131)) (lf 3187075)) (node (node (lf 14429642899) (lf 136347495825424) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504854519879) (lf 8265123247394833252438) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 7315742795) (lf 972870983906312228) (lf 7315742795) (lf 7315742795)) (lf 3195211)) (node (node (lf 8117414155484147122316) (lf 8265123213309972791320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1062970471896088716) (lf 107758515421220) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980549861) (lf 8560181060790966075442) (lf 16980549861) (lf 16980549861)) (lf 107212584452112)) (node (node (lf 1941693) (lf 138546787123246) (lf 1941693) (lf 1941693)) (node (lf 1008925627905540248) (lf 81366276538376) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2072701) (lf 837769597188259894))) (node (node (node (lf 11476787339) (lf 1134990677302771728) (lf 11476787339) (lf 11476787339)) (node (lf 102816351084699) (lf 917568) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 1098955282677268492) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 84628054252200188107194376) (lf 10200924184) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729259987013) (lf 6375637000) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639371844329750628) (lf 891816085010481188) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3490139)) (node (node (lf 1564827) (lf 7896026204447548293148) (lf 1564827) (lf 1564827)) (node (lf 133605361377491) (lf 1044957721042681906) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 8560181064089500958776) (lf 16577781943) (lf 16577781943)) (lf 123158389325840)) (node (node (lf 16308986035) (lf 837769590544482358) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956382669815962) (lf 127550328438792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719037) (lf 102265520652346))) (node (node (node (lf 13892706443) (lf 1116992771199516688) (lf 13892706443) (lf 13892706443)) (node (lf 12685107357) (lf 136352864600136) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 7969885229540465754124) (lf 7047274567) (lf 7047274567)) (lf 3457327)) (node (node (lf 10537361547) (lf 102264782405656) (lf 10537361547) (lf 10537361547)) (node (lf 15638012101) (lf 105012755988492) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 1044943972181000228) (lf 16040911055) (lf 16040911055)) (lf 3178861)) (node (node (lf 6509830161) (lf 8043681221830785957916) (lf 6509830161) (lf 6509830161)) (node (lf 135804250415315) (lf 1004413780866187334) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 7969885260326791331908) (lf 136905775456473) (lf 136905775456473)) (lf 1008895936929988632)) (node (node (lf 134153036513428) (lf 7896134305132256542774) (lf 134153036513428) (lf 134153036513428)) (node (lf 139103322218653) (lf 1044932977064558600) (lf 139103322218653) (lf 139103322218653)) (lf 909407) (lf 10939662400)))) (node (node (node (node (lf 1597579) (lf 16912769148) (lf 1597579) (lf 1597579)) (node (lf 35737953558553) (lf 102262098100282) (lf 35737953558553) (lf 35737953558553)) (node (lf 17248821469) (lf 972886377069330440) (lf 17248821469) (lf 17248821469)) (lf 8658067553)) (node (node (lf 10537312403) (lf 113257214492688) (lf 10537312403) (lf 10537312403)) (node (lf 11806492703664705601568) (lf 136353804124246) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004680) (lf 7969840197942238478356) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440961)) (node (node (lf 103914386186389) (lf 7896134288639582126104) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663117) (lf 1004418175557320724) (lf 1663117) (lf 1663117)) (node (lf 16846315699) (lf 7969876238833885413418) (lf 16846315699) (lf 16846315699)) (lf 3219847)) (node (node (lf 15570763942) (lf 963870381587218478) (lf 15570763942) (lf 15570763942)) (node (lf 66526426767385) (lf 666609712007053320) (lf 66526426767385) (lf 66526426767385)) (node (lf 8255266875) (lf 8560262136579375169606) (lf 8255266875) (lf 8255266875)) (lf 107212853608476))) (node (node (node (lf 11208417415) (lf 136350381572208) (lf 11208417415) (lf 11208417415)) (node (lf 16711622809) (lf 1008916274136809536) (lf 16711622809) (lf 16711622809)) (node (lf 1892515) (lf 6789068428839538032652) (lf 1892515) (lf 1892515)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 6862891440528599253016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 118211393167559) (lf 1008926170815397978) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 945853783786012708) (lf 16846266603) (lf 16846266603)) (lf 3359055)) (node (node (lf 221207) (lf 9150593950447406153752) (lf 221207) (lf 221207)) (node (lf 13893198023) (lf 111057050353700) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 7748479288848530505784) (lf 8121147479) (lf 8121147479)) (lf 107214597963792)) (node (node (lf 11142112669538808283150) (lf 1008919572671741998) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133398278219) (lf 972858889278226440) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366109) (lf 900827140072210486))) (node (node (node (lf 13624500363) (lf 10469212176) (lf 13624500363) (lf 13624500363)) (node (lf 7010609527555859234970) (lf 117655261069376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 7969822179145682452492) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 119309428007061) (lf 6863008534118911098904) (lf 119309428007061) (lf 119309428007061)) (node (lf 57729259986953) (lf 107764957872136) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980484331) (lf 1044938474622779428) (lf 16980484331) (lf 16980484331)) (lf 3375457)) (node (node (lf 1826967) (lf 8264979100320919928860) (lf 1826967) (lf 1826967)) (node (lf 981902380672499858) (lf 1004421476508172344) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077785) (lf 7969876248729490063420) (lf 66528306077785) (lf 66528306077785)) (lf 878287699444989976)) (node (node (lf 12416606357) (lf 900819985864589366) (lf 12416606357) (lf 12416606357)) (node (lf 68725718605853) (lf 972868784883023880) (lf 68725718605853) (lf 68725718605853)) (lf 9445872513900345131228) (lf 1008908582051905594))) (node (node (node (lf 1224988445433233416) (lf 12482723856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 139100906021021) (lf 9298167929425630068808) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 9002983962463372509196) (lf 16040927463) (lf 16040927463)) (lf 3309875)) (node (node (lf 14698111123) (lf 9297996766251510611992) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 891789698409218060) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171752) (lf 990902974870536228) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3285391)) (node (node (lf 15100813465) (lf 113260167282716) (lf 15100813465) (lf 15100813465)) (node (lf 135804116164807) (lf 1004418179181199434) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238745) (lf 9002902928456405270596) (lf 136905641238745) (lf 136905641238745)) (lf 1116982327987077144)) (node (node (lf 31339772796951) (lf 123157516910646) (lf 31339772796951) (lf 31339772796951)) (node (lf 794719) (lf 972878680487821320) (lf 794719) (lf 794719)) (lf 2105583) (lf 13423370312)))) (node (node (node (node (lf 106505) (lf 1008923975214694486) (lf 106505) (lf 106505)) (node (lf 1405158271937331224) (lf 9150485882748046737466) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9445746397716005191840) (lf 1098987168514752520) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 8658034753)) (node (node (lf 3691192343) (lf 15033171984) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 136354072559706) (lf 1663171) (lf 1663171)) (node (lf 16712016103) (lf 7969885233938512265236) (lf 16712016103) (lf 16712016103)) (lf 3547567)) (node (node (lf 121506840682645) (lf 117657945423896) (lf 121506840682645) (lf 121506840682645)) (node (lf 1810629) (lf 1062972117538930708) (lf 1810629) (lf 1810629)) (node (lf 13724936103172250681444) (lf 7969903260431649685546) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3359103)) (node (node (lf 12550758539) (lf 927843783054671918) (lf 12550758539) (lf 12550758539)) (node (lf 136903762043081) (lf 882782497342062600) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599003) (lf 9003056051943247773766) (lf 16980599003) (lf 16980599003)) (lf 107214866432046))) (node (node (node (lf 1677860873) (lf 702645106632753168) (lf 1677860873) (lf 1677860873)) (node (lf 67624059232283) (lf 13825065024) (lf 67624059232283) (lf 67624059232283)) (node (lf 1990851) (lf 846753699786424332) (lf 1990851) (lf 1990851)) (lf 3522833)) (node (node (lf 48929945329673) (lf 8043483061248158040088) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393151111) (lf 1135030259722092640) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 891813885987192868) (lf 16846250187) (lf 16846250187)) (lf 3539279)) (node (node (lf 778263) (lf 9298275989428408090648) (lf 778263) (lf 778263)) (node (lf 8781650092016033906830) (lf 120952655151140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 9002857885863061717048) (lf 7986667575) (lf 7986667575)) (lf 109962102112272)) (node (node (lf 1466419) (lf 15033172014) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 101158828146696) (lf 138003542139091) (lf 138003542139091)) (lf 114852675792889672658419772) (lf 981891933365026870))) (node (node (node (lf 10537246859) (lf 376848) (lf 10537246859) (lf 10537246859)) (node (lf 9224227823600260169882) (lf 1135030259721961536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 7748479264659274694668) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 972878684850667668) (lf 100065759117336) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57730333745161) (lf 122608834625544) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484325) (lf 909834881834975268) (lf 16980484325) (lf 16980484325)) (lf 3490145)) (node (node (lf 2214830105) (lf 927827290380304412) (lf 2214830105) (lf 2214830105)) (node (lf 1761367) (lf 1004413780731969604) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 7969885255928744820796) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 837759151089598488)) (node (node (lf 16443138197) (lf 1008906378532094006) (lf 16443138197) (lf 16443138197)) (node (lf 15101305051) (lf 909820588183601160) (lf 15101305051) (lf 15101305051)) (lf 9335178535360133824700) (lf 1116994973108994106))) (node (node (node (lf 10134659219) (lf 109955995140112) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 123159127523406) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 828743699055018004) (lf 16040911047) (lf 16040911047)) (lf 3522871)) (node (node (lf 8043618171440365453450) (lf 981868287690801176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 181426532859979) (lf 1004421473555382284) (lf 181426532859979) (lf 181426532859979)) (node (lf 7852679251) (lf 1062968266563715108) (lf 7852679251) (lf 7852679251)) (lf 3482023)) (node (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061472918) (lf 1044957722653294666) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 8117513256112264724548) (lf 141303956054201) (lf 141303956054201)) (lf 107212853067804)) (node (node (lf 65424633258007) (lf 963870383332311094) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843423) (lf 972880879511109640) (lf 1843423) (lf 1843423)) (lf 2056431) (lf 963883583041880142)))) (node (node (node (node (lf 172045) (lf 1008926176385433690) (lf 172045) (lf 172045)) (node (lf 12416639129) (lf 136351925076026) (lf 12416639129) (lf 12416639129)) (node (lf 1594336947366314084) (lf 990910671452045320) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 17249050873)) (node (node (lf 10268893319) (lf 1008926169741606928) (lf 10268893319) (lf 10268893319)) (node (lf 15369576645) (lf 138553498501216) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 972868784883023908) (lf 15638241481) (lf 15638241481)) (lf 3227975)) (node (node (lf 6936696433977169445004) (lf 136349643374616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1810573) (lf 122607492284452) (lf 1810573) (lf 1810573)) (node (lf 16980549875) (lf 7748515314347014651954) (lf 16980549875) (lf 16980549875)) (lf 3473791)) (node (node (lf 1548459) (lf 524334) (lf 1548459) (lf 1548459)) (node (lf 123709622395033) (lf 990868890009567240) (lf 123709622395033) (lf 123709622395033)) (lf 16846250203) (lf 117660831105070))) (node (node (node (lf 9597722763) (lf 900803493189845008) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550600218) (lf 1135020364117164096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 972854491231846412) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 84628054144109948558278664) (lf 9297861658262689251352) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8486466154191170060422) (lf 105012755791880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1044936275599491108) (lf 1941613) (lf 1941613)) (lf 3359063)) (node (node (lf 1319055) (lf 10469359644) (lf 1319055) (lf 1319055)) (node (lf 1843401) (lf 129757338239012) (lf 1843401) (lf 1843401)) (node (lf 16712130743) (lf 8117450199120411656248) (lf 16712130743) (lf 16712130743)) (lf 1597456)) (node (node (lf 12550856883) (lf 1008923970718318638) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675210) (lf 111055640756232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067245789) (lf 107214598438966))) (node (node (node (lf 1171471) (lf 12214255632) (lf 1171471) (lf 1171471)) (node (lf 68723570860061) (lf 117661166649416) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008067021611204) (lf 7305793435686459179020) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3244331)) (node (node (lf 3959660571) (lf 9150404799263056248856) (lf 3959660571) (lf 3959660571)) (node (lf 14564270279) (lf 122610042732552) (lf 14564270279) (lf 14564270279)) (node (lf 7584211023) (lf 1062957271447273508) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 2214797329) (lf 85769423683612) (lf 2214797329) (lf 2214797329)) (node (lf 48934106488855) (lf 1004423676336767044) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445145505848) (lf 8560262131081817030716) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 13087473688)) (node (node (lf 16443220117) (lf 109963377180726) (lf 16443220117) (lf 16443220117)) (node (lf 14832853149) (lf 882803388063301640) (lf 14832853149) (lf 14832853149)) (lf 1056879) (lf 1597504))) (node (node (node (lf 12013723795) (lf 136347495432208) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 9150548944137946316878) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 909808493555646484) (lf 15503777959) (lf 15503777959)) (lf 3391803)) (node (node (lf 33537050976269) (lf 1134990677303099416) (lf 33537050976269) (lf 33537050976269)) (node (lf 15772377291) (lf 1044957718492545036) (lf 15772377291) (lf 15772377291)) (node (lf 7718199347) (lf 1098999263142838308) (lf 7718199347) (lf 7718199347)) (lf 3277173)) (node (node (lf 161635054829607) (lf 981870488190664732) (lf 161635054829607) (lf 161635054829607)) (node (lf 66526963769431) (lf 1099000918718709842) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 9002983993249698086980) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 89620667170844)) (node (node (lf 100617327796375) (lf 9298167919530025418806) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 891820483057057800) (lf 1843297) (lf 1843297)) (lf 2023647) (lf 1117005970372755534))))) (node (node (node (node (node (lf 1597575) (lf 1335408) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651826838) (lf 927843783054721082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 1044942872669356040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2105473)) (node (node (lf 1220629) (lf 1117002666804314128) (lf 1220629) (lf 1220629)) (node (lf 11806208975238779568160) (lf 119861129461846) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129454227529) (lf 6936804515414115024916) (lf 62129454227529) (lf 62129454227529)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 9150485864056349065240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663173) (lf 1004410478975811604) (lf 1663173) (lf 1663173)) (node (lf 16577880275) (lf 7305793449980110340134) (lf 16577880275) (lf 16577880275)) (lf 3506553)) (node (node (lf 1515687) (lf 100059853537326) (lf 1515687) (lf 1515687)) (node (lf 66526963769417) (lf 1044957723861254236) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615707) (lf 9003056050843736145988) (lf 8389615707) (lf 8389615707)) (lf 963859940924637212))) (node (node (node (lf 565285) (lf 1117015865977405536) (lf 565285) (lf 565285)) (node (lf 1515673) (lf 927851479636181056) (lf 1515673) (lf 1515673)) (node (lf 1925351) (lf 1062977062656868360) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 12282159239) (lf 138546787516432) (lf 12282159239) (lf 12282159239)) (node (lf 1468220762757857351) (lf 9150566962934502342742) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7315742763) (lf 846774590507466788) (lf 7315742763) (lf 7315742763)) (lf 3244363)) (node (node (lf 8117414157133615890572) (lf 9150566928849641881624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1695823) (lf 122608700391460) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863588) (lf 7231970454783723536440) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89620666875920)) (node (node (lf 1941645) (lf 13422362670) (lf 1941645) (lf 1941645)) (node (lf 1117015867454570648) (lf 846758097832804360) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 68727732084797) (lf 878304194132918326))) (node (node (node (lf 13624270987) (lf 837755296490422288) (lf 13624270987) (lf 13624270987)) (node (lf 138001260109995) (lf 16643981376) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 7231925394598193938444) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 119307280507029) (lf 963853888912736280) (lf 119307280507029) (lf 119307280507029)) (node (lf 40136939708425) (lf 14965571592) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441600868458) (lf 945859281344233508) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3178845)) (node (node (lf 1826971) (lf 9150404801462079504412) (lf 1826971) (lf 1826971)) (node (lf 120410953375891) (lf 1004410481391730744) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 8117540271112959230008) (lf 16577650871) (lf 16577650871)) (lf 10939662352)) (node (node (lf 133603213598867) (lf 7379535399074901999670) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 129749620129800) (lf 1810525) (lf 1810525)) (lf 141304224653533) (lf 900822190994817082))) (node (node (node (lf 13892706439) (lf 1135007169977434128) (lf 13892706439) (lf 13892706439)) (node (lf 16980091067) (lf 138551887888456) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 8560181039900245147660) (lf 7047274535) (lf 7047274535)) (lf 3506479)) (node (node (lf 12550643867) (lf 8043618169236979400728) (lf 12550643867) (lf 12550643867)) (node (lf 128107668906181) (lf 76972189581324) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407344877774) (lf 1062958370958917668) (lf 131407344877774) (lf 131407344877774)) (lf 3195245)) (node (node (lf 6510092321) (lf 8265042150715703230492) (lf 6510092321) (lf 6510092321)) (node (lf 119311441748119) (lf 1004421477447696454) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 8117459212916736180292) (lf 136905775325369) (lf 136905775325369)) (lf 1008913529116033048)) (node (node (lf 134153036562580) (lf 927841586313281590) (lf 134153036562580) (lf 134153036562580)) (node (lf 16980353181) (lf 846777889042399240) (lf 16980353181) (lf 16980353181)) (lf 115457138689183988937637950) (lf 136350381572160)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (node (lf 66524816023607) (lf 1116994970222854202) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304993) (lf 990900775847247880) (lf 15101304993) (lf 15101304993)) (lf 8658067521)) (node (node (lf 10537345173) (lf 1117005965339246608) (lf 10537345173) (lf 10537345173)) (node (lf 11806492703664705568800) (lf 138552827412566) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044872) (lf 7305793440084505690132) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3473729)) (node (node (lf 121506572230805) (lf 8265069170114444247064) (lf 121506572230805) (lf 121506572230805)) (node (lf 15906611403) (lf 1004421474092253204) (lf 15906611403) (lf 15906611403)) (node (lf 16309182643) (lf 8117450191423830261802) (lf 16309182643) (lf 16309182643)) (lf 3391869)) (node (node (lf 1400875) (lf 1008906378532012078) (lf 1400875) (lf 1400875)) (node (lf 123709622509769) (lf 76968229961736) (lf 123709622509769) (lf 123709622509769)) (node (lf 8255135803) (lf 8707836089169320017990) (lf 8255135803) (lf 8255135803)) (lf 1116999920441557020))) (node (node (node (lf 13355901063) (lf 136352529055856) (lf 13355901063) (lf 13355901063)) (node (lf 1531963) (lf 109958679560256) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 6936642381429482881036) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 1253401) (lf 702645109048705048) (lf 1253401) (lf 1253401)) (node (lf 127008023060679) (lf 9150593986731289870426) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 972875381952888868) (lf 15906726091) (lf 15906726091)) (lf 3440975)) (node (node (lf 221199) (lf 9298167903037351002136) (lf 221199) (lf 221199)) (node (lf 16040714439) (lf 122609103093796) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7969840217733447778360) (lf 8121147447) (lf 8121147447)) (lf 102265520603152)) (node (node (lf 11142328850567594852390) (lf 1117005965339246638) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 67626206978123) (lf 990873288056143880) (lf 67626206978123) (lf 67626206978123)) (lf 68727329366077) (lf 13087719478))) (node (node (node (lf 7453250302387237781643) (lf 1008892084880637968) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227824150620029098) (lf 1008926169741606976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6778560549) (lf 8560117989505461846028) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 828750302635278484) (lf 819738699360550936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 57730333745221) (lf 107758515421192) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980484331) (lf 1062952873400696868) (lf 16980484331) (lf 16980484331)) (lf 3408225)) (node (node (lf 1826959) (lf 837755300114546716) (lf 1826959) (lf 1826959)) (node (lf 1089988771729391762) (lf 1044957721445335096) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306077753) (lf 8117450201319434911804) (lf 66528306077753) (lf 66528306077753)) (lf 107212584632344)) (node (node (lf 16443187379) (lf 927841584031465526) (lf 16443187379) (lf 16443187379)) (node (lf 68725987057693) (lf 846770192460890120) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131196) (lf 1008913531397734458))) (node (node (node (lf 1224996691971784716) (lf 1008908577555300368) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1548445) (lf 1117002666804641864) (lf 1548445) (lf 1548445)) (node (lf 16577798375) (lf 8560280119092047478796) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 12550627467) (lf 900803493190172696) (lf 12550627467) (lf 12550627467)) (node (lf 1486246157188972619) (lf 909804096918732812) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1657395039200723052) (lf 972892974139195428) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3375473)) (node (node (lf 123156108116120) (lf 8265069172313467502620) (lf 123156108116120) (lf 123156108116120)) (node (lf 9076798002144061571270) (lf 1004421477716131914) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238713) (lf 7969903274725300846660) (lf 136905641238713) (lf 136905641238713)) (lf 1116999920173121560)) (node (node (lf 31339772698647) (lf 12214730806) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 1044936275599491080) (lf 778331) (lf 778331)) (lf 2105567) (lf 1008916278633300040)))) (node (node (node (node (lf 172041) (lf 117658683834454) (lf 172041) (lf 172041)) (node (lf 1405189058732695606) (lf 9298059835337991585850) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 843877) (lf 990902974870536200) (lf 843877) (lf 843877)) (lf 8657969249)) (node (node (lf 5838675991) (lf 917520) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 138553095848026) (lf 1728707) (lf 1728707)) (node (lf 15638257865) (lf 8117477200926966628372) (lf 15638257865) (lf 15638257865)) (lf 3227973)) (node (node (lf 103914386137229) (lf 119856968712216) (lf 103914386137229) (lf 103914386137229)) (node (lf 1941701) (lf 1099000914557960212) (lf 1941701) (lf 1941701)) (node (lf 1675405039932162148) (lf 7231952437086679138354) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3383707)) (node (node (lf 15772115115) (lf 12482723886) (lf 15772115115) (lf 15772115115)) (node (lf 119311441666201) (lf 891789696731021320) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980598971) (lf 8560280160873489334360) (lf 16980598971) (lf 16980598971)) (lf 113262784528430))) (node (node (node (lf 4899086345) (lf 83565970915344) (lf 4899086345) (lf 4899086345)) (node (lf 32439015923739) (lf 1008919572671742016) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 882782497342259212) (lf 1990819) (lf 1990819)) (lf 3424537)) (node (node (lf 48932092846101) (lf 8264843990133075312664) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486466157489772093634) (lf 1135043453861691504) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 945857082320945188) (lf 16846250155) (lf 16846250155)) (lf 3227987)) (node (node (lf 86441664369572614215221262) (lf 85766202310684) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1695945) (lf 122610311200804) (lf 1695945) (lf 1695945)) (node (lf 16712130803) (lf 7305793459875714990136) (lf 16712130803) (lf 16712130803)) (lf 109964249595920)) (node (node (lf 168232929902643) (lf 917550) (lf 168232929902643) (lf 168232929902643)) (node (lf 121510733439131) (lf 103358119837704) (lf 121510733439131) (lf 121510733439131)) (lf 114852675792889672658288700) (lf 1008906383028650038))) (node (node (node (lf 10537246859) (lf 136347495284752) (lf 10537246859) (lf 10537246859)) (node (lf 1548349) (lf 136347495825472) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 7969840193544191967244) (lf 16443613413) (lf 16443613413)) (lf 3309863)) (node (node (lf 972878685320454294) (lf 7896026202248525037592) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12101532535098123517960) (lf 111057050353672) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1941733) (lf 972885277557686308) (lf 1941733) (lf 1941733)) (lf 3514795)) (node (node (lf 2214830097) (lf 10469507100) (lf 2214830097) (lf 2214830097)) (node (lf 48934106587207) (lf 1004418178778546244) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 8560181066288524214332) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 89620398735384)) (node (node (lf 12685090965) (lf 100063074844726) (lf 12685090965) (lf 12685090965)) (node (lf 139103322218715) (lf 990885382684229640) (lf 139103322218715) (lf 139103322218715)) (lf 9445872510601273245884) (lf 1135009371618508858))) (node (node (node (lf 10403094675) (lf 113254932676624) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 13825343566) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 846758097832935444) (lf 16040911015) (lf 16040911015)) (lf 3211577)) (node (node (lf 1286173) (lf 1008889885857677336) (lf 1286173) (lf 1286173)) (node (lf 14698537163) (lf 990868890211549196) (lf 14698537163) (lf 14698537163)) (node (lf 7852679219) (lf 1098997064119549988) (lf 7852679219) (lf 7852679219)) (lf 3506545)) (node (node (lf 19596607525) (lf 10469900316) (lf 19596607525) (lf 19596607525)) (node (lf 9076798001593970114710) (lf 1099000918181838922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 8117540277710028996676) (lf 136904835801273) (lf 136904835801273)) (lf 819744752848519196)) (node (node (lf 65424633159703) (lf 9150566945342316298294) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827035) (lf 990895278289027080) (lf 1827035) (lf 1827035)) (lf 2056415) (lf 1008919579315667022)))) (node (node (node (node (lf 303117) (lf 1117012567442522202) (lf 303117) (lf 303117)) (node (lf 16711622839) (lf 138550948364346) (lf 16711622839) (lf 16711622839)) (node (lf 1892581) (lf 1044953867785797640) (lf 1892581) (lf 1892581)) (lf 17249050849)) (node (node (lf 12282175639) (lf 123152819290128) (lf 12282175639) (lf 12282175639)) (node (lf 125357748953282) (lf 16643981424) (lf 125357748953282) (lf 125357748953282)) (node (lf 16712016073) (lf 846770192460890148) (lf 16712016073) (lf 16712016073)) (lf 3293511)) (node (node (lf 8117288054694580748428) (lf 138548666662936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1941645) (lf 122607894986788) (lf 1941645) (lf 1941645)) (node (lf 139104933028069) (lf 7969876243231931924530) (lf 139104933028069) (lf 139104933028069)) (lf 3506559)) (node (node (lf 1400973) (lf 123151745286190) (lf 1400973) (lf 1400973)) (node (lf 136904298930329) (lf 1044912086343319560) (lf 136904298930329) (lf 136904298930329)) (lf 16846250171) (lf 119859854393390))) (node (node (node (lf 10403029131) (lf 10200743952) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124557991190806554) (lf 14362001472) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852597349) (lf 990868890009763852) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 84628054252200188107210772) (lf 819738698689396760) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8486466157489704943750) (lf 122604941836296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 1062950674377408548) (lf 68727060930667) (lf 68727060930667)) (lf 3424599)) (node (node (lf 1826977) (lf 819740898383806492) (lf 1826977) (lf 1826977)) (node (lf 15034073288) (lf 134148203995172) (lf 15034073288) (lf 15034073288)) (node (lf 16577880279) (lf 8560172056890246201400) (lf 16577880279) (lf 16577880279)) (lf 117658683621392)) (node (node (lf 12282388627) (lf 1117010363385823278) (lf 12282388627) (lf 12282388627)) (node (lf 8191345281055680184474) (lf 115454224138248) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067245757) (lf 1116992774085738550))) (node (node (node (lf 3154255887) (lf 963870381587218448) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311901) (lf 119860189937736) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 7969876222341210996748) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 6107144219) (lf 9297978751853001097240) (lf 6107144219) (lf 6107144219)) (node (lf 15638012103) (lf 122610311200776) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 1098986069003108388) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 4362346521) (lf 1116978477548437532) (lf 4362346521) (lf 4362346521)) (node (lf 65426781003847) (lf 1044957722250641476) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 9002983988851651575868) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 963859940656201752)) (node (node (lf 103366442500244) (lf 8265042165009354391606) (lf 103366442500244) (lf 103366442500244)) (node (lf 139103053766813) (lf 891810587452260360) (lf 139103053766813) (lf 139103053766813)) (lf 1007735) (lf 117658683621440))) (node (node (node (lf 14161207443) (lf 138546787123216) (lf 14161207443) (lf 14161207443)) (node (lf 1564859) (lf 8265123242996786741326) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 972858889278357524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440955)) (node (node (lf 51129237020685) (lf 7600959361861928157208) (lf 51129237020685) (lf 51129237020685)) (node (lf 14698504331) (lf 1062926485121916940) (lf 14698504331) (lf 14698504331)) (node (lf 16577896691) (lf 1062977062656868388) (lf 16577896691) (lf 16577896691)) (lf 3252619)) (node (node (lf 12282290311) (lf 9298167905236374257692) (lf 12282290311) (lf 12282290311)) (node (lf 53332287348761) (lf 1004423677678944344) (lf 53332287348761) (lf 53332287348761)) (node (lf 9187586568371679461560) (lf 8560280149878373056580) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 900809546141335580)) (node (node (lf 135801968418983) (lf 1116992771199991862) (lf 135801968418983) (lf 135801968418983)) (node (lf 70925010313305) (lf 909834881834975240) (lf 70925010313305) (lf 70925010313305)) (lf 2023615) (lf 14362894422))))) (node (node (node (node (node (lf 1204363) (lf 1597552) (lf 1204363) (lf 1204363)) (node (lf 9076653868811560468630) (lf 12482773050) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450662432) (lf 1062957271447273480) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658067577)) (node (node (lf 86321931657363) (lf 1135017065582231568) (lf 86321931657363) (lf 86321931657363)) (node (lf 11806492703664705601592) (lf 123159664394326) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642313) (lf 7231952420594004721684) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 9298059816646293913624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1810635) (lf 1004411578487455764) (lf 1810635) (lf 1810635)) (node (lf 16577880243) (lf 7231952432688632627242) (lf 16577880243) (lf 16577880243)) (lf 3539321)) (node (node (lf 1908903) (lf 927841584031383598) (lf 1908903) (lf 1908903)) (node (lf 53332287234073) (lf 1062977070374420584) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389615675) (lf 9003074065242245660740) (lf 8389615675) (lf 8389615675)) (lf 1008895937198424092))) (node (node (node (lf 11208351879) (lf 1135030262339436640) (lf 11208351879) (lf 11208351879)) (node (lf 2039993) (lf 13422362688) (lf 2039993) (lf 2039993)) (node (lf 1990887) (lf 1099005860212703240) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 14429642887) (lf 1135043453861691408) (lf 14429642887) (lf 14429642887)) (node (lf 1468229558850879559) (lf 1008923971792142422) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 7181262891) (lf 882803388063301668) (lf 7181262891) (lf 7181262891)) (lf 3260747)) (node (node (lf 270359) (lf 9298140881439586730008) (lf 270359) (lf 270359)) (node (lf 12322920488879339945998) (lf 108858027065380) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 7305757431078695960632) (lf 2023543) (lf 2023543)) (lf 13086605328)) (node (node (lf 129754989936780) (lf 1008916274136809518) (lf 129754989936780) (lf 129754989936780)) (node (lf 1117012018962432152) (lf 882786895388639240) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 68727732019293) (lf 100066497396790))) (node (node (node (lf 11476885643) (lf 85766202163216) (lf 11476885643) (lf 11476885643)) (node (lf 138001260109979) (lf 16912449600) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 6936804511016068513804) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 101715631349909) (lf 1008889885857529880) (lf 101715631349909) (lf 101715631349909)) (node (lf 57730333745223) (lf 122606686879752) (lf 57730333745223) (lf 57730333745223)) (node (lf 1639378441399517284) (lf 972880879511109668) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3277149)) (node (node (lf 1237135) (lf 7379535384781250838556) (lf 1237135) (lf 1237135)) (node (lf 133605092909203) (lf 1004413779926663224) (lf 133605092909203) (lf 133605092909203)) (node (lf 9150697582724241866934) (lf 7305793462074738245692) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 136350381572112)) (node (node (lf 8929061901273685835922) (lf 7896044233139708969014) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 134148203511816) (lf 68725987057755) (lf 68725987057755)) (lf 139104664527069) (lf 12483584058))) (node (node (node (lf 113259295359110) (lf 102258876825616) (lf 113259295359110) (lf 113259295359110)) (node (lf 12685107357) (lf 8265123239698251857992) (lf 12685107357) (lf 12685107357)) (node (lf 7986798631) (lf 8560262104693537964044) (lf 7986798631) (lf 7986798631)) (lf 3195187)) (node (node (lf 14698127515) (lf 837753101091291160) (lf 14698127515) (lf 14698127515)) (node (lf 15638143177) (lf 122604942032908) (lf 15638143177) (lf 15638143177)) (node (lf 70926084186217) (lf 1098987168514752548) (lf 70926084186217) (lf 70926084186217)) (lf 3244397)) (node (node (lf 10805813401) (lf 9150485866255372320796) (lf 10805813401) (lf 10805813401)) (node (lf 135804250415303) (lf 1044957722384859206) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283625) (lf 8560181070686570725444) (lf 141303956283625) (lf 141303956283625)) (lf 89620399128600)) (node (node (lf 1499191) (lf 9150512902146787754038) (lf 1499191) (lf 1499191)) (node (lf 1135030266232520860) (lf 882806686598234120) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2105595) (lf 136352529055808)))) (node (node (node (node (lf 1597587) (lf 981902377450422358) (lf 1597587) (lf 1597587)) (node (lf 66524279136281) (lf 109963645616186) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248821465) (lf 1044943972181000200) (lf 17248821465) (lf 17248821465)) (lf 8658034801)) (node (node (lf 85772108734610) (lf 14362001424) (lf 85772108734610) (lf 85772108734610)) (node (lf 1614019) (lf 123159932829786) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028488) (lf 7969876226739257507860) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3506497)) (node (node (lf 88521223348365) (lf 927825093638864920) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832722061) (lf 1004423673115541524) (lf 14832722061) (lf 14832722061)) (node (lf 9224480056519836713138) (lf 8560172049193664806954) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3416479)) (node (node (lf 163834346455083) (lf 100063074762798) (lf 163834346455083) (lf 163834346455083)) (node (lf 136904298930391) (lf 828739301008310280) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599027) (lf 8560280150977884684358) (lf 16980599027) (lf 16980599027)) (lf 1134996726765027356))) (node (node (node (lf 13356032135) (lf 138549404860528) (lf 13356032135) (lf 13356032135)) (node (lf 33539064487979) (lf 1117002666804314176) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315)) (lf 3457297)) (node (node (lf 48929945346057) (lf 7379400274593406222360) (lf 48929945346057) (lf 48929945346057)) (node (lf 118210990497927) (lf 1135026961187209306) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 846777889042399268) (lf 16040943819) (lf 16040943819)) (lf 3457359)) (node (node (lf 778267) (lf 1116976278525575192) (lf 778267) (lf 778267)) (node (lf 13893165199) (lf 122609640030244) (lf 13893165199) (lf 13893165199)) (node (lf 7986896983) (lf 8560136028093227171896) (lf 7986896983) (lf 7986896983)) (lf 107214866432016)) (node (node (lf 11142328850567594852366) (lf 14362001454) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398212635) (lf 1062930883167813640) (lf 51133398212635) (lf 51133398212635)) (lf 68727329235005) (lf 963870386754863158))) (node (node (node (lf 1155085) (lf 85769423388688) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029082) (lf 123152819290176) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906709733) (lf 9002839847275296391180) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 972865490711134356) (lf 7379517368183718068248) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 48933166948361) (lf 122608700391432) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941739) (lf 1098981670956531748) (lf 1941739) (lf 1941739)) (lf 3440993)) (node (node (lf 8191210140627507527822) (lf 9150422815860589019164) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1089990970752647314) (lf 1044957721713770556) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305946681) (lf 8560172059089269456956) (lf 66528305946681) (lf 66528305946681)) (lf 819744752580083736)) (node (node (lf 12685041813) (lf 12214337590) (lf 12685041813) (lf 12685041813)) (node (lf 1567320846489067610) (lf 882798990016725000) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9445872513900345000124) (lf 102265521045562))) (node (node (node (lf 1224996691971784712) (lf 102262098051088) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 2072765) (lf 9298276015816687157320) (lf 2072765) (lf 2072765)) (node (lf 15638257863) (lf 9003056020057410568204) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 14698111115) (lf 927825091357048856) (lf 14698111115) (lf 14698111115)) (node (lf 181425459019851) (lf 1004413776973873164) (lf 181425459019851) (lf 181425459019851)) (node (lf 1657395039200723048) (lf 990910671452045348) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3441009)) (node (node (lf 1368227) (lf 117658213859356) (lf 1368227) (lf 1368227)) (node (lf 8191327264458147414166) (lf 990902975072010314) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 8117477227315245695044) (lf 136905641107641) (lf 136905641107641)) (lf 1134996726496591896)) (node (node (lf 30239992635415) (lf 136351656640566) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 882808885621522440) (lf 778327) (lf 778327)) (lf 2105535) (lf 109962102440008)))) (node (node (node (node (lf 303113) (lf 1117010366271782998) (lf 303113) (lf 303113)) (node (lf 1405189058262908952) (lf 123157785346106) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 876645) (lf 972892974139195400) (lf 876645) (lf 876645)) (lf 8657969217)) (node (node (lf 5838921751) (lf 16643981328) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 15033303136) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 8707836061681529323540) (lf 136904835899593) (lf 136904835899593)) (lf 3162439)) (node (node (lf 121506572181645) (lf 123155503644696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613965) (lf 122606686879780) (lf 1613965) (lf 1613965)) (node (lf 139104933028083) (lf 7969822200036403380274) (lf 139104933028083) (lf 139104933028083)) (lf 3408255)) (node (node (lf 15771984011) (lf 109955995140142) (lf 15771984011) (lf 15771984011)) (node (lf 136903762043033) (lf 909804095508938760) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846315739) (lf 9003074085033454960744) (lf 16846315739) (lf 16846315739)) (lf 1335342))) (node (node (node (lf 4899151881) (lf 819738698689216528) (lf 4899151881) (lf 4899151881)) (node (lf 67623924949035) (lf 113257214492736) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 891789696731217932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490073)) (node (node (lf 48932092846089) (lf 702645112269930520) (lf 48932092846089) (lf 48932092846089)) (node (lf 7896134315035445444742) (lf 122608834625599) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 972878680487821348) (lf 15772246187) (lf 15772246187)) (lf 3277139)) (node (node (lf 1319067) (lf 900805692213280796) (lf 1319067) (lf 1319067)) (node (lf 1843407) (lf 127558314950692) (lf 1843407) (lf 1843407)) (node (lf 16712130791) (lf 7748515317645549535288) (lf 16712130791) (lf 16712130791)) (lf 113260637044752)) (node (node (lf 168232929935411) (lf 16643981358) (lf 168232929935411) (lf 168232929935411)) (node (lf 138003407855819) (lf 107756703219720) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672121417788) (lf 1008913531129298998))) (node (node (node (lf 1155211) (lf 100059853537296) (lf 1155211) (lf 1155211)) (node (lf 35738222026781) (lf 138546787516480) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676933) (lf 8560136003903971360780) (lf 15906676933) (lf 15906676933)) (lf 3326247)) (node (node (lf 972878685320454292) (lf 8264961083723387158552) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 13490512069) (lf 122609103093768) (lf 13490512069) (lf 13490512069)) (node (lf 2072813) (lf 990899676335603748) (lf 2072813) (lf 2072813)) (lf 3539297)) (node (node (lf 4362346525) (lf 963856087936139292) (lf 4362346525) (lf 4362346525)) (node (lf 65426915254355) (lf 1004421477313478724) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 9002902924058358759484) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 107212584779800)) (node (node (lf 16443220153) (lf 1116992771199598646) (lf 16443220153) (lf 16443220153)) (node (lf 123709890977949) (lf 1044928579017981960) (lf 123709890977949) (lf 123709890977949)) (lf 1056891) (lf 113260637044800))) (node (node (node (lf 12013707411) (lf 524304) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 136353267253326) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 882786895388770324) (lf 16577781959) (lf 16577781959)) (lf 3277113)) (node (node (lf 33537051025421) (lf 83570400428056) (lf 33537051025421) (lf 33537051025421)) (node (lf 15772278987) (lf 1004423672578670604) (lf 15772278987) (lf 15772278987)) (node (lf 7986896947) (lf 1044956066809085988) (lf 7986896947) (lf 7986896947)) (lf 3539313)) (node (node (lf 1368103) (lf 136349911810076) (lf 1368103) (lf 1368103)) (node (lf 1777753) (lf 1004421478253002834) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 8560262135479863541828) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 878301993364799516)) (node (node (lf 93696104730989123407855638) (lf 1008906379606097974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 1044938474622779400) (lf 1827031) (lf 1827031)) (lf 2056383) (lf 113260637323342)))) (node (node (node (node (lf 565261) (lf 123156241973344) (lf 565261) (lf 565261)) (node (lf 12416639129) (lf 9298167921729048674362) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 1062968266563715080) (lf 1925349) (lf 1925349)) (lf 17249018081)) (node (node (lf 14429659287) (lf 1117015860944044048) (lf 14429659287) (lf 14429659287)) (node (lf 1630279) (lf 16912449648) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 882798990016725028) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490121)) (node (node (lf 8117414157133615939732) (lf 963853890657894424) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906611397) (lf 122608163455012) (lf 15906611397) (lf 15906611397)) (node (lf 16980582645) (lf 8117450195821876772914) (lf 16980582645) (lf 16980582645)) (lf 3539327)) (node (node (lf 1941675) (lf 7516717102) (lf 1941675) (lf 1941675)) (node (lf 136903761928345) (lf 1062926485121237000) (lf 136903761928345) (lf 136903761928345)) (lf 16846119099) (lf 123158389325870))) (node (node (node (lf 11476770955) (lf 1008889885857349648) (lf 11476770955) (lf 11476770955)) (node (lf 103916399648923) (lf 14630469696) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 1044912086343516172) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 84628054252196339615170568) (lf 83567179055128) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1646665) (lf 122605478772744) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 1098979471933243428) (lf 68727060930661) (lf 68727060930661)) (lf 3473751)) (node (node (lf 1269911) (lf 7379517370382741323804) (lf 1269911) (lf 1269911)) (node (lf 1728595) (lf 134155384815652) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 8707746009480191049784) (lf 16577880247) (lf 16577880247)) (lf 119859854393360)) (node (node (lf 16308953267) (lf 1117015860944044078) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675162) (lf 118753161674760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719085) (lf 1116999922186387510))) (node (node (node (lf 5301739535) (lf 1008906378532012048) (lf 5301739535) (lf 5301739535)) (node (lf 1423205656064114716) (lf 123158724870216) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449944167) (lf 8117450174931155845132) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 6107389979) (lf 837753097870065688) (lf 6107389979) (lf 6107389979)) (node (lf 128107668906183) (lf 127558314950664) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449731119) (lf 972886377069330468) (lf 7449731119) (lf 7449731119)) (lf 3178857)) (node (node (lf 6509830169) (lf 1134992876326354972) (lf 6509830169) (lf 6509830169)) (node (lf 103367511432038939215052822) (lf 1062957271447494724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554793) (lf 8560280145480326545468) (lf 136905775554793) (lf 136905775554793)) (lf 963877532842246168)) (node (node (lf 134153036562610) (lf 9150485880549023481910) (lf 134153036562610) (lf 134153036562610)) (node (lf 16980386013) (lf 972875381952888840) (lf 16980386013) (lf 16980386013)) (lf 1007727) (lf 119857706909760))) (node (node (node (lf 12013756563) (lf 927851479636181008) (lf 12013756563) (lf 12013756563)) (node (lf 1564855) (lf 1008919573745631310) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 1044916484390027284) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 51131384569877) (lf 109961363914776) (lf 51131384569877) (lf 51131384569877)) (node (lf 15772246155) (lf 1098955282677751820) (lf 15772246155) (lf 15772246155)) (node (lf 16846332147) (lf 1099005860212703268) (lf 16846332147) (lf 16846332147)) (lf 3424633)) (node (node (lf 15503646887) (lf 1116978477548830748) (lf 15503646887) (lf 15503646887)) (node (lf 66526426882121) (lf 1044957723592818776) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302006923448) (lf 8707854102468317904964) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 927831143905607708)) (node (node (lf 7010591510958326464662) (lf 1135007169977909302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695256) (lf 945863679390810120) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 1958111) (lf 14631067738))))))
set_option maxRecDepth 524288 in
private def p26040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c636a86308d0b1b5434f46378daa18da327c6850c9d1ae636486b88de31bcc37846af8de61aba331c6f30cc51af638086bc8df71c3c38646c18e1e1b0233dc70f0cf51b6638a86d88c7b1c5431e46bb8e2a1aea355c7150d5519e638a86788cdb1c5433646eb8dd61bea363c6eb0d8d19de37586768d4b1bf435246758e1619d220dc7090835179638d85e48e331c7c2f247178e2e1792389c71d0bc91b7638c85e48db31c4c2f2441b8db2106a36dc6dd0835191636d841a826b191409a46438c8604d2320c641026918f631e8134847b09dc11e423984ee08e211dc27704750ec61f683b086bf0fbc1af432987e20ca2201c3eb08050ffe1f583fe88030fac2004e2782ca389a710c27d1c4137ce1fb8df29c1f05c47074dfb84fa37ea703c2951c0d38de0b18de2824b18640924e35894e06421a8c50d06a10a76229829c887309f421c433387f20cca1ddc3f507750c0e1498302840309fc100420584fe0812103c27f040d0d2614a834884a709f4129424d84fa0932125c27d0495060e0b781829b5b05c46d6434b852a0d2a15dc29105750dd61fb837486e70fdc1b9437187ee0dc20ffc27f03fd080e13f8202838f05cc0e3419982e2066215ec29105790ae614882b8856b0a4415a42b785220ada1a7c295069d0db61fb836c86df0fdc1b7441387e6104a1e1c3f507850efe1fa83be877b0fd41de43c187ea0f02716c2911c5938a61118e289c4b0e547124e03852a380a32ec3f70cb919a613f86689c6702f436786358e0218d231fc63f026919be380866e9c6311e423885789c5f00bc1744e2d805e11ec15e4e2b82e616542c781c69c5309fc29d809d0405389e1f5861908050d3614a834c9c4b027c70a4e2382ae095c082c0db020918ee349863a9c2305947084e218b2a0932203c3eb080d387e1fb83f30741387613f809d03fd386e36786ff8e021bfa5d6ce1b17172eb407f810117152eb65d680fb1735386e5d28b9101fa2fd270cc5e90be2172a1a6c50d0699385e0718053023538561fb8541055a0dca1a6c0830699384e174832b057938461f58619080632841454e0f852612dc21b4e0d87e60e6c0b5861d0825093e13e824e9c1704dc09f80cc9c1337fc0b3813f023d381e03c834e9c0b0fdc1f983a49c070fd41fb83489c0311e423a86029bff059c0664dfd852a01e41a64dfb8b2a093a34cc2950699197e34c865e9b1701740d8425184fa09426bbc0e50241358e6c58d770596358a6fccdab05d1362e16882c51b1537de2f885e70afd37d630485b49be7027c1b84df184fa13fc281824c9bdf04dc09f80d49bdb109421385a08c5f058c02e86d10de618bc6f5c06d1bd3004c0374de789ba09ec02e81ae9bcb18341444de387d61854202470588861c126c3cdd70c36180a06bc0d70896111c6c340d799b6110c66e40d381a604e406b435181060d420fbc27903ed049613a81249bc30df448e4ddf8d0e377638a865e9bb7027c06a4dd989de1a643554dd78b22163c21b4dd5895e13926e6c59307ba17426dfc2730ba536e61f58165024a1014650c68f0da71b54369412582ca0a32091c123026e0492373c41b0dce131a64fc4690551310e69c8025196d16066218bea8afb16042f4857c9887005c65b4c398d3a192a382c5ad098d1b9e37187090db1130e25184c28d5312942614695898e1a5434ec6fd0dcd19a62a280a9040519762a280a906e1195e0ac8135080618f438a86ca8c57157c2b386028c53156c2eac6370daa1c12264c2e7093e13162b185710c05105e26484170989144e25184c6853b0a3c172829c88731674126407580ea01cc0a74033806610e418b84390032005c28944398032005c0098dbe8067017402f8033062e10e22e9c5d30bce175221cc019002e327c25286b70cba18a4354830b1b71106604e821b01990a9e3158656806b1b2434e4033806a00cc02f8019002e004c3348c35051e10646218459054d106600b8013003230d4334843b002a30a420c84388d43179427787130d331c5437646978e121a82311c6230d2d196625284a31941189638486588a27069466d44c19ba21a8a21cc0170026006461a828f054f0c1461c84a305e21a8c3128699054e373461b4419860a0c4c14d8c39187a128c17885ab0d42188c36f86e30df210e426084190902144a6e4c4a51b911ade252818e8c4f189c35b42a788c60a9a6e9c48b0dc318943704dd18c4a1a6221cc43908b2122c62185490a9a152c6188c3b019623f46e7c3370751373616b829c993f067464f4dcb851e0a72329c6530e16199a6e4c6e3098d371e6de865c8cd3006400b80130cd230d461f828f05c60a726e2c4c70d421c243714dc38c1213ba6e0c70b0ca536e61788db89b7f30d418a8c409b7b18a43544dbb98ee32c40ea8cc08cd330d42298c3e8ca31c24328465b8cd21bf432d4db9862e334a6dbc6d11b6b1bcc3174db38146029c00840a1814a02840084db1813602640084daf80ba01ba145c275051536b60218198911f225c449837b111d36ae15d8335057936a609c813f0241369e0b3809d01a936962f685eb05220a4c1994da382de001421481829b4304ec0a081209b3f0b0c16882cd181517be2f785e701ca093a6cec0270056053a6cdcd9b1b3a004c00b8c289b3b366c5d1801d1715366e00a801b00422e326ccc1650511) (q (ReplayFast.packedGroup 6 0x3e8613985d09f3f185c26d81611f3b39241464f9b8c2a38dc7ccce3b09dd3e5e30b82869c9339243464f9587ee0fd47c84f938a02380a7c8c07906950d4614a83509e2b18741f18f149f1f25e47c6c3c712e13e2e2cf80f104a1237e12e825b11bd39960178e649def09946fd48b391663bdc45a46b9843e0812335c6b90cd53e262c983ba9f0f089c1d446db875214e41d142f189460bc2153c2a70db53e162f885e91f07148c2e64ef98a8a3be26e2c4a31b8a0bc2773c26b1dcd3e0600e801717253dfe0c980ed04953df630c84049ef739ac31e86869d87055c7614f7989f60d027bbcf510e253dd634887069ee7184c1464f71883e10b42924a0784b6281a7b7c2dd093d3db613681e49ecf109c210849e9643083c10889ce95c7113c24f48bd841a084445e4acb82ee062a560c3ab05e52aee5608017003a0094565831715752b065908ac100262b8a79ec22f1e792c867b3831716413dae1708dca9ed30cec1d24f67804a00645604f658a0210da7b1c9cb041e28ba7b0c42d03313d7e2b5849e8c8319bc32046bf8d5e1afa7aec077038d3d6e04a80810bab175405e4f599e66197c379403f807e06627abc42503053d5625b804b03313d4e25382f095470e245514aad86fa2ab27a8c3f100c204d241bc837041a20e27a7c27f1e9b11ec01781828dd300040c1464f8dd2193c0ba4f4b86aa2a2a151c46305453d2625382f29e8f10241d24f4588120e8a50ec25704ba287231bc6710c6e02f27a1c5010a493d06041850d038d3cfe20483a89e7b064432d81b69e77295410789d49e730b2c23182a89e6f0d846fe4f3588de0aea703c5011c0d3cce26e84ec9e6309dc2c386d89e5f185c739c1611ce53cb61a383748a0f142c28345b78b0e16da795c52b06fe154a794c47f05d13aa60308ea89e4f057c05e86350d9e101a792c0f10b3e0efa366c60b0d993c8e30f857a9e43187c78a4f1f9cae0a3278ec0db1e37161c11c4f1987be187426b82690ba13c5e30583c708093c560b484129e2718647884ebf82c63afa788c163080d3c3e299809703f13c361e681068cfb19bc33e4f0b836614440f146738ce61b5a784c0a1002206f41014f078382093a782c4db09d93c0e296820f0aa93c061e58a9a9dff083c049852d03f13bf61c18a869de73bcc48d4efb89b61b6277cc0a906e93bde1e388ba9b3316146cc40818a56155a03ec08100fa053a77ac38714c53bce1c288fe9de30394131811a9ddf09f4072814e9ddb03941284eeb81ce0bec1e04ebb80723aea730c0e300c63982769c0971da519ee33d86889cab059472a4ee981ca37ea773c3e31dcb05a46bb4ee382c2379c30b8ddd0d0e0a32759c6d91d653b866db806c8c4f189c1a04eb59d6a01b238dc3eb06fa025438d8406818300e40604e9982b23a6276fc05904ce35da76ec05902353b6e05483729db3027c1b946cd88061b342da4d998c16366276bc29505260ef276ac0e5023d3b4e29981f69d730bf407783c09d23136c31686310d561bd475c46ad9d221ab2768c0970a661c52767c0eb029d3b3626e81770de53b2e13b86790c7a08e404881b304053b26194832708c619141794ea784fa3a9a763c6350d160a32731c5931cc53b1607383d702413b0e14581071d8318e43474ebf80be01b274ac0db1d293af632f84ec81c3038407180109d2b096c74a4ebb8126030275cc329058e13ba75bc5011bf93ad66da86429d671bb42764eb18bd217c42e84eaf8332069a756c61d0b2a1742755c53d0c053aa626f83269d4f166412785078a0e180a752c4df035d36f634786d3080d19166de86449d4712d40cc4ea18b3a094274fc59307aa1742387c05d09ba1c3a74ec0db04ae041a735c25d1cd53a6e02e806c9d330f3430584049cff097473f4e97831a379a74ac58704753a4e22c8dca9d231af41af4e8f8722376a746c03900dd3a2e0b28e4c9c8339042764e7189ba185c7384e899b6e101a743cddd0c593a160b584129c7f0a2471f80c09d0702841024e8180c20ca273fc157079a393273ec59f078539ee04e82029cf30bac725c4db1c9539de02f8329059613ba73ac05d1ce70a2c72b806c9ce3396c737ce4309d939b604e82049b3336642024e6b8c1a0a2a734c0e70781399e26d83269ccb11ec15d4e6385ea0f02728ce51064d398617c804c9cbf1bd42774e5d85ea13c6078859f078113ae27885db09d5396e0ab8e598c2e0a2a72bc6310d1d395630c828a9ca7013c728c2eb0645393e36986649c9b18641458ca10809392e02f83269c931bc42774e478b260f02722c4db05420ca2721c6910ded390671d84069c7f18dc3474e3d880a38ee36986f48e1b1c340374e3989be06c2709c06f1bcb1c342774db98b0a0ec26d5c14701a936662db86cd8df61b326c5ce370e3f36dc037471d8db21b2a38dc63d0d951c5609a87128e1f01b4276870d8c661bda385c05f00dd1c261e684028e030a4c709465787d6195a37ec2751b711bce13d8d8a8dab09d46f2418f894e063a146c275051906be13d81ae8d9305846d7440587d610120fcc27903f106c613d81b0835709ec0d541ad84f606b2361c2751b310a2613a8288850f09d4143428584ea0a12349c2911b550c9e1f883268d231a4c34846738d2619ca319c6930c6504d636a81348c731b5431c46b18daa1ac234fc6d50d85) (ReplayFast.packedGroup 6 0x441578372962f151476d4b1588d611b43014b138a5a07da588c0e7077d2c2e2cb8b0a961f00b415b411d827e04e408e4b0b81ce0d0c1ed83be961312a42278436960f0f6c1a74b0588e60ae257dc029029d2bc60be820495df22041c3883c95c3057405e475f8792100a3aec75d0ebe10da419c15702c205744194817902e0df44114adf89b6017c347868d0c621ac43788e7700dd2b76270843695a701747708e368dfb186437e4acf80be136c1944ac78a061492560c3f51d9d2ae62ca81bb04ca093c09f81fe9567136c7cd4a85845203424b7c1571d391abe106820b12550fe655986af1f262ae41fc8af316ee0c4c23f835d16fa3eb41828b6c87f30fe455c86af08fe25bc042835d06262bda4b7c6af062611fc5498ab907f2006c57b43f987f22ae4357847f15820d541e283f7027a0514563896f023a02141ae8a8507560c145774ac786aa0fcc1fb8a8507922a1a560c3c515723e4c559813d028a11fc578835d010a0474042814b027a033c56c80b311c92a161fb83f506aa2a1255cc3170d5f2acc1fc829f08fe0ba43574ab794b60df452f4ab3955a2e1c5928017159d2abe7c78972955b009400c8ac488bb08ac2bc43f9955a0fdc1fc845c89f3119423184f9155b005c1fb83f915a638b456344f987ee0fe427c4a9396020d745708025062e2c124b8c97113010d7600e835d003e0c145924a7189e614524b8caaf07922aca322c3cb0b930f34547435d86ba007400f8313164915de08c83f307ea172227cc46508c6117658b8e2d16510fa60b28619051a3284713435d809e04f40a2835d07d22c3c584811d08ba007c582445d962a0c442f683f30bf6117458685770a9625c454c83c912ed117621e84f9161613cc170845d160e118c322445d87ee0fe415a845d0c8b191418a84a3162513e670184211ed50fa61ae8add14e213e41f485ed0bf615dc2fa85ed07e60fd45498a99078e2a8418a85ca89f32b741ae8a71155a3e541f483f307ee0fd455b84f917052ade18885f50bda0fd42a58b7707560c542e58fa317012ab61888b75156e2ab42a6854b168e2db40658e04956f17b42fd83e90aed2ab61888aad07d22db2556cf9516d62ab453182d315ad2ab61fb82d71e962d8a538c01f14e129ee744806e8c8b19145604a7180262b3a4b8c3f515251abe1f983f9067913e65bd83ab151e0dec54243e98bda17ec1708aa51c3e032c2bc435d94f60d741f4801f16b50fa627c8f9307d20eac00f8b5487d30fd4027813d028a1abc1f489708d5f013c55683228c4f38ec27644f9803e2d4a1f4c1db02410d767c983110bea17b41f983f707ea11646e5831505c20b5c1ae8b6b16da2dc45b18355150e2a141e383c91f4e3e844b7435d9f262b741ae801315b10d761f983f707d20fd41fc83ab151e29c454288911522058c02f84db0c2a0d7455b8b6916ca0ca425183570d5e2b042f286a709f2189a1aec3e906aa0d7455c8b81080e10ec25186cb0d561b6427c8ec895bb004c56e4aad87e60fd454783cd09ae2a5253dc01d160124962a986ff0db90c461888fa516ce2d72479ce2d03151ad61c48a7a86230c444928b7286232b7c7d28b5d062202b45568b85154a0c445bf86b501660eac4794aa587e60fdc5524aad9f4a0c4c5ae4aa585c20e8a551c3891df91ad618885ed07e60fdc2fd83f516fe15dc35a8aad15491ad61f983f707ea0e0c5514341812a057c1be860b1c66100a188c92516e62cdc57d8b851f622de41d586b506222e24279834086233ec45bc8afb170a24945b983ab166e1ad47bc8b430622074c58846b589461ad435282f286230c440118b5c9f630c445ae8f9500462c4257dc31b1f622bea479c8f316213ec67d8831186260c445bc8b6717122cdc25d892516e617d42f683f5170a172c1d58fa38b562a52188cf950622052c09e8e030842372c17080ce96cf3e8c5b38b8716fd3ea61708e1e970f11647b54b6788b23ea41aa8b6705ae372a59bcb3715f60c745c34fb1803e2d727d6c04f027a05141fa808501fa04741d58970966f007459b4925924a0c2c57d4b4f87e60fd44bc8a9507922a6a5a6c3f507f212de02584b70605249600f830516b917262e483e686230c445ae89251f590c461898310924b0c6c18848f39f2a2de2188c311170a0fd45a783c712290c46188891c86a30fdc1fa835086230c445c285f50bda04f40a288f30b9e076408f88e491e707545888021166d0c465c285f50bda17ec1fa83110af223cc2e78271169e2d3449283c911712d365a685ed0bf60c442bc8b890a9e38145bf4b4f87e6245a493c203040a06fc491c17f086d23ce5c283f31f5e0fd448a4311970a0c4447248b3916623cc49183cd124d23ce1e483cb125923961f983f5122a245c1e488b086232e142fa85ed027a05141fa8fb3169e048408f81d31f2a093c5bc88e50ba20c445b983ab122923961fa8fb111e6239412c89269f670fd413889151f630fcc7d7c917078e2472752c0611d493ea67d48faf16ba0c4c7d4c3f507ee2a141f98a870bea17b409e8145170a3ea41e48fa712de3ec45b983ab16f2380c7ca8501023a0c742e54fb1970a0fdc1fa8a8507e62a1c1e4896f1f523e9c09e8145061609cc0904faf86363eb600f8afa9f573e642024fa987ee0fd41e38a849f4f0fdc5464fa5804a2cda7d1cf9316f1))) (q (q (ReplayFast.packedGroup 6 0xa321a5c07d069522a610888a893f3121c27748d791fe3fb453147bf82ca05743b146af8d5e27e410888d68ea31d443df4e8f9d1e2dac48b47578c2e0a323a8c75104221d5a814c9f7041624a26decdbd0249409e03b808ea04b0b14632502396d63a3c47a4e418c2a39027ebca451fae23c23a7c211041a1d3a810c165203f18642038ca11ca913a630b84e8990b02cc642501d8a3e15e280dca8b06fa246a80cc51f0af53f867218e5895472a8c7f08916924f08647e38926924708647e380a91db63ec44914a1f8c2e13b24bec291051e0ba245acff502ba055c45a494b92fa096412e894a92fb287c12b897c9447161406e83cb076125164a2820b117127e635789f88f7f1efc3b6494f9446096412e894e9447260c12b8a229ed73dac0f250179266082c5004eeb88e63baa80ac84510f9219e09f8147009a36c2423cf750ab11c2630383890e112116422884704b6219a809ce15086d1f9e30987e69357017c02e89aa908b096412e8844a0230e44068500f82ba054c423500d84c20942805c165080d40260728267049d401e26984368107020c1a743d587aa172a7fbc09d1fed40160468dfea00702140f04f6b84c23daa7eec26d011a07926cfc5f30bf20984431c1bb1fba093a420c52d041a367a41bc841106e08441078856908321ec420820b10c54006159803090bb14ac42e4fff89461b9a5b5c0ad1d1e2dac1c58a5e937b0df44de49bb87120e0c4dd4c6398c60b2c63348a9915a083445447518eae08343a847e78c0e294a3dfc7e704161efa7fec26103763dfa7fdc51b037e077a7fcc613051128264ac8a0904b6294a762c079011d251e12c8946954f3b145538ff912512a9e1c48383154d3fe61bd891e9eb718443098a4e9b3f184c6cf48d991b2083447b4f3b9eb63cea7fbc02b0bfd27ce295852d13e53fd60b2815902be22b27f9caf11e113f361f78fcc9fe33fc416682d317dd3fc66a782cf17ed3fbe6ad8d4b05a22fca7f6c38314b53a7674e838107162a2a74ece9d12353fae25881989fd30f2452e4fe788a23f127f2c4730569282e52b895b04b6282a6c4cd891b2a0b2c60d455d9f6e15727f1c8f502a62562300c44f1f8917fe30085f30bfe17ac7f14d639b1e0b146be403d807a00ec0a7435f8a560a846b1835e9fc738040c14fd19b623f440084e09811a089470447a986f6025c3d44fe186f6244a7efc1bb1dee3f7609f820296d72dac54c4fdb85a22e627ecc007011d3f5e1c48a409fab05c40b987df1d361f0a7e9c093139d1ea61e480dd0cad1d5e3ab820f0f5139de2398e769fa302240664fad84363eb21a1c3430a1d3f3e213842d09c91756049852d0ba93f362958f309f9703941318fc98376093a7e3c16f02e6080270dce1b0ab13f16235849e95bb138c56e4c938386093a5d5cc8f19260b145d54fc3844e14647914fc18a2202027dfc3e706453ef62438d989f7717ac2fc82270a3215e27dcc37106da029c15c4fb7852a0a441b64fb582e60a5428684369f6712742bf4fb1837e080a6ccc20d1b313eb60df8e7a8bb3338c1628cd88abb36cc1b945598aba17642ac445d8bd617e4290845c9f4f05644234fa587b20f027a8c3731ea20db27d1c13f06e910060af809308011ab60308097054214cc3564fa1812a02ea731c2271cc53e5607383db078117562ea85569f1f18442034e33800e000c03344019c6610027c1c1bb0cd13e0605482069ed7071c0f046ad8d5a0ca27adc211041627f27acc3cd04ba1b0a7a8c0a3069d3c361c580951e193d2e0dd8ef69e5b04fc1034f1d81262c4a78cc3c1077603ac34c4f0d854214ac1af4f018c2a101a77ec61507fd358e0988328983b358c60e4cd185a20b2c6684ef5814e060a779c37d151102ae03a80aa9dd70aac2724ee181e203a41a74edb81520812767c38f0afd1a16231848885ab0b5434286f49ca3005c00e8b9e9b230e1c7884d8d984a360c1628d908d6f1b8c31286b69af31b4c35883ff080e0f140948e508dab055c12e86d49ad31b043444127824e307c60882c1180d049e0938d69059235e2093c2c5059e3632061c5f30bd63e0a05fc0c3024e02fa762cab1125e0df45544ebb953a290c10689ec9d3b0dfc4894e3f82ba38fa613cc2715393a6e07882528c5314b43148b789b3f0a247ba855a984f24641c48a96983b30746cf8c009827304c61382c318113a3e5b58ef29d1314b404987149cd718440af8389080d19566588e6b176500d632a8035193d39d673a8e89176e0b045dc4e8985920b3c6684e77865a00bc15c4ce7978e0b146734e75977e33541628cde9cd70b146594e638bd617e429084990af1393600a8bb69c770a841af4e2785960b446b446c39c4e32843614e038ade0ea26ccc52d0ab52e2670d8406970b1bfc3774b8387063d6a38dc15f0e352ca629e8b2897030f147d64b7f878e36625bec4dd1eb12dee0ac8f0c96f3056c75d4b7582c239d2584c46b16111d7e0ac875e95a7058c5694b7384f63d425b8c3c91e012dae1c48ef496d3058474d4b6782c63932578c0a515e11ae604e86b896cb00947c04b638a7a3cb25aec25b1e392d562ca8f1896a70f6c7754b4782ae39aa5a1c1691d892cde1ec8e628fab05ac74746c38c321b0a3bccb370ef21f5412b878e8ef3096412e8778966f1f0c3f4825b0ef52ca621a84331b66) (ReplayFast.packedGroup 6 0x1756090816910061f6c30c8123011a1d6c0a8808505220a5412c880d20ba144428f8809071208442ea8b830e131eb477c87fc8ce7057c38486731e39443e1c28a44a21b15a4310510b813e0e5c54243b78c060edc87651098a4215f2024c04906053d9614882ad1eca43f2883c4a90956180a882c4d5099e10da510c26d0245282e4ba8a43152e3d6454f450f8bce143a4c0c61b0afd25365058981129a0974510498184ae2602881c26d03c528267aa826114114406280834ea03717e42f5857e9b07360c80d8cdb0876336287fccf10a9a33d2051c0a306e143f629c8370888b2b1c0ee434785220ab40518371068e10da14cc445053143ee65d854b197d43e60298fd8832308bc0c850f7987e03f463f50f5813e14e41cb8370a1e705641e484049f1f058c7c74f818a8a3e02878c47b030a19a40c150ef86560ae2876c505069d43ae1cf80d2a1d305ac04e821f01a9424e29d90929caf395c03546418126190478e50e784ae396a872c20b2071438e02c81209d570fdc75550e18a0e071a038cf3b125d01ae035812900e14226307868b0d1a1bfc37890890ab53b0e09f824e9b9b183406e83cb1d851ea630887a89927166464943dd81ce0f746e681a50241437e29d857ea1bb0e1c20350db89ba3e6630a8f99212143660418ef8a1af19a41d340bf817e3b1e0ae8ec6a1ab11040ba50d38926126421b50d18be2093a055c0ab029d40de0418e0703bd10fe21f903694372a8452282591435433e212841f093d433629d8202a197038408d50c98736034a863c625032143160ae8161107d1ab626f86ac9d83401c2e64b5b8a3e3b0259ac4a5098d2bde59a802516b60c5c57b50c38ad640c257bc01d15ed43061aa8f3898e300940118c708d9b0f340ac86cc994342446508756a17f017475a50bd8a720db285dc1db03ae034285cc1d10cd142de23782b481d703bc07550b1a16216ca85ac19d1f1542ce078859f049d42c63888691051542be21184350a4942b6228852481d703ac00850ab8452034a760c61b045215ea74bcddd1d2d18a6107862885133b041444e7d81e239f2854c5970b3610da853c00d011d3746236853d086d12b625584ad07750a8e6e882a2a1470bb485183cea14b000c04742ef87e20fb417743cf87da0fac2d583ce85db0fc41f684a305d90a8e1f883ef0545428e34b86c4a0270a3c14d9012836b13ec0da505d87ca4172179c4a305e542861cb9084a13f145c28e8adc9b3b09fc29d86028c530e2c31442b9805e0ae2687c5390af134266ce818299a3342468782cb179d176684f8cd10bb10ae623d82b8a13f2f0c5db82c3177142762a083728a0b14242828602a13714f4301850906e938e627f84fd0c052d2e0308e3896932d2c5a4814e9b7b18640b28dbca13314dc29a8436a12f0a34098868b0c6a03025bcc16104163b1c5bc5007899a401a78fc1611e3d425604e816b0a7638a411180d103a63c8a709c16100be185c26d8e12a127088c7364f1f9e3e01ba060c15b0181423e248908ea1231854788508f892e375a846c61b0b95422e3078f110d9e1b4437f86f10aa642262f084eea10f084409250858a720dca841c2631dd942062298dcaa0ff1094216834f00060ae283ec4770c0541ee58a849e88af115c6e5507986fe0d7a83bc61f073a104a83ac1850199417e02c905ea0e7137435e507182c20a2a837c05907c2417e136906e9e57121c26e905f1e5541be0468122a0db058430b8adf0515197e26e81b10cbe1af24fcc4dd09da197c0d846bd8c1e27e21afc4db0c1e121c27786ef0dea1af41af506b9e3e01b2834c09d0199419e0b0884686bf1ac41af5065884e127a831c4db207d418628181c6a0bf2e14277505d84e6416e26b85d2a0b3147c783c26f0ba539be358866487f30fe41884a3b8c2e39bc143446b88d63d7a504c04b1eaa3c1c0084a0592a6281412d8a3a930309644c0494b9296282282bc6150c16295a824ca6b145609744b2504183264122819c4b12081406e2269032a01f045c7624fe389763f8a3f3c6110fcd3fd60ad900e9eb7183c7ad4fb18a7e3ec278ec20f1e393a0626f8e809f5b14fc7d64edb8a8a3b6a5b1c0a316c52d4e2cd8b529dd309ac7744df992fa37e2582cff51e01205e1968b0490272a8c80d8a988ebb1d7440b876a8ebb1d743b1838310251d761c4837b0eb9296e52f8a6306f6296a82ac047048601fc07950539a960094663505188d61392779cef3152d413e5208955079228fa826c5f30bf20dd409f83bea09726544cd825712754126076900ca08f0dfc54446278c2a189c77e50459456259412b8a1089d313a43ab4ef39de624623c5c7d104ae1e2a71ec6151c7a13b281cd0390ead410e0dd8e20a08311d42724ff188e60cb42724fef9fe23fba274ce4309d140fe81c8e58a07b147c1d4503b972a0b0c5ce4d9385a20b146c950399c86287a81bc44919fd40d60f2902703bd365e2208d96a067111421f8cfc9b071104223844d1b0540c61d483a1013e0dd27d5c6151f55234610688d0a05f17ac2fc90189bab31f40588cb686630cc46ea502d9b620352041c50d010540ae0108ba69fc7111406b4e9d8a46116a46bce9d11ad22d645a8fe29feb18547cc4e498c2e392472d4fed85ce062a4e6c20f1399251610785d4915322a44a24fe39fea3f8a423c613108e)) (q (ReplayFast.packedGroup 6 0x1fd6007878a8ebf18443af47a184ee09ec3c9478d8c1e3caa3a8c26103760772360c2251fb919c602e879e820b096c082464189be3dda2eac05914410d564088ef90f65003e1bb83550baa1d441bb8291052a0d541b78139001e3edc2f484130baa1b043b2435586ee003c1aa8671225e19023b6c61f082519c63fe876d0676190640187fd06f619c440443558ffa0d5432047718c321834414476d8fd60dfc404476184ba3732007c31b001d06de27d81b68eb304fc068475195461d6a338c6710ea21ff2338c37712f907de11590ea801f07dc00786708ea30de43f5474b85423a02336c61709dd0d5e26e879e801f0cec0fb8355001e0f7c0d987eb06fe0f14404880d07c20f4c714878310021eb419b80dd0b0a09e404b873b100e1fc40aa860900be136c1ab435586761d6c1c087ea83ef0ddc3fe911b0baa07dc3a8874b06a907de14883771f6e17e4149829506de051c199813f0be20f0c33682790a4e175488d81f70f1a1d648918761104a2074418882d20320fac2c287130da643ca3b0c15305220a4c19982790712206c3fa882110520fb406e84db0b0a3a24030879e8eb31d943b687610eb21fcc3b886110b0a43cc3b48efb0d951e361bb85d50eb60ddc88d913a83ef0f7c0fb47518eb61b06551880283ef0ddc2ea875b03ee0e2440141f786ee446c404400f83ee003c3fe464190060df43ad400f801e1904338c3c510060de43f58377100e0a3c14887990e7613747948f9a8c830f843c1435587c21e32007c00f06aa0dfc3f5833b001e0d541bd880286ab07dc3fe400f83ee1ff4338800f0fb6097412b87c916aa2032007c00f0c820a543608355004a3312360c291004a330a338c00f078a44f440487db04ae09743e4880d0b2a186c28f84d70b9919061478291052a35241aa8d468c7f1a3c5a3435787da04d431f87130d820d5a0fbc37705220a4c14a8ef91f6e0dbc88d85d50a4e17c42fc8091027e051c1e183330ea219b40fb86710c821db440e87fb188a1e340a980dd16e61e82622c377223617543b68aa307c22092320c3771f6e149c14882951df2446c2ea836f0ea2024433681f70cde09e4320829106ee0a541b7814705263edc2fc8333027e17c41e1852710021fc440683ed0b0a181c36e87f989b6201a3a5c3770baa44e41f0874a8cf713743fc466d85220a5477c87ac8c830ddc148829506de04fc1498fb70be20f0c2ea911b1df21eb4404875b100209e455183ed10063c543c1873b02a603746948640850f161430685b4801f0a1c08c8377001e0a4414a808f039e17543fe866d051e0a4414a8d1b06aa3462336ccab06aa009465445d585220a5488e4287988a31c414381e0870719ec5ae4287841209541bb82870eb62e0c1c187ad0baa19b434387db02ba0a121c1c291052a3be410e87fd070620222eac1f71da6149c2ea428784120a4414a822904361f6c40487ad0c2614b4143868b0cde07dc769809106de1ff2638cdc10eb6072412a8433001e31c41e28377013a03440b5913d8e76200c5b387da9b832a8c4018dc12277202489cc38b1c6b0cec3f54dc19546200c0e483770866003c791853b18e309840e34c4583b607441478c71194e00746224cab804a32aa333c1450c05196e29d820083d307a40da86671b8244aa0dbc22f036e196c71a513781ca092a89ac0b1191d1e2e14782910f1639d4899c017225b44b46004ec3837608040ff85f11d8544c60c1818aa25f187c742478b8f161faa896c019004a2efa80cc4dd0f41369e2f885e70af51eee30d90188f170cec3ed8291051e0ba4896882108fe186480586cf0dae1bfc3488e55024a082424e8187105a366484387bb0ed238746d381bb0f1544b64018615225a402c3ed512d8c2a0a4414782e908fe1b4437884ef09b6137419a8794a25711a40bd51298be217327c4c3d91f110ec602e816300d90d5e1ab83b0a24b027c892512787461b6c1ba497d893a25f23f9c291052a0fac1f783f10fea1d643f9839122394496148829507220dba891d123104a185441651238c1e18444104f8985260a547c4512189b6390288fc783079a200a88ec09f06dd446e29c8fb6a23306ec0ef4d2b87ae34aa88bc291052a445604f839506dd41de0b59076a22714e41c78fb6a223096c2db4d6580b20c8a695c0e71dad1b0e1658d6482a31e0c361880302a234ac837875a9a57056c39d41518e76054406c80e50f9209dc073880107da01640918141100e3bdc69584bb1a5244445c1808d0eb5444609a86f5143e1f6a361c6c30fb53bde148829309b2136c19987f08d87054402c8d2b01ce200407287c90d86135c4064d2b851e0a4c19146c382ca09643614d2980ba1e620a8c05902a12a8e1c4837d1546202429c87fc97070a4414a8093012a1c22551c37706fa17567db87fc86830f1c37e41519dae20046d4812302420214046815102d21d6c3ed873b100617543e48aa3101a0f1c1a082090422082c40487ad16ff06ec866434185220a541a087fd06de0ddc1f44aa390061d6c14882951e963bdc2ca87ad03a6082c2e785e90c360dd4403880915463282361c28f05262dfa2eac12102d2200c0a88ed710020a3c14985d50d8620345bfc32309762dfa361c5d5024205a440187db024602343ad8ed71002417414982950a3e0764404838904221b0c69583ab1a51) (ReplayFast.packedGroup 6 0x41c25382270fd6001414782910c82006469a4641800a0a3c16280171961129e0838227000a0a3c1abcbe7052b00945d9400f852a003c3c5810707321d0c3ed800f0f16041c1cf83990eca05744038357000a19c43ab86871bba1274113818b02ee06c43cf4485873a129a234c61716f10a5614a87da885f0b2c69a4295800a003c6de429397d20b0c5f640f7858a0b446a140bb873a4252002c8070fb6003c30b867502ca3c0436886f10176190400284ee817719d400787db02ca3c0436886f11b6a407c12a86170ca20824083842f05220a4c00284ef09d6136426e872709760ccc02d806d009e02ec3c8853b1c52069c6d6824510c502ee3ed867502ca003c78086d10de2185c00284ef0e4e36d4148829309b20ccc02d806d028e041c14a865121ea13743cd86cb203e0fac13a8209012e18f480280f70ee5001637380bb090a11fc00281070a920a3c1488da30bb2079c23446e788fe19ee104818a8ceb003c3c581070ca20e744014651800a1d6a253c3df225d120e199833c88d305d433a821681771fac08380bb073e25f205dc0050e461f6c007800501761d943b490910da21bc46da86cb1bba18540b1901f04aa1d347998de716d212ec219c18d0853013c0d340bb820e0e643fa400b9a1e0e8c2be40058016082408380050852127489881070a761f6c0058107001e1e2c24e8399017608240ae8433020e003c401901f04d609644064433801e1cbc3e68619080e1b2c6ee87930fa23b340c542a789ba120a135c61b203900de02f8a7a801700dc148829504d6079c00580bb085e0664007878b020e0a3c14984330ad6061c3288bc917fe2fec5fe8bcf176e3024234817b09e6129c22582a68ca319440128bc68ca3041c2a48291052a1124328851509e600945de46518df219440128bb122562ee2219c291015a1e6401b810704d60a5477c800f0f160824219815107461f6c0bb83370c821b9c39d4433820e09ac29d8209028e10cc33d85788867052c09f8291015a041c13582951df202ec217800f0f1610cc21485690a3e0e8c2048ed70b42367419b84e48dcf1b2474386f28ceb19d4324467b820e187c6d2833c8b170b4468840378b1600dc39a426b8fb602ec3d0820b0f4a1eac395879104d61b240ae8107001e18b46da86d11e261edc88987b107de025431e80df01b61ecc695877686bf36dc36440bb8fb6082c3d6873b06be1f6c10481070376196c0bb853b1fbe003c05d877110063c443658ddd16961e6205dc0bb0f3118ee30f83991f6502ee08381bb0cb605dc5bf809102ba003c5a586610c6a1e2c3a88399010a02ec2c5c0390fd5120e0bb81b086bf0824083829105262dfc0a3835f0fe10ffe13a80dd1ef50d7e6cf833284d71e4402e872a82a314ec1024107820e1e0c373810707fe09ac1f28150820f041c3e48295052639f43ed8809090608441af800f10020f241f4435f86be200a241c3ff0c760ffc7c4848306be202400788010f061d7c401448387fe3e241af88090d96377437384830b16200439d87830eb6200c69487a90f5a099410d8ab9208605dc0c681ab0f31120e241867b0eb51b9e08387c88cf7445c3fe463b87ca1cfa241c35f1012003c39d88070fd6200c241879886bf0d7c892833b05220a5477c875b0f3a1faa1afc35f066e1fc21afc809001e0cec40387eb06be1ff2241c48721b50ffe083880905260a5424187c9101a39f4303880107da16142c583ff0fe218ec40d43ff901a0a5414981070f9239f440085851012181c1ff858b052a0a4c08387c91cfa20041f6848310120cec40386e70fd50ffe2c5880d052a0a4c08387c91cfa20042c283ed1012181c241800f10060f1c1ff86cb0ff21b622c5c27b0f310ffe30883fe86ab17c42e74107820e162c148829506aa41bc77c875b0f3a38d2083c1070f05162e404858b0c0e161c13b848310060fac31d46418ff219ec3ca463b801e1e6439d88072122137438e4355a0de0cec408410786aa041c406413387a60eea083c0f504ee20241488293052a161c3038107078a447c1e5880109061cec4038ed707760cdc09f81410be21fc46948ef706ea0fc438987fd06761ac472287ea820f041c0ab87da820f190409987f30fe2120c40486070f32096c2c380db04ee003c147829309be1c6438987170c761b4c37d810708064444027878b100612ec32bc409064504ce241825b1012181c2c380db04ee1e6439d880702aa017426e865702661c6431d810700360412320c4831012181c2c380db04ee054c5c187990c821fc432b805d0e75195e007865710370cdc401464187e21902384c67916ba06cc0f0458b901a0d567c4827710120d5440083ed0b1a162c19d84830fd61c244034811801e0e9c3c5479d90121cec40387ad0c53183c24386288e7f0a3c14984d71ac91c2630786e789b6121c350458b8fe20cdc1aa458982ba1d5a241c80905220a5438444818bf20dd21aac8072246168c13b8809001e204440d835507d61e7439f84dd02c6424486d86cb1c82120424186d90b12162c37348119006448c408873a8e1314ac29687088e4f137439348118b1a0fb413b8809001e4244365881d0a56204240ec00f21221b2c1f6880905220a543fe8ef90f5a14b4408c6d909ba1e621aac291052a14ac29683548ff7300c60682c318411eae3d580390e55)))) (q (q (ReplayFast.packedGroup 6 0x1ee4194c219031508ce006812f1e2a108c3cb816f100a137421587690d7608c419487470466208a194c6170d7610ac006812f1e2a05cc0b88e21086216cc3ab868b0cde178c38b83290e41178e2f18796886310ac006812f1e2a05cc0b88e210f2e1c9c3e587410ec61ed4108843104323b8c1178d168e4f1c5c390871b84220e246de47178f2e13740b78233885219ec09242318d7610ac3b4817302e204bc71087e10f861cc43aa87e50462190411987a68d7704bc0b9851f0ca7089c0ef4641871239ac10780bd0d9d08ce3f0879700ba0fac26e827b02e605bc7c084310ee21f7484887e50e3614ac11986ca8bc71f2c3a087631dc608bc78e442b801a05cc35d442388fe0034097879702e6108c215818903be0774288851f011a127c2f187690e2e194c2188c270c82137414846538f2e194c42382110ec61c8486d87668e2f1e5c3f087310fc63f5c86d46538f2e208c3a390db105519063a785b30f79178e1738f14801b1e0439c87d9001a20120dcc61d1d3d00360aa800d02f739640bd8796801b003412b87d8801b05cc0b8812f1c4200340b785e30f4608640dc45e382e605c40978e210f8605542f1875304161f3c3cb81550b0b13742c245e38f2e05cc0b8812f1c421f0c11287cf03be137428f87d3041a1616214875688cf38743aa42359caa377c0d842318c3218543f141f98f86036c3bd41f189ba40fa0dcc1dd1c3a023a0d4c4dd0c2a3af46f3412f8f2e08c4104812f0fd220bc3a484dd0c2e05840dc412f84621f64097816102ba0894390412f8fb21834118820902e605c4146812f0b06177c2c3824d0f9e10a4396412f84620894097417b89ba10a2097c7d90c1a08c4104828d0d0e1e5c097817b0352137410481b988520a320d4c2190f7105ee3cb817302de1d1439484dd1f021d7c3b8873d0e5a3f343a3412f8fb218341188209051a04bc34586ff0d1e1e5c0bd81a90e8a1c840498b730e6e089c3a38717017a1ccc1c483390e8106a614684290f2e0174146868f04f61d9c049813516e60fac3fb881f1e3e0ce401c87ee82f71e5c13d85e309ba1d143b3805d012604d2097c68b0cde1f6411882090f2e05cc0b8812b01b2092c09785e109ba1f3c12c82190f7207e40d48c9d002e2f32097c17302e20364125812f025a1a1c6ee87d90c1a08c43cb827b036206bc36c846703e21904299852b0a5e1c9c0bd81b9046a16120dcc7a30ee21f4a0bdc173194a05ec32981b88e4f096410c87a2837308d40dc46418e7a10a440a41f18d0e37740968797035e05cc0b880d9049607c43968259046a19020f8c17302de3e043438ddd025a1e5c0d8827b0c1a04bc36c817101b2092c21487b90f9e07c412c8641994a161600b8bd888531a34378868f0c621e5c0b88a1f08522da2129c5830b0a161c7ea42318f2e09ec0b9800d02e207740ef82310eca1fa439887e30f86017426e860904a60934125875f0e4e1f7c703858301b21e9c3bd83ed0c823b443ee808f21ea42ba3b2c23102e6077c0ee87970ede1dcc3bb84dd0c2e05cc0b8877904960364126858303be07741298e070ebe1e5c13d800d011e42bc3b290f50eea1e0c0ab825d0e92206402e8ed08f071e5c13d87250f0a01740b08ed08eef1e2412e882e8eeb0fbc1f6880e8ee702140b9816f0e4e023439687cf0ea642bc0b0865b0f46082c04987570d1618d405c8039031612743e2476f84621dbc39387c68edf08c40b981df0a22202c38886890df61e0414387c704a61ffa388c60d20e22d1c39245b3841608343b5423182e6077404281df0f2e05c42d987e9105e1d2426e861702c208c4838868f0c721c443c780db0206013c0d384bb207d1c462d98749105e1fa430b817303ba077c11890710d1618d40b0808502de02343b790af0cb61f04049820b195e005c05c42318fd205843cb805d045a09ec0b9816f0ef202343b790af0cb61f04049820b1dc61d5c11782310d1e2d0409a45b38fb205cc0ef851103ba021430682590ee616cc388869120e20a2c392815d011a1c822d9c17303ba02140ef85110ee60964306858702e216cc25d81a700b2013c3cb82590c1a2dd4392477384b218342c3817102ae2d1c06d868f0d1218e437d8103085216ca3b2c1730f82077404687648ee305cc0b782210cb51da63df87e102be1d5227dc4fb1e791d963d3825d0ee91d7e0b9816f02e2093412585f11e591d7625d81a6885312ec2144431886a05cc211843102de10ac7c0875f043608743ae475f82e605bc7c08435084610c42158e1d0cb61d723adc4bb207108ce11986d88e9b027c85047438c2a136c6f28ebe8e7f1bc40b784db0e2b13bc11bc47f031507be11b81ef03e21c5239dc05f1e3d041e0b08617020d1cd60b087568e5f0584831472b84b241c2143c3cb050d1c9e0b9817104ce44da35dc08d044a077233ecf1d0cfa2d72129c0f104a5155e0b9817104ca3882194c38901790a8615086ab0d760ca42f08e3a86bf0d7c78940bd8a5a024c31a866f0dfe02f478e8557010a3c2a391c3611cc91c660b284db05211c5e1c58fbc8dcf15842b486028ceb29ac4b283cb14cd19c61e686fc8ca305640ab815510f1094e0b981710b3e094a320c15702aa1cc2253c83305090a4630b8f9c851f0a3c5f782cb1a9d0a3e16282c317ed041e56f8756801f00e478f4005801e) (q (ReplayFast.packedGroup 6 0x2afa297c0b3016a2b22294c14b098204f427180cf06b6119c7c9847f15260c1418b852901662b6456b8b81157914a62338f9316ee2db45c08af286b70d6c47244e388ce0fd41e285f50bda076c18a85d089832e1c23343ad875a119e2f685f5078a0fd423385ca87eb0d6c1fa8b4e88cf0d6c1fa84d7169d0fd61ad83f307ea119c7c6897288cf0fcc1fa864486ff0dfc54343d185ce0e8a1d7c57b10250eb62b582e71c3d0d6e13683c5027a0514871435987c23c82179c05902450aa62fc85eb09c613840fc857a84a7251c4a8423791be22ac12c88ac840f075c85c41f98a42146421b41f591860e244db41ef83de24441bd890a83df0df435a4035801a07bc01a826f0e9100d60f78035001a09b413781f90f1e20bc00682551cb60cdc0fa882683f3003413787e883df00d419a8035001a095419b81ef0e821cc474583cd04da1c920f7c1ef02c20aa410341ef83de207c006825504da1e843c441ef8f2e01740f786d30c6201bc0fc8e99001a0954136877b03ea1c420fcc79709ba003412a816f0fda09b401c87870fc21d8c7248225046d07be00682550d1e39643f0800d04aa1a3c72c879700ba137433281b11bce1a0430483eb0f2e017413d800d04da09843bd82530f8607e438e8b5d03de1e9a154c16302b61f848378754846714e42bd420782c605543c341f58c861e5a0f9c61509dd06a602e8784806f0f2c3c54035801a09543cb880503e6119c02e80370cfe00d201bc16300ba14ba01ac8050466119c3eb81f302c61e5c30a83eb09ba392c56781a9006a38f472083ad075e081a01ac79700ba00d43c2801315a500d60b183ad075e00dc75f80351b6a1b44780403782c61e5c02e861503ea004c01b41f5853e18541f5879709ba09ec0b9816f06ee0aa427786a10dea1bb4293835916e6377404881f503610aa621d8463058e144c37186e50c461b84245837b0551081e1bb829f0f2e137413d817302de2df42768eb30dea149c1ac8b73012207d60fa820706e61eba01ac1630f2e017430a83eb09ba09ec75f8eb50c5a3a441ad8ddd0db206c40fa80348353119c40282330fae392c0f987970c2a13740d486650dea379c79984ef087614a20d4c7970fae058c02e863100da01bc30a86d3080a42441f5827b1c962b3c16484c106b604d407c83d10d8a1a5c1798f490351130602e84dd0a621bb46ee8de703623d242608c9e8a63137479984ef05e6130479c45299e921a5c6e442338e7220140f986150f2e137402e81630d9208cc276870f0dea18c46f442338f2e137402e86150fae08cc72f879700ba058c294852f8d6618cc6f545298f2e017426e82330cca06c425e84bf0c2a0fac13d8acf0a520b2c0098ebf15a618b41e385a70db23b24298852f006914a63cb86651bce392c567805d09ba06c423284bd097e058c30a83eb04f600dc3c282c7078e169c7a48ec90e261a8c2948dd28467058c119464382c6017432146c98f2e20140f9805d001a095433fcf2f1caa1a3c31880130d9107ce3cb8805001a0954233805d03e61f8430b816120e2190e34782338c6237aa0f9c467100a07cc006825504661dfc3bd906d06761df2233c1f30e4a08ce136800c83e71ce4006826f100a1e8c07a87a50f861fa43eb81f907e218242c381550f2e017426e827b04661d54112873f08ce19fc32185e503e62d72119c3f10f2e017426e827b0f521e9c11980930fca190c113873e8f530fc43cb805d04f605cc0b78f8104321f7439f80950c851e96006880504aa1e5c02e80511e5d1e8e130800c8e3b1e5c13d817302de3e043b887dd0fca0dec295871d1f1d1e861e68e8b0fc51e7e0168afa892f125c24884368f3b03c42cf82611f911e6e078859f1e4a0d34127479982ce382c08d479580ca00423c9c2650eea06547c284368f23014c33d478b81ba36e46b486d48f0b058c6c54783806200423c0c935127a254c35689568e1b17e42f58578891f056c01c870d0d7912361398122806b00d48954415891e1054246477988e641f2002c00514111dde00291048eeb00148034773800a434a3b7c0051d811dae00290a88ed300146e840eb800a03aa3b3c0052195038600280e08ecb0014847475f800a42623a9c0051d051d3e002909e8e8f00148164745800a219a39ec005124d1cde00289228e6700147f9472d800a3f42395c00515b91ca60028b088e4f00147844721800a361a38bc0051bad028600280a08d7700146d8467b800a36ca008c005002110de002843688cf05cc0b784670f4d19b60b9816f04363872333c1430ccd178e0b0828c8b671834395428784ba0a1a2c6c4dd0cd916160af90dc8a6b00bc878446b82ca328221fc45108d510c630c900a88570e6c87444298b263e92211c44d087d0f760b290c48653186482b423384f23a22118c6131f7905ee29a8fc2825f184c6cc400d8e721f64402816102f600340b98171025e38843cb827b02de108c11987c30e621f8c02e84dd08561aec11887550fca05a430e815b0c1e0f743ef83ed01be163474483290f4d08ce211879702de08cc21586bb0ed61d1c415815b09ba10a433d8756846708cc1bb84230c2605cc0b7842b08621614390815d04221d5c34586ff017a1ca47c082190e7a3f040ef4585886205bc33d81610b0a1e5a218c42b0c2605bc3a2876702c20844146868b017a) (ReplayFast.packedGroup 6 0x2a6c50b82591481237e7f580010bfd23668878a26838b06540e2824e906320c45fa48d5885a12d42a38252919f19ec1b848ab84ae2852433c047033115b62b68a02827b0e1409e4831802e3322279c07d09e520be49f825d139520b629c8980829305241ba47d78fae094a415c50103c520a62f985d0904f022c00847698be21da2412c08900210c8655d83209047141c3f245f781d60ef20a1c1430bed208609f804d014102ae07080aa848f091c03f81c6903f1154292481d879a258240dcfaf1229206603a808e902f06ec3ee4815883614923e7c02318511f163e28a448dcb15043e746758cea1b947f48968857b00b404f82bc9023107421385248a8f11b42a3480f846e22ea406c03101c120264048905119e0834476480b8a16077a404cf63041608444ef4807920e23b44578761120120164cd8ea51465200e29f8202900314fc73d4637812618dc77f47ff865e019a1a3cb29068e2d8a3fec8c7137626fa226c1f513651126224844d1fc634022dec4510b7a13023fcc971079a0f1c4bd47f78bf217ac2bd47f58a8a14c23f9c5990b3a1dca3b4c4b90ed11fbe2f887ee8fe338c42bc853b03051fbe25c853e8fdb167c74d47eb8a6e060a34cc4670d311fa6633854d18d51f9606782ba8fc73c641a447e1843a07e42bc47db8fb640ec16890248fbf14ec10e826a8fbb086c73d47db98b631841658b928fb321dc41e820b10b51f5e7558541086d1f4e4788a3d06fa29023cfc79f14b11f46425887711263d6444c47cf855a11f23e6c877112e083442d47cb98c62e623c5c9d30f1629423e4c891078e22623e3c15f10711f164bb8a991eb22a823e1c59d086d1e3e3c78baf016a307a1a1c76b06851f06625854b18991efe5218919041627b23deca9915420f344bb47b9912e0e24449453f8a8614fc21b47b78a5a2352259c4b304a51ed60fc81e08f672efc67882d119a915ce16982c7172915962b2857304a51e2e10788f48f131e2c05b87888f632f9469282c51a4d1e963d287b11ac2153c6ad47b18a9a15446ae47af9322082c46447ad8a9a35423d5cd8d1c4e301c1618c108b1733443d5858b17a11eae16182c517ad1ea63af85788e930314064814e851f0a3c3a48d468f4f319c7ed8c5c8f4b34cc697854b1a591e8e3bd85f104d51e8629d85788f3f276410788fa8f1f02dc0588c968f172e9405a8bf28f1302c4645478797ca3214696478595760ebc0fe84f9086d1dfe2fc84b88efb2aec0a780a107ed1dee28f87798c36173208fc1410276047a3b1c5f10bce15e23aac39f0a8d1d266aa82d117e107160e284368e83070c0ef473f99960b445da473980ee0042333c76b0ccd1cce33d83748e6303ac1df47258ed60eea038cf3b11b201c2391ca390416279a390c151040a11b424f45f78bee0f0238ecf251ea91c4e33d836e8e2314e47dc423f847e090c0d3466789660c0a1dcc3b90ccd1c3e3b583c08df303ac17e804c8dcf0bf41de46e5879a0f1c4b146cd81da1b2607480108d8b2fcc1628d528d6b0e1c6de46b384fe02740a74681844614ec1cf849d130119fe031833c8c8b3e2c04142d985b21c8a1d9c5e908250dae1b583b3076a18ce12980cf102d18ae30e83df0825180e0b5809f202117ee1958e2c8beb00ac013814e8bdb3b6c1a645a78212053a2bbc539072e15ea2bacf4d044219a22b7c047029d15b62c3825b0d9914c610c87328a5f14bc29880b7016631ca298cbb3016a2e8a297cdd5177d14a683285248a2b111c0ba40cf819e1e7a283c0cf0ef1141606786e689f3033c88343b7819e0eda279c0cf21d902ae06780aa898b033c26244e3819e43821a5c0cf06951326067909a8983033c83d403d819e00f2233c0cf0a09106e0678e3887ef033c68443f5819e36721f9c0cf16290ebe067850686bb033c777407d819e01f21adc0cf1d4d0c860678e00863f033c3904311819e18aa144c0cf099101d6067807484a7033c301414f819e053a0a5c15704ae0a2471141458ebe15ea09ec3791515033e09e84e3019d04f600b80cf84a608240678af70bea052c1f983f7027a05142fd8ac50622035459880b7063e2c04190857710262c7c3dd81d3049e0d46478891d04b2238a190c3111662094c104814b027a03542f683f307ee17ec1d7431f802a2b12188c2530412052c09e8311010a033455284c086232b14580832106220a7418f4321958a11fc0678af7010a0d745738321063f0064592425388ce13cc5568b251f5213cc1ad8467155a2c941fa8311063e2cec21d83510a9215bc59f825309f2145420d86f889e7005c271431f819e0c7c57b44e389c6007455e44e3819e0c6c57b44c180462c92233c46715b6005c598446786b6089c260435b963a0d6c0128b4487f3125421b43f587e60fdc2ba82e507410eb620e8dca86b7033c1898af684a713cc27a8253165d0d4625184a5165a2d3458c425386a22c6a0a6c25312d1033e0678467029a15bc1128e04829b119c1d68acb07f1033e06783f5029a052c1f983f7027a0d6a0a6c0cf029a0fd4260c3f307ee089440943f587ea147c23343ad88ce0fd428f8189019e052c1f983f7027a0eb41adc0d5102605365ab80251661033e06785290621033e0a584c1027a138c067835b08ce05340a2852f15b62c340588189169114be1f983f7102615b42978b03016e))) (q (q (ReplayFast.packedGroup 6 0x1f165338a09175a03fc217829306ca00e41e5891481ff2eb45ea80ff05a2326407d8c6c8c0f067c0d1820903960e9c1bb84bb14ce1f143e8842f0526181c1b283cb0c1a24545bc89e886cb2a7c550891d06ca42242c447d197aa0c240dbc1b700322f623e2cbbd06c22e0233ec14309ae089410c822706ee068c25d8209094e0cec256460792ea22c449d8727128112b645a87d114162f34720846b09ba266a253cbd7085e20cc6de84a70d160cec50587c5116627ac55e80bc88d3108c22584411b09050e26b82250432089c0c48185033e068c7c5814303c606cc32288a1095a11a41d483a70c0e29944ed8a0f11fe298c33e89608c0f0a3c55d83691fe2104420784e3000e000c3ff8ac088d3068c0068f6905b6413437284d506121c920a1c1a3033e3e2c26b82250432089c0c482090396050c45083a906ee12ec533833707730d0c5f383b9148a27bc48d88970c1a2de21dcc4870c0e246452189ed16f222521b2c36514b224cc55a8a0108d2229a1b2c48713fe295c49888dd1149050e7c5833b02850d0e5238a9f14f21cbc44c4143a14a3f641bb800d097605b41d28621116a13542678343066a0c24033814314b622845058be906ca053c1dc84d914763904520434389aa0d9c15683430eed2fa67d183bc8bcf093412585e7026e104a5f3cd4f17c300946654bd597ea35341688d5e836f30645f08bf517aa06dc60a4bd99a3e34346b981b71add22ae4558a3097af33240128d4c94bb0f1c52e4bd18bd2296a5e6ca4112e6097454d4bc98cba204a5decf8b0106093412585091dc12ec607383bc89070c242414baf9e4e36f47e94b8390262e0c82985fd0b5e25f252dc5f10bf21f5a09ec13d14b52e9626782ad1dd60ebc3bb4b9584f642fa5c9cced194633a40db8cac97131f3c07f45fd99ea00946bd437f8be217e42fe87d6827b04f41bf46458c8a3d02415c08310560d3a5c1c9b9157e226454d90db153d2c260dd88170be209323cccb090f312e06450828e96ff304c6c98d6b059636125bbc76b07852b7e07082db00612ab6556800100062b7a5b1c54f0aa231ba585ca4113d6083454c4adb96a62c2c21b495d8c222e24308855286b70d6c56d895c969f2d3c5b14b738e2e17325b6c0cf029e010c0084b6384da2d225abc6bb00612d3e0468b08969b14fc7364b49811a1e62584c053147f1aec6ff456f808615ba4aec35b1611105e20b8c390a29224629c8ece8f4f1e9c4488b9d059a2e4a448c2cf05a63182217c955147e0f2c5234293909622441e5889881ef10bc07b829291bb184c5bc43b793de082c522436386c60eda38fc8dd17d6257469c45858072058c38f858493c328c4483820b13c1294e30690b092a7254c5294b2d848a2cb2032c0a700c9202e4058a06968b3b6c1d14b4190da21e24aec2c51a8101960329000927b2214108883a915322a449e88ad041e257259fca6311fe0844513442f9a7a10bc5f34821828e208214ac01905292cee69d802519710946820824d03820944008813f028200c2051c1c71e82028a598c0530ea52cbe0ca900c95b7065421b4a0783be3d740f248dd95b623745f346c58d8a352a3c1c04d0e8a1e0a475cd25004a32ba03ac06700e9203e4a582370712253a11bc237101e23ec12b88ea929f253c5034b2d896a168215ac2b905692ca61698bfa964b0af41744b1f88de0cca58ec17115ee07e258dc13b1b552c6623787e4962b094c1f984e4961f0fcc21b42b59db60ad4587847704092c365df82cb19bd2c267508436960714bc012913518012c061b8881295f714fc1004af7896212d41884af38bda3d02573c07b038d2b7e07980ce8f831f046274add9c5a0ba256dc2cf05822fa256cc4dd1c812b5e62080fb19012ae64b98a4104ae285a3abc757051a28367ad8ab0940f2ae4506825b14b125266be802519ed22864508949140e291a556caad05751fb63f6819b216519d633a897c943b289c532825d12c1228650e894890db228412c886c95930e4c8424ac59a3a35c46b681b71a152afe54d8de115192af630a860915352ade67f85ab19ed03fe55b8c5f01fe30ba55cc94f12b92ade08080fb19212ab66f6850692e304fc4b84aa58ed60efa3f7c5f90fdd24d686c83a480f701ec49a4aa38b6233ea279c61f21bd0ee61dc84f29527186c2bc44b39f9e106a257c4af096529ee55b88fe8a3b147418f427f84fe14ec27c4a6b89a61ea2533ca6111fe26944ed8727144d285630d85ce941325044aa88b112ea1c9c49d4243848627ee7b081c693cf09bc3d149df8a7619aa3e7c025003e1f3a4eec0e510cd27667aa90b3096d264612e8a029303064c0084949929225e412c895492fb35d40128cee92f72ca470a8776831f063c6e38f4892e304e408d47f987f61fe21f6c15707d91c9e0ae87268ecf00343b34927888e2cd239bc5450e6d1b9e2cc89268a1703bc37342478a16091a4b4c421069d258e01a801087ff3d9484243ed87da0ffa393c4dd21c919ae7e38726838b03a40e241b59ef219ac0da40a184063f1c0504803900605bc0ff495783fe08140b9853e8ea73f1c3a948dd859234d23c5c211041a2372357c6af0f15254e496820b13f5251e10589ea927f2774481820b1455071600681c504a124d603f814e924f070c126437f86fe2a62491c08901a124060e0824a91cb) (ReplayFast.packedGroup 6 0x224624e818b02ee22d43b18a15106207940ef90a50fe2181422688a1095a2f340dd87bf16fa448440dc3351351189e05f849d0ec60c641c981df069a2c440cf8eed142a0e7c1cc8377097600d47f682e102ee133c26a833511921ea430286270f92206c0ad873d0c8626ac54b89f91365190e0ad8dbd0f7e082c5be9121130d189e4188b3b0bce1efc4728b7d0c86189a3c2cdfd03b9171626685c514d51c8e3b887848b732524391424382de16e2023c0470485216e10e89de90ab015473047f98a82283a3cac3fb0f291f8630f88908f5b1674597479385c6420239cc1730e7102f610780bc868f10841a3400582e200123b4c5f90ed1170e25888d48b7b170c2de47858a761f823bec16f0ef91dbe0b987848a53114429445578aae1e4a1ffc39307fd0566006876e817f0c540cf831906fe0e6c4d184d70c4202fc1bb8035066a0b9c55d81e503be02244648159140e3f3c2714159817e135c25d8f8b10b61eb442a8bcd155e05643fc83cd224229e24d1c0bf12f700d45a74909921229cc38d8a768e7b28cc5219121148117f616e803086ff0c5405f837f20690f2e29f873c86ff0c5405f81e503be01dc0cf84d7063a0cec184833506320dfc25d80351b4236a41e5897b1026310c42d85fd0a9a2e0a4bbc059011d0dfe19d837e929308444e647af8f5e2682464ca3b037e1dda3d6c8eb0f5a00944bb4855967625242a6867393e636021dcc13f028e0ee21bfc37f05c202fa1bfc2e1066a0e941bf837703be3fb40bb81b30976135c26784d50e6e19cc25688ea8ce722d446488551eb622d445488c90d5e295c45f89a30ce62612464c6af15b201c242dca99112e2a7442d8a7690ab270442a88c9135a26fc0ad912086ff00d443884cf09aa0e9439b805909ae077c310831906fe36a416d8a1b06e92c5e070812095bf01cc1ba4add8cd20e92562c3e102451d9e0b487669583208410147ad8f5a353a4bbc977199d20366d08da9101a048239ec8210e792af62f4837e95570b741994aa982c63e9a4bbc54d199525064a08977041a255253ec1871c5e060a533c09d14bb14fc39e4a5b987a005c5cd4a57906e01c45be88bc949b061c76d4339873605ac19c8b2501a928ee24a817f0315286e0cf8644941f0ab41b64871862a02fa422d015108a21c412b88508c0f24c445b825d11ed0f2e071804c8687181c1e5834294170b5c1708b168f931f2444949bb93760532234c40f0c41108e234842319ba10f466c40eb81d62dda4ffcfd91d8a233a4fec04716d911de2f48a5b08ee1a4a161c2c317b926f66a88d57058a2fe24ddc2370716253a4c9c225011d231612b89928ffb1ff44dd88c5119126ee3fe89bb137927ce0128cfa93df2d5c00849e982820cca4c8c4db111119060ac840682bf057c32048c586f60e24462491582d20f8476f48dd839642ca433c169024235dc43348ab8032008c5d148a594ba2992264cabb084e3bd426447ff844a3e1a2dfc053002116e62dc85bf0a361ffa12dce650cba3d32116cdfd1f22109c387413b828204ec08d414d829a22ac4c8822d04b6053244dcccb198e152c667472f86722b721e5c3cd07962aac5268a7d0e5e226a3cac7e70c16185455a467d8cfa094a031c0630f2921ae27c8ff104a5216e0b1912086ab17a41aa47c5a0a62e4c0128ac4829303ec63f40bf844e062405f831908aa068c0cf81a50412076410c8225024605243e28fef09ae14946f888a08f8b0afc18c812308aa003425d837709ae3d0c40883090e4a1f120a4c00d0632048c0a484bb0676299a33ac9f313fa14cc5544149863211540a484d71e862044292862106121c9442d8e8f0ce9216e19a884b957612ca0a4c45507520e9416d84d71e861494310833509fa052425947ff86421dd23e8c37f06e11e9e089810d029d19f619084e4817f0c6405f45e78bce20f2321c4db1351179e43b889510b61c9c42944a790ee212c12b886a889b21dc44c825d10950ee6026867a849b23e4499825d1171050e031804c81ff18845d240bf828606240cf81a3034a08241138219044a03fc09181cb226e09340d181a50246021425d8a671fde135c1a880bf0716286a126c1a3033e44dc0d28123010a0cec0d184bb09ae09348298fd7184e0f7481c84dd0899093647283510652057c5d78fd7071207d41468643112d03fe12682250432089c0a18189033e068c0d284bb04120ee40e58a0914ce03fc7f781010f4d0ee625d83b90bce299c7f784d711410ee625d8e8f09ae12b4829424d844a08641138143034a082412681cb1b35093619d81a303c6067c25d84d714123b141dc8f8b049a092c2f8813f06e2204c25684a6877312ec450833520a620c41a18fd7184e0f341c6ce7113650d9600684d30e2e173a0a1c1a3034a050c09180cb010a36846d4837703120614006819f097608241138219039644dc1c683a9074e05a409080e100620acc26b8a67077202fe1a880bf1486291443b8629139d02fe1a883650c1a02fc12c803910d50e360a181a3033e0694091808b044e032c6d08da9030a00341c6816915be04821c6c38d074a36a400682db06ea150429e8776871b048c33e838d16863e4233ecda11b5200341d283610062038400883090099181e4ba895510961cbc4b5414386ee06240d181a5097608241138219044a135c0a1867d0c0e)) (q (ReplayFast.packedGroup 6 0xd1e21a83468c6f003458b420f841e18da264cf4d09910d961b285d296e700345b9459f81e2167c8064bdd87be416a1eac59307a92f66113826f175d2f5629d85308fd7187c2bf84f30fd52f4610c8750977b0bac73443f989360fe2537c60f0c1229ba0a9c15302aa055c41c44e589a21c5c3eb44a9895213925dcd1091b9529a653486110c2628aa534ca690c3228ba5d8d0f719ed13e622a802f08f60aec1b38f4f02de15a427c84370a0615d25a6c67b0f6d2c7e7e28b1f093d07fe05281fe95cf3d5c0cc4267886e03460bf8b4c810f059c0468087045603440b3803504ce385c35d43e391263a2c43b427d883e372a043c0e504fa00d41f1808702ce03941338edc87c70e7c1ce833c810f021c1f149bf80f62b9c4df81fb007908060e782008a7f3e1429f476581fe147c3b287a2975f27343d14bad8a3e089c5494ba58ee61d8a5d1c18d034d2e4e5e8836c840b20843f78204971314d47324b8388a23d7a5c0c2db05712d5e29d8a92965f08748664b0188a215ac58090ac965b395c39a4b2585b60ea258ace4f1bcd29f6006879112e1231e1f28a7d00b2135c1f28dbf03a63ba41398123034e22f67aa83228247135c02c82730246417402c83e503a611646e58b8705ae09cc0d3818d1d6236a41b980e30a3e076404682031026231c3578071106e42443658ddd1bce1ebe3d788bd1335231e65b801d189520fe41f88f5118e3b8c494448d891a41724e6c00d0c36124c24c8b72891b0f9402c84d704e600344e6849508a2146c0d38437032e061c2468da11b52022c2fec5fd00212c4673583891c3526fe008817d038d0f761ee828c913f2ac4528889f1dc626fa4e6c9cd0c36135c1398451001a124c38b83e50ba12736228827300b22c446d08da9091a127c237847108da3f9c26b80e3011a074c81e81d9034e3ba41b98f5500622732588c4511fce433c0068b0f95762c0228bc5170ee52c362f491288ecb00343b24b018b8216ec20d8b0e958f184c2aa482386ce208a53ec27305e529ae28f83a694af0cdc25b43e380c61d22071c4d704e60f8c78a841100b204840718ee70c3a17442c88eae901b00344064a1b9fda0e9a35bc6b7124d283e87d85510a9e33fa452c8a514bd147655d816f0a3928260c68177035527f6288895c93e71fcc39140c1812a0e0406049f180ba137424746bf8d7e1d2a1c5c15b00720e2c3098211212e3c7a150c05f0e160a8431649df895e2c523bcc1a300191d963b2877887070e0c5a349cf9fc21632414c58d1c863952399c5390e6517ae2f58828939b0cf419989c19e6a1f122f6c5ed0c89048e1f2812291bb075446e49ad85620dca4d5c2cf135518a652289cf148621dc31488f093570b04607415f8c22057a4d1c85d06d227f24a4c78312922f0a4c3ce811cde3a92287c5e90a1d11ce457825d11d90cc6239833092cb0b841d449498592338a491ccf7059633821d7c3af165a094a46ac3451bd923460cb81a68b9b17ac2f985cc9193026449148b58b2a18742e648b391423a2a283c5070575171e16782cd178517162e385c49123291c4f8820d1541112651389db041a298a06bc44901ad21760b7802f002120ce7dd8e630e55200676d909307410f0e2cf83c28f9f2594810895087873c9418383c28f6f2af41ba443988721eda3e4cbb705a633623e3c4270842127c89847c59cca062a21ec43d19fa110c67f443d888210f421d8d0089f7129427d47b78dce10da3c1cb0d05a60b1c5dc476f829e01ec023406787ba019a364c3dd0d92056c43c473d8a5a2172364c3dd00ce23d2305c60b080d190e29587b68c4f05740b0883c82c702f4345406782c61f1a01dc03b00cd179e43b8dbd1125168641988ac89fb234447744b39bde2c6c02640ff834603fa16ec2dd169912b60a38fb088ef0c840c144458a762b020e2c007038a06621c6cf4102fe3ed21bfc24b1efe1b221a1c66910020e9216ec76f10010a0e22281e481ff21c407f424387720dba07fc315048606940cf80ff05ba135c267831905050ce619d88128507115401a8525158e3d0c40884fd1be2077419c8a7d031611fc1418343188623ac1bf88a085072c6c6f78282868712ec41b8071068613ac37b869106fe22a445081551cb20cec7eb437f9b520cec580434386121f1219ccafb0e6e2bc40c38df885bb1274121803501fe062c174847b0a321dda07fc243034a067c01a824706fe034c58d8def09ae03fc0c5828381120c2416e8782848f12742be40ff848600d40c38abb1c5e15f4174837f08f63d3419c84cf09aa11dc6fc80ff1cf5090e170824280eb3f6403a808e848716843138319034a067c7f68abb048e090c234845509661492123cfed02ee2aec1738377097600d41c98399073e15a42b084f904d607e41908a3b06120cd414181dd069a091c1de838d155e2e241a1438d94b600743e78cd6850722d475b81d3036e179c39e8a09071a12b45e68283079a190c48e438d91d640841c69028836f06dc41845a18c4e0c6401a81a50246067c0e9913708aa3fb41218abb0b42149423484b3866a12ca2d0cabb08aa0e4c2b485610a323adc27c843706420c245d885a08c4f02fc24e818b02ee0e7c1cc8627116a0c643b18a1507260ddc25d8035112207940ef90a5069a1fc43028309066a23241dd83430e7a1f2445986431799) (ReplayFast.packedGroup 6 0x23144ca825901f226cc31d85b9134903e608384d3118601bc4cd820b13121f7c4dc89b5118a26542c3861710a616cc34486fb04b203e428885b5078a1a3c36982090a762bc40ad8797079a182c78b893b06ee26c42ea8df71d72209a07cc10700de134c461899b0416262429d82090af215f430f8377204226ca057c51f048d01be4cd885309a6230c0ad806f050a1a3c31880af01f2269401c870b0aad03e619d80af89a6230c4d980af09e226ba057c4d31186214c4d986b5134a056c03782850d1e1ac431886d30d0e041c29c839308623a2c40d83c507d609d442984d31186056c083805f1d7e1c2c057863d093a2eb411380f9137237dc49d83c7136a26c45de8e4a89e30df46de406f89e21a3c318868b0c6a214c26988c302b626d439a89b30e621b5c4d2803900de2cb4098804f0172021407d893b02d23bc236bc6d70e6b26d430b84f10d1a1bc434786d310a6134c461815b020e1ad471b89a5078a03fc82c89b904b23c5c2d8899513623c1472e89a889e3134c46185891369134e083822b09a513ae3b98df689a726d426989b309d641bc49d44eb820e0e744cd84eb134a1e5c39a89b902f613c239ac85304ba16e68368557866e26a2278c9ad16b614dc3ba44d3820e214c4cd87970aae424481086d10de213c4043893b1cfe26e430d89ad0a3e12ec26984cd15821ea22abc99b020e13ac4d28379135e14e404f837716b626e473f893b011a16e2278c995020e266c12c904b1372147c36044eb9336041c11580ff0f2e26b45a789b915c224ea134c31705d1041e08389b304d213ac461899b09e21bf41e2905e89e31e5c1048b4e89d7214c4da899b015a26dc10884f084d3266c4da885309d609a405684f1820e26cc0fa846a820f0cec0834269918626d42758107136e183c112899b1276155c1348ae1137109a607f826909e226cc1cd90c9116a37bc0e98dfa89e3214c39a868f0d621b4c2358e3721e60ddc1e289b11bde13c459b8b668aaf266c42987350d1e1ac4369893b132a2b844dc8557136611ac71b90f306ee0f144d88def166e391c5b3ce791351155e86485571c192b8673f86d7867626ca2abc085078a052a275c93b020e03fc4cd89b710a60824108820d118626242158a3b136639fc4dc826f0462412c8108b6706ee0dec1e280d3135e174c0e98668846309bc7d68b090aae205a083c9b710a6269427589a900be041c4618ae11369041e08389b7134a26cc1c28230820f13ac4db89a5135226d4083907904121f544d744eb936e269427583850d9f0cdc4d944eb934a26dc19b89b3046326d424388530c223c4436b86910da21bc436786ff1336421c810908b09d608c446182550a2212ec2d6898913722c3440b86c120951cc64cd89952096096407189b8868b00441a28730972712d428249db8416276a4a3c947122d1346268833b1b95128e2518d129577135c7834107933626d44d4810710a5134626883df08b23c1a0a4cc3f0292332a272cabb09c92dc655d8bd490332aec40c49bf957626fa2b7cabb0add208e55d882296032aec5804b1d95762e4a4efcabb13bd141e55d850693472aec4d143af95760eba3b7cabb0edd01d655d807481572aec055467d957619f23d3cabb0f4d0d8e55d836290d72aec4354aad95762ab237ccabb0df12c6655d8b1895ef2aec58e4aaf95762bda03dcabb00f512be55d84ae8b872aec2e147d795761f5a40acabb102916f655d85bc8fcb2aec3f2474995761d222b2cabb0ac90dae55d836a8beb2aec2fa4633957618ca067cabb019d141655d8504898b2aec26244e39576138a1a5cabb0695130655d84c0807b2aec01e441b9576106a1fbcabb07ed0fce55d83f280fb2aec03e431f95760c7a188cabb0621094e55d8252829f2aec0a743d594f6245c1c08a8685130a2421f83d485132aec207859307aa0fcc2288288821f2aec0848827021e033a54accaf002e2f922e4caaf16e2172454a4be99afe009467c4be7810a078a233cabb1f9e119a590c15b1d192b8626d848e8e9f1d3c19e4a858162218a507c1b31e39281628d8523086d26060b5841892732f447fe8824918b089c13087c28d07017c02e8939118a281212fc39d0a4905c60b88980845f08bc2d884a504be431c34146c58d8a283c16482c117dd283e6a382cf17e1218e63a886319120c5c00e8c2c838b003421b81990b320712431c02518e909fe006861b0fbe273413f87728f87003429d8ec32232218c0bf85210a321f0a45ac2691169244650790ff196d234e006819d06fd0ede1db8b2111a6083447843b7876e246a2dcc167150916867638ae089fb16e427e891082a7054c7fa85a0824310240904bd98b7617041904bd587e615fa1b0c361074d2cd659a8c5496db0c8c19a84b6966b31ac2d68c688dc7055c7b946258b5a110c2528b350dc606463128190962f393c78046bf8d7e3c32560c47f09d52aa626e81b0843b08740a84a6784de069a245c2270af910d623182c7091500260048434868f10b41a349ad8a3e2f623b8c77117a9240625890508d9319b453343d58c3a0f52074c541135901fe074890080cf1b241fd8066808f01fc02345a7821e2aec2d3416582ca2aa2055c08d0155094600682508eaf04943ab49ff9f8e2b0234cd0a713fd0d8e1b186988df305c45b6435b801a0d6a21ac0010df1))))) (q (q (q (ReplayFast.packedGroup 6 0x18c46ee86f50e2a2aa24cac49d0aca28240c5471582ee1c524c4c16907c235da4bfc18d0eb925664bf8211116d24ee1458e591419219e0cd88669033280c470820b13891e8630f87a08fe73fec3ba47e39022281a3ddcdc517751c1e2e08b65176e004c61a45018a021f8a172c03505ca0cf20acc7bb0c36147c13785f108da05622e2c53b0ea50d3e233834e80fb38cc03e44818a3e27342e240118cf6004403182b309020cca2e1cc57003a332a2ccc7ef13fd155618985d28a4f30cc00b8b9088ef0cf417c833285cb018c23b42df88de0b7a151c56b05ca2e0c237846d10221344818423597b220420a7c139028e36a440c414b82ca19444ac41118ec6166c2cb84968217042c088814e825f2a7452182091d76084448c80d1025e2a5c2158ae3093e061c70e81bb143206cc35c906f12ea26040e78383046904be75d8a9d1486084448c809d041222540b08613025e2a247c185451db62864037817700ba052a11acf85153d04be75d8a9d1486084448c809d041222540b0861300de017409788171cda28640bb814ba00a25d412b80db20e208d434385df0d4504be54e837b1d76290c10482111232034404e80350bd217c42fc812f219e130457182a3204209548028f8522322282097c5e9153a0dec521821112323aec04e8209200a25d40a5812f04aa40820a5c1bb1432095c810412f94862a7410889190412077424e8a9d112a290c0b0847f025e10ac73d8669152e149c544837b13fa077a097ca43093a2a74309889508fe27b475d814b06ee04bc38386910bc5052e24e8a9d13da14b475d80851486184c24a849b112a058423f8def0b322864046897504ae052c7fc83c50d163a1437f8a970aaa0f34288893b153d166601a85c3049e16642ce83f88b87290c24e8035092a126c0e9893b011a324c0dd87f312ea0fe475d85c30faa2a7c3388a96927703fc5b94925860a0ba2490c38f06b1244e754806e9157009445548db8046008472648c388ce37f245acded07e5228e309860d156921ee4978a6d0072228a43cc0b101663512429c3f7031520761828cea845b08b41de47f399263a841fc47698ed20db21c4c7f3098909e643c8839071221ea13bc27904ea09dc4e146438c86236c29989208eab1d54615801d18e51d5618b881c872b0e543aa40d1806a107421280d0903b31cc0128c86886b10d4860481b8abe12bc15145c1803e00640128b8c85bf0b7c5c145bb8b76170412941ff82fa07fa150c09502b600e415048058fe637da3acc1370eb11f7e30e8e848acb03fc0d34477860a0cca1fac3f50aca11dc0c547c9a17a14047a842c19cea0084160403b804e00ea2e3c5c70f9115ce2b98c6505922e72160cbab05820b3c1648c8c8f5316ac2d88d508f47005c81542c1974e0b045d4479799ca336c1628bc48e6b0bec392402b804e00aa398c17d015219a401e87388e530164813470b973200745df46b382d61aca36fc7370d920e9a21fc56b087e433c7b38b008dbb0cb47f246d9882205b236bc37717911b3e3658ddd1009045608a8b948d43045435046c7822a2492353c1151e611a9608a8eb48d470454765469b822a1b7209ac115026918f608a863c8bcb04542f2460b822a1b62050c7390141171611387a28837038c1d443ef94be207453242a388a2106c21b411587de0a8a087c115001a043a2dcc0350b72403c7628413021e17a42ae45b982d605a476244ab88a211bc7b743ef804a006456142ef8e52114457183ef086d0a8e17783170545003e105800e86d715bc0d342a58a720daa151c2a5003e0a8a1f8cef9170219721e7c1db034d0a961f883cf054a110e15f8e9287e3182c15142ed963a42f47b842a5879e0a8c15282ed05df2b3400b8b2285db0b5c74942a5854a2b4400b8b26854b182c18282a50d361a9417786cf15a90a8e1e7844315d20c547498afd060a0afc16b82e315da2bac57c82a305d90fbe2558310879f1a8c1e785c507de2bf42dc8313060a2bd48518aec87df0c5c35142a587e20fbc15246a38d46006435346a3879e2ba42dc85c516be1a8c36346a78d460f3c2e285b90d4e2ba45af86c796b2428c1858b508d4f009456146a3879e0c6c5748443804a2b92151c2a30d450f3e00f83cf0c160c4c182844316dd0f3e2dc86d70c160c4c1f882f10d4e1b1c1e7801d1665110e36b85b90b56110c305830507e21b7c6e28b2a8dbf0fc46e2801715a91b5e2e2801d16711b3e00b8b2a886b188c36f84348c17007459145c5834a0c542e2801d004a2ba22e2cae5003e2c8a119c38f0c3e08ca2dccb3d0b72007457f45b9804a0c5c5b0436b872237cc76c816b0c3e0dac83b4579870e0de448943558b8a147c1aa826a805700ac0be876e8aaf339c66e44f1873e091a08dc19b033a277408d44d39846005c67d43eb82c241aa1e3c26d1c2d0b3660e83c7059a26aa1e3c3c705920b1c60243c79652359a142c08d020f089406940cf819e0ada07cc08d01a501be42984d31186056c083879700de08244cd820b131214ec4da861701f211fc2498499050a26e47ef87bb063e0ddc26c8b0509de26cc37b87310d2241c2142c0f908fe26d4429899b09a6230c0378107093a269401c8e131352185c1058989118a26542d9868f0da6364436740f9820e134c461806f1336082c4c487df137226d429d820910a6) (q (ReplayFast.packedGroup 6 0x58413a83ed082a27b44a48135012a2a247c18545090a286220ac68702c209d404989490c790fb606d80dd14322a44130879d2166283c4f642ab8daa1a2c337861303d60aac09580db01ba2c4c50c8a9103661fb2155c61303d61b54347863904ba22540b08275026a025c544805102062dec0428603152d07ae31589ec82f3225403780350a92123c5218a9f02c207ac0bc860d14320a3412c868f0d0e18c4155826d0d0225d2155cd2f195e435422086490dc21224230845f0d4d05e60f5889502c200d42478a9f0c1a0a3434786310a9201bc02e88c504c227b4155897504ba34bc657841521aa110448c864907da1b84681817909110aae46289ed04c207ac44a8161006a123c54f860d051a1a1c6ee868b0cde18d4037805d010e246435a8a610a3a29d41558a8915963c3a155c2ab15921e444ca46b5857e030435a87e1151110566978caf21aa19243708b21082907ae44a806f00ba058401a820901be04bc4ba848f153e09740f58b470f7e1a1c29d88c51432161c06d86a2891f279c137835483d72254037805d041204bc24789ed03d628640c583ed968e1a1c6ee806f13da05dc7a681ab0e9a0634544859f012e0fb4548448f912a123c3a5806e825f037c4ba8209153a04bc75d82110c262464315c89500de18ac3a5ca9f168e1a3c318868180a22da2315c05d1f5a03440b0803504de08c43ba8a1904ae036c838868f0d0e18e46ee818b02ee06ac0d8818d0bbe069c351804f1d620f144b7451d95962d2a193c327129209fa193c209013a40141938974891f02ec849817f0a7600d428e8b570d021d3a13fc2090f7e24641088a9d0a76037c46289751432036c12b8485153e09bc28f8ffb04fd12160b085870b661a8c34341eb968e1a1c0ab82750706036c0f5863c864f231429d90931c5228640c381b3070609ac54f40df948609b401a820901be1e643df40df84da2254037805d064e28640b0803504121e6448c88c704222a7c54e860d090a16cc2c3853b0d1e1a1c57886d31bba1a8c46c80df15222d0c54b8d91132a2982193c26d064d121612a825d04b225d450c8327864e02340438bd11d750c9e10487bf12321f0c1088a9c81eb21dc521847f090a290407a82e3066a28cc26d805f15661d0c0f983c5009e1bd4358832705d603fc19140f5891e23c42428a41148611fc0c480f512aa02340698377137d03d60c4848f11e2121419e8a4308fe01bc07a8a4100ba13741538f9b06ee413c1e68def166e291a247c485144e290c520847f13851216521847f06760cdc5138a3309b6017c24288f1091e0a845908a3d0c5a18c41c786ab0dea2b3c6e1829f148e421409c862a890b05ac4e28a470c5612141c8874b1489271602f84db08fe370c37a86b1031239143ea8a3c93870e1c4dfd0db00dd259e2eb85df09dd1ad654b86b514c12386476838311c109ce139887112cd09ce28f803507ca26e41398a14937316442c78ba492cf0f9428f8dbe92b71374037435f86be01ba4a0c1b303bd02be1cf8229015d1f966f787e48ef31cac24142c38ef20b0c5f14779858a0b4469142ef81fe135c3bc82ef09262042177cae30a320bba46cc05310b5224628891028f9b055c1e48f7c8da3290448b82111531123e5228a27091e23c2308c897107a084443b444988662c2c224806e88670edc3e6803504122d3c219894112b63aea219ca45076e1f3401a8209169e250475d843311223a6436886f1041201bc02e84dd054e15446e144338f9a3aec5228611041209bc037896700ba1374153804f11b215442b2843309dd259e3e6806f00ba082475d861512cd26de02e871516d126d601a80570e59256e73f889104de256c027806f0c2e01744b3c7150761256e30b816100de01744cd89a30e2a1b441d88101080909c613883e51c111d2e83c8a3c88933aec1db87cd00ba41bc4a0815512b601b431886f51b6a1a3431686ab09ba05ac4b3833b0c560cdc224839120e62a2c3a58a7692cf0edc837894111220cec5a38dc30892121c522495b80a21f32465c25d133522f626883df16aa135c45e8a6688673a5c37641af9bba10cc0d7436b807a0daa3a0c2610e81166e517825d12cd13ae2cb859b09d50df64e388cb06fa27224acc4471b2d1e264ac895a8f0f1e243c34347868e404a4d9c3930af926c64098580935f11bc57145ef88da2b8a2cec2631d8606ec7e5817f0bde16744f94577831229321a7c61b0a3e15da03ec07d069d0d8e03c83628d6737bc58d86b28f3302343cc49a389ba198c3788de712fe287a366c26103763ff40ff86cd21a219aa4a4c05d00dd228e134833c90473dc40f1422d806a08b4712870e902f37bc1fb480b86560c8a118c231102d0a861c082a08f6702340fb47a381360332336c53716e1099e336826689cb17c43d943478a7a0d1a265c6171145087e01287a281a3087c068417382e626fa03ad0a500e9094613082508787132c272416f82de268a078c0f1078514fe006853e84cf087c13347cb88a22c3a3d9c5e910451d9613787648cc30ddc4a445738ae61f2a21cc00d08710dfe006837e8b8f171c3d943898712202c26245438cc2379a118c543046126ae28881e0935302cc3aa451d8a3a2a4a4d2c05d054f436c848847f054e1b2a4cdc05d02c2185c83889cf0d0e11fc153cddd054e062a38ac4dd0c5a) (ReplayFast.packedGroup 6 0x19e40408a9b16ba06cc34786390b0e1a2437d8ab902c201441e281051bea089c04289aa80a32904449800f1572285c4b9803721ce1a1c33c808115363a540d1868f0c722d742c386890df61ac4318861702c2089c02880db010e14441438a530b6a2a3c25f84bd01720bd406f80339e5e00cc03540df81fa266c0c7801d18f502e601b861704ea02e444940db81b600d404281db020a040c3b18da70b92013c14e81110646025e17a833c80a3014401b88931482003c50b8ab90102089c4b990e70d0e19e454d8e95031a068c5ae81b30d1e161c34486fb0d62185c0b08275006a021c288828714a62a3c25f84bd012e02e653984db00be392430584f71d91025e28c852105ea1cac1e08f190972141409f80e90f69021e87387090d0d01464b98893148200dc0078a1721ce1a3c31c80db157205840428051020501a6056816104ea27ac4a380930c7a01a405c4081948200dc0078a1712e6439c34386790d1e18e455c851f01b609bc26b8abb0ef60f142c18e23026208e2007c00f0102021c54d859504ca03fc3bd40879126290401b8973168e1a1c6ee80970b3e2a3c0288760810302040078893148200dc13180ff01be1a1c6ee8097010d037e0568589118a251a04bc18d012b379c037408780b2069a040c00f006e01bc48b8a410c2e021c4b9889304c208a43b28a9b179a2d1c5ba868d00ab013c4d1400f806e290430b8893006a297c037805d044e098446289eb001e245c043897311962a6c30d851f0b2a1204247874107e61dd201bca4300aa25d401b8209025e02540408a89024a2a7c31f8125153e43d419f853900aa25d4369869f14462a44152805512ea3a6454b4095806e04bc44a83270f7d020601b812f112a020454b8619012a1a3c369809701be298204bc3791e21025601b812f041201544ba8895006a41c45a38257153e28644d6851f091e13343a08772810300dc0978275112a01544ba815501760e744f6809708be05ec04081350d1e0252060c4992211025601b812f041201544ba8179168e056454f4081806e04bc104805512ea00d406c80db14321eb43b98178806f225401b8a8902562a7404a868f0da603044a4808081832a5c1bd815c810304ac54e80950d1619bc34780371512030413a889500aa25d40aa8081208e298421589ed012e3b4c09a81b301b6037450c87ed152102060958a9d0c26025434586ff006e2a2404085110a56156c23f866f018201544ba8225055607ac54f8ed304de2502095c0c1006e2a2411580df14c205e4249812b152e05ac83b839d0fca0c4c38f412b86f236f206fc22b04e1030606f8a9d044e037c54e80350182186c13782308183015406f8a9d123200dc5448975112a2a7c36a868b0c6a03041388a6081bf246413a805512ea0254345868f0cde09ac0958415153d00de13a805512ea00dc48c80df153a0254345868f0cde09fc135841484ff037c54e80950d1619bc3478037123209d454f812b04d7225402a897502aa0fb410c826a8257246444a805512ea05541f6826f025609ae4f6809308be04d206fc0370a72037c54f861b044e09ac13789ad0a3e124c18c836481bf14e42d1827f152e037c113863a81bf089c48c889514c200e42d1827f152e0e3c30f805512ea1b5434486fb0c1a14e401a82330fc205ec2888773050e2a44275825309c21cec53a403780aa25d406f822b21ea14e419f8125153e09fc01b8a9715220a9631d82a484ff2a7c02a867112e90496115834e81bf225402a897502aa2a7430980950d1e1b4c35880df026e05ac54b8125152219c43208405153e0e141e2859314c20abc1e0412584fe2a5a06fca9d012a1a3c02a897501be2a5c0928671153d049654e86130da62a5c02a89750c820e140928a6084ff1b4c02a87cd12e9037e1c8809f044a035204ac0550dc625d202ac0551486225406f8a610072025454b838706bd025652180df14c2225401c827f153e183401a82fb044e0d045448381012a0d142ce8a1904b20c9c71f434581be29841c08a43112a09fc54f860d16f227b21a0c92105f7290c06f8a61112a0e2c54e427f81be29840718273152e2a741c28a431b7a4084104843304aa04aa06fc0df00ab2464046822504da01545a44271893a05e206fc0df06762a5a06fca43112a0cd453a805f07f602b413f871b1b7a2a74779822701bd04c60d98be6824b290c1388975153a184c44a806f00ba135c09786fd1b7a0fac09283c507920ddc1bd804f0d1e2a4454486b102620c8c157c33514ea0bac48941319c4a027c01a829b15b61dac4ba8eb9068a0f341a382af153e0bec098415d88622a5a098c3d91c4a10a409f81370b260dcc2f485f907863ac485d85ca80ab015401a8a3e81bf290c06f849d13660e4c41687e1152e057454f8393006a0d040988a9082bb0e4c24e9108826312741ed8b5307fe19ec1138df71d7104ae521806f04f600d444a816100ba057448c8461153a08447b9868f118e25d4098812b0269118630d82318a3e12044dc81b18632173a0aec0d11486086c2d1803504621fcc50c89ad025e1e644ba82571a62105c657413181b2036c7a58a1882572a74108815d026204ac04a8a891db63e0c2a2817700de286412b8ff90d0e377435185df0361117e4a488948557225436a84151232252415544158d1619bc347825d112a))) (q (q (ReplayFast.packedGroup 6 0x24bc553891f0a562572058c03701620bbc0ed812f034e074c22884930872147c098847f00b201bc4508ff5139e03d2058c493006a07e428f812f0262061c0c4803102ae02c4790876d026e1eb405a88a10f0d02d60d08d9a816300c4177849d02320624297851f0926159c18981350636069c0e8826107a6103419b807d0e222ab40588025191e02dc5d340b1816a02c40818bca82af04c401882ef093a04643c781890a5e145432386970ace157c249803503f212bc28f833d064a0aa418884eb02ae0c6c1f3815984da069a0abc5d50b92055c64a8f531905055e05a8879183504660c48031023104be01a8493025d04c601b813107f6037c0ab806708fe037c41a84dd093a2bbc582415782620bbc06f818908fe01bc30a84dd00ba07cc38a86ed076237740278de7031a069c12a882911e104c609881a103b6366a09ac03106b104c6018800f06b2159c2af8493001a07e42578aaf0a3e127417780df0062069c840831b0eda04dc0988ea1046d04c6027800d01be00c42288137081a1c3c40386c5066e015c85b907f119d04ae02e85e307d606bc343412589c22aaa08cc06b1352160206fc1890062034c06f812503a6023408c819d1d2600d40c48031092604c4095831109d6381c87a81a10fca0c6c0b58451006a157c18f8567103617240db4131826204ae09280df023206240188035055204aa098c12501be04642498189006200d458d856710360ccc095c33d063641da092c0df08a2046401a81890062433c7e2852916361f2c3ef833d06162c7a08cc45101be046423782ef0062062424f812501a504660c4803101a6037c0c48031025604648178fe68233037c095813103a60462098d0cf0b220c4208cc12b05de00c40c48b1b1bde037c01a85170f9616f43ef81188257037c095412f955e07e2095c0310312034c294849305de049657b83ce823337ec23b8eae82072f7c60b81e91815037e06f8089006a062401881871636040c02b8124820700d4081803103122c6c28d83f9030e0bbc06f80890232069c0cb81258d7617f208cc1db01bd044629680b88207037c0ed818908a2037c24e80311bde023408183c50a4a3d0c27f83bf06761722081c0df093a040c41881890062037c24e8def092a023419d84511e8600d41f3830716ed040e0c480311bde023422885251926228206fc1890062034a05ccac71eea3dca034cf4305d9016e4868087125500fe00687cb1d5900c6173856b0a5215ac7b38451006a10fc081833705de16f486786df007e1124018403f9d5a071c71980688063062417781030ad616f401a843f1d5a00c486780df05460b7c45e803f00b632d40128d3680b7016c6838d251a7e13ec68a405b804a19545314031820615ac5c180311022016c02b88bc80b715ac16f8451006a433c06f8b4c8063040c02d83370061016e01a843f170615ac05c85d48063040c2b58f6706ee1144288847f0062016c12f81530222211c108890f11fa23043c6890a80b7040c01a843f0ad63d9c86782ef08a2144423f85bd0c3a3ab4260858300b629aa088ca2510ea266451b89f111dd016e1bb826704ee016c4458a3713ca0834833405b8222183c4ad86c68063040c01a843f0ad63d9c17784510062046402d825f0b7a3ab202dc1030ad60ddc228851108fe054c20784c10b06016c40480710f5e20dc30784db04f627c432186a080b71564423870300b61bc40434119970611c42b590cf006a11440dd821915f500c65c1856b006203441d3405b949628b44cf86bf11ed00c60818b8308da11442b58fc506ee144423f803100b6175c2ee85830aa6094c381861d0de2259c4a6405b84ee016c30784db010e1b1c37b852d0a561a444e389d121ce250a02dc67500b6292c516899f0d5a275202dc61300b61b1c42384df041a263a018c27702062e0c23884510ad63d9c16f83770a2211fc08c825f02d6187411284c10b060494521805b006222f202dc16102ae213a018c04f044a00d423f8057136a1aec018805b024a290c3098e7310822182092c60f09b61b1c296852b0e7a27444cd898a823315ac1d341118a5a14ac4f1408789b6021a081cb8308da037c16f90c281fb017c079c4db1bb2399a074c8db18ed037e2b584511e860b7c17782e703123f142de80df0106381c0ee40df85ce0a2419e82f513d22cda06dc749011203ca05cc08d08362042043c60f09dd020601a874680d70d5c18b8b8f003a2eca034c41100f500ce47888e304ae22c2007c03304e6003c50b80371482224c0b08a9b11ca16cc347863100d204b46f48f2e80d300cc02c800f142e2a6c4728a41112616cc34386791e3606cc035868b0c6a00cc01b8081010a021c13689171b522cbc4a38069044e311a043ca170b0e16cc34386790476063434486fb0c2e0f1408c875d0b6d020652088930b661a1c33c8f1b03661a2437d8587006e28841e288911be901ae5208893001e285c54d85b30d0e00cc01b861702ce0234035910b13d62a1c299895b0d4d01ae04e8223200901461ed82f28067290401b800f142e224c4b990e70d1e18c455c803300a225cc0078a17148200dc44990e70d0e19e40408a9b16ba06cc2c38ab902c201ac52985110ca501ae027805112e6003c50b8a41006e439c343867901022a6c4bf8e9480a325cc0078a17148200dc44990e70d0e) (ReplayFast.packedGroup 6 0x1caa154c0350e2d0a9601a86ba854700d433d429d806a10da119c255216a0532094c12904650a462c0881305130cec46b42878e3a295a13fc4af066e0c0a02dc4250576016a13cc279172200745da4279976a0c5c0128bee84ef009400c8bb484eb0b0c6908d1905962f6a139c16901ce0f5c0c8c26d21c504a601987e0801b003407f8871097613745be89f910e620ec09481f10e4e40e442c893d0f8606444348259110d003607f8871001a185c304860f14620d545174271862a1f6c00e85d884d700cc0c540f381e622ba133c45905050996327870484c7098c18b8c3284c7004c5da425f8cae0cf2120c5c317c20c5c6a740b38166218a11dc3d50af229ea11cc1d30a4603c2118c17d045300d449c422388c6119468242118ff6358c16886c2841b009486a801d18c1080e43880d105b907de03f88d483e7219443e820b108507be43882b9135e062a0f5c5351c5907261d289b082cf21c40c5411d9d26077a063c8710346077a057c07b018e032404d807b02ce04740e984590192031c09b831320ee02bc0ed82e3060a37dc116824f0b92072208ec07b0192031c123407b845604740fb811d073e07ac03d80351bb61d1c49282f911e501ee08e81eb073e01ec01a845309222c6c6ed874705fa0bfc1a5875f092e07e4287857a83d7047424e811d073e00d42be833503d607e401a80d50e8e0af41348197096507ae08e839f0afa1ecc0ed85190a3e37dc03d831320ee389478c85c91bde093c0e4c8a11061047603d8e29062641dc19e83050136372c14e841d023a0504429411d853a0e5c749870d0f8a0cca04dce930f2615f203dc09b00f6074c11484f0813701ec11490811b9644241cb807708ba0c4c83b87c505c901ee855839f1d260c141898315072e0d3418b81eb00f607bc0e4809b023a08a480241c98ba642340e490691c5507be1de82291c15026e18990770b9208ac0f5831320ee0e7c19e8305072e0ddc03d80cd1c1641a404d847f16320ccc26c907703ca095401b800f1f320f8a04dd077067a026c38683330d26109c7b541eb828e08a406641e9889625620e3ca2b139628bc0af88ec836f04f41d08580809b19fc02641af892615f20ccc5390f9104fe12d836d0cba0dbc2a0813f07ed0646247826f0019063e47f89db144d05e6279853b00663c8a0aec7830cc233c20abc0c5019215bc015872c826b023c7628adf074904be87a814f21f90496252819082073a8c12940f18406200c5978eb11ee1037e122824103bd02e64b48dca81630b3c2c04087834a312400e8cb080d33adc1a681de80bf03c41f3405b85ee0cca019c18901be02c40c381351db60edc0198189007f005c0354033826a016c00680b1095600c422880690a3600cc0438103026a00fc177805b006211443fc8e0f034d00ce0c480b1030e04d476d8033007e0b8c177805b01be11fc02f8e06810f062422880b1030e04d476d8033007e0b8c177805b01be11fc0438e071e86017e0dc805f025d021e01f82e305de062422880b1030e04d476d80b900b6003425580df006211fc58e836f028e04941b6800d0a2201a475883c50676017c7eb8c270dfa021a081c135020600cc177805b001a02c425580df006211440ce830b1d8a1da209ac0b9007e037c05883388263185c4db412f807e0b8c0c4812780d6046600c8cb08207123405c803f00b6003405884ab08a2037c0188069067100ce02d8103006604465da801510c5040e0c4806b002a1d52019c189006214bc06f818900b602c42288283118e061c1db8ec3006502e601f82e3006244b405c80fd8032335205cc031007e0b8c899403f8062062405c85810162037c59f80b1006200fc2558793058100fe01881890172160405882ef08a23f14867805b001a037c255818708fe3a4c29481d30b46231c57d8fd9101201c473a8127088e1454325869d106e1ebc86d86af007e3abc0cc8927098e0c2c25140b9817202c41778451093e11b47b3805b0956037c018852911ae06e47a840f391c2241a05cc0b101be3a3a02dc0b1025e0464058818701be0624018847f05de0b8c02d8edb0172017c2c040b9831202c40c3805b1db60b8c177811901be144423f806700be03cc19a8087149e27dc0888ab0810f019c04380b913220a4205cc08705223e7c2f080b91501021e51a88f514a2274c7ad8087170a3c0a079c47f01be02c408c82ef05c606240c3805b1db6017c12a851101fa3a2c13c8103066a2acc07940fd81be02c408c8c2708fe037c058811905de0b8c0c4818700b63b6c02f80670a2203f413c87190522178405c8335111903f60d083fd078a062406f847f0162046417782e3030e016c76d805f0a220cd419182eb01fa2424079c8ef162228e202fc6af00e220dc30a833509fa2acc02f8743078a394c079410391ee01c452a8b11149d016e19a847f01be02c412a8119026204d4171818900620954288806700b6040c0ed8b0280b7019c02d86ef0dea1bdc37f86d30d223c0449d8a4914a214ac7ad855280b7019c02d84db010e2c14277861714a1016e02d8a351472422c43a405ba0422a04108805a826b3f5c5538617066a019c72c868d0de213bc26d81ef121a084454041318232095405880df031200c423f85811fae2a9c7cb868d0de216343fe412f8b7a14a208cc26f067602c429441039252)) (q (ReplayFast.packedGroup 6 0x163c2c88eb116aa0cec268833914ce015c22480a30523076407440a38362107430e829101460c7c2dc81dc85230e9c148445f806e01bc22ec88108a7266c51344518f3e1e2c80b41ed89ba017413d86a500da18b43188ddd0dea2aa435e81ed13ea275c3b08a008897060c1354445870a40ca082cb5d020a06cc801443f86260b3221cc899006e291c8368a78886f0004040405580aa2da2219c2191db50cc62d68240865b0cc4435832d04bd0aa615484b9053910c60b48ed488570cd46e7442987c633742d68cda861f3c642e442c7858e3622005ce9300150b264918bc0858f0b1c1648d8e85f70c3c17d441b91de3a0445f440d8d1e1a1c3588ddd1d02327c5a542c785a60b1c60642c998420b246ca42fd83a62cbc56e42ad9d6e381c76282fd07b60ab475c82ba87fb052c07c806687f30cdc85b43f5834209e2178c2f117f90f5e27084b8879f077c0d38157031508e611c8f068793124c29b857e87870e4474243c1893a08ac1e743bf800242940b58080877b09bc0d8c2270a3e186c5d783bf03610eee30b812a876323dc47a8839117e18543178404871b1cfc1f1437b84c20f5a1b8c871034d0d5e10c83b0869f01644c94167883e059a188c4c507e90c360ce886686131a0c42241c5800e071216fc7311db508860d088d2840708843e14167884a0dea0b2c88114be11ac513412f972607e2063c67f08ed02fe18b8c67003a33c2053c871017e029c0b2803302ce061c76d81a3099e031c4d78ff10711031e0538377025e031c0a583f8818f02fc0b2844f014e059c267831110e2061c76d819f0066031c818416782ca0b9c053416581fe0c540b284d5099e02fc43887370892021c00c835682cb068c0b3817709aa133c053812f09ae02fc1cb8203006e0fbc39b831902ca00345eb89e1126e09744cb4203817e06940b384d5099e1cdc7a6827082cb21c418c8b3a814f04bc05f887102ca027c0d180a703ef00cc81a40a781fe02fc0b280a9014e051c0b3818308f611d4241416581fe02fc0b2909d06e614f4168416582ca07dc23d802f10e20b447d887c683ef05944d7816682cb02fc43890fd02ca15f422781870e42067c063c1a30c8a031a0b2c0330a32059c23d82d0825f02fc438819f034a068c2678165025e059c15e81f70afa421423d81f883ef02fc0cf81a5034603fc15e812f02ce05944388b49040607dc27c9126857b0d141868da883ef03fc0d181a5025e059c2678165040607e423a8569064213e428c819f09ae02fc0fb8b071b42120a101c12f02ce059426a84cf033e21c4063876321060e340cf80ff025e059c4388f6d0116080c0b280bf069e215419e420390ba215415c412f82ca068c0d280ff10e22d2405f84cf09aa0c440cf8033030e3db40638edb0bda04bc101830d1b52449c1988388840702fc0cf81a50346133c26a831101fe059443880331eda031c0c385ed025e022c76d8b49068a449c237838909522154008412f825e0dc4186834482cb068c0d2887101fe2d241d48e8f09aa133c05f8737081902fe26b816510e203fc2678203030e02fc4bd83a304760af416882cf08da188420688b51ffa1d4a15ec0ff10e202fc4bd823b00ce080c1fc8f66817f13540d18203006603fc6e5816509ae133c0cf83e70b9202fc16786e707f902fe26b81650b920f9c05f813d12f9080e07f88710316399426a84cf034606940cf83190612080c4bd8da107920e8c11d848320361032101c0ff067a0c5418c88710316399426a81a3033e135c0b285c90422080c373807f0785080e45283e7029a2f5a05fc0bf0741052e328814a82cb0c64438819f01fe068c26784d51f1605940c58e650612080c15e83bb071a140406342bd828217cc241420387820ef4284838d0f09059626784d502ca0c640198493018e3ed418482de82cb03fc0cf81a31f161354267887102ca26bc01981871ece3f145038957028e120a0b2c4d701fe135426781a3034a0c64438818b1cca0e8409e81b71b960b344be844907de36a419c414b82ca080c0a540d582d60af406a441582fe0b42206c06710e212ec2c080710f5e2b6435743ff8b920ff64508bd687f312ec037800f15b200da1f9c7c116c61fa217dc2fb07cd0fb60808de28787018c1e143eba04221da1f1c26319810aee29c82ba87af324c3d6829c87ab29f41ba43cf81a602bc17443cd8f7220f210fc025199d080e0b0884c8257137409540e99156087c0744035806a080a1a1c03506850f2e01a8aa4879300d41e54157806a055a1e1c0350ef10efe01a89b8868f00d41a343b9806a28121c4c03507110ede01a89ee876300d43664387806a1662008c03500210e1601a8832870300d44024145806a05121bdc0350e690de601a85be86df00d43cc436d806a209a1b2c03507f10d7e01a8b4c86b300d44124205806a08121aac0350f6d0d3e01a8732868b00d41dc4341806a1fd219fc03508890ce601a8a5c864f00d42fb4243806a090a075c03501d5018e01a8062815700d4055431f806a1f42188c03515790bf601a8ada85f700d45bb42f7806a1c4a179c0350fad0bbe01a87ee85db00d433342e3806a208216fc0350e4907e601a81f885bb00d43c842d1806a1dda167c0350ee50b0e01a9012858300d43b540e1806a038215ec0350e890aee01a855c855f00d429842ab806a) (ReplayFast.packedGroup 6 0x32e5eb85ad0ce502ae0538883006e24fc51583bb134d01868528fd900aa062c7a383a90156060c2ff8ae7083a109423c823501be0bcc0ef862107b20182055c0551e8e3f64055862107b240dc17640ab9f061514081404d88120154026818b0636159408681130bea0db40cb80430ade02ac0c9808d118e032c81983a50c4202a426487e3030502ae08681130bea0e4c0558a3b03f607e40ef40cb866a013608681130116023402a831b031617d41b68f3f08120cf41838f45009a0e140b780c680ab032c1138f3f0812089c0658067026a0864438820906360f141bb8085066a0f940d3818d028201541f486cf08050156104883f00aa04aa0a0c7e709961e545284135819607640a080a30ffe089c4388b0d05b604d20a0c3130636032c1138f3f0b820824042833b0282314400e8dba82830f9c46e81d901960c6c4a58845129a0a9c0af413983563a940d6805d09ba222a081cfeb020504ce35c8b448217179c1dd81f5148103be1ef871d16d9036652d85ab173e005c62040cf8892059204fc44900d501e616d834a80530e741c783991cca187c113802904d601e2014c61f0732089c04f8e650002000c852802d005217140b4835d0dba138c13581de813f076c03c90a5005a00a408540799e6a1d8c28340498bb2171c15f8049071e1f12024c5c7057e0e8c0c585c7057e176419e832f06d2012415982b11fb2216c0c140498b4e1e9c1d840358bb2171c15f80cb006a00ee1cb87c4806b171c06480c5019602342ec82bf0062062c19e8e65005e39dc19783670e9200d41ac803d01de0ec42dd83e6806b1f54053818b017e07940ef845b00ee00d406480a7017e027c01d885d02de00f40d3403b88b6360c2ec828f0f562dfc1aa84a104c900d603b82bf067a020c2868f37012e0aac031833280630b1c0188871063200d43ea8068806300c40d3803b044a0afc1e9840908160cdc0b580a30faa37bc21b86b3019e1f1c21f85291202151c1d781de807700c40d382c7066e02fc191813913b23d540e587d50f3500c602b803b063600c201dc2c7066e01e41a7816b0faa020420788c2806b0afc19b906f014602fc438831d03de09c42948141006900c616380a3017e0afc01882d30a5200d2018c16b058e02fc15f8155066e41bc0ce803b16120c2c02b8359044a020409983770faa013c05181610062074c12587c501b2176407b827504221eac2c582930b6208bc35b804903da105a0b0d06f014602fc0a0c14103bd00ee05f82c720de05540ce830b02d60cdc02b8359044a020409980a30076228401a4133844a1f5415f833720de028c79281330be2165c5788a07006209ac16987c502ee253c4a683090bb208443d5858b0cbe16c435b415586460a1c0d34141806e113445081bb1e4a11240378b3b09ba10bc0b0875b0775012614081550f010116204833702d60c8c0228f250a163aba022c0c500920c0c0228748806b0b1c05180bf05a606243ea830f0d8a103c2048337057e062405f87b1219e05042278601006a11220a0c9bd01c61e5c1e18cc88093050402483b7007a097a187c2bf07f10b4e15f828f1fde032c1c887c4858f0b1c209816b0832028c408822503161e8c0c140bf817e110c163c22503c902fe15f9081062a3a4c05f80cb062e0f3a114c157034d02fe15f8dcb083a420405f816b044a1acc40b818a817f029c15f8e930aaa089415f9081011a062c1638f4d005e08a405f88a104f20b4c12040bf857e42040c58e9303be01dc163885d00ae00bc7a68229011a02fc4a6838d003a149a163c2bf1d26077c03b90810316372c21080a7011a0b941898305062e17e42f98ff7034e055c1638373061d02fe15f8e9303be01dc840818b014e02347a6802f10ba08a402b81a702ae0afc8408313017e121c3de894f1ab10bd617a81e48763029c1a542f5a0c20772150c87711e228f41508a32841f0c4c174415f83aa0fec1138fd7041e057a153c61507f621c410483dd0dfa1a3c1e286b10ba6172419182f505d6392c53c8e7f12d5057e4d088bf02be08644c2420f90e22e8c0facb15212102466138fd71dc607d202ac209113e3d6c03380910126083c3ab85a10d1e1a34613863100aa01ba107cf5b00ce3f5c527899d017a150a095c209043204ac42f86fd10ad04ae44986fd1fae1002048c0a7131a274c09589f680c3094c30280771fb20214230818d06ee0f141d282db05ce4154041833506ea02444fd837b0dca05dc1078071106e1abc27e87af00c20a9a107c06707623c9c2d08a51041e274a1d8c067107e36f41d8446383261eb41af4461814e0c6c0d344398c42205204ac095006d104e0c4803303c90f7e1708322878716ac21c434b90160cf21a4c91b0072225a18fc4e50c6508060ea820085db19745928ef8856f37dc0198da683532b4c00981a8854b0d3474981e083730cdc19182ed13bd028e1ef80a2822b098c071c01704f103760418669069612b41a440db81ba0452051c4d109ae09bc0dc81390c3a17ac18f83c3014610442e885911d622d545ee83370676038c0d38057044a0a94018803b0f4641d415b847d077100ee06d803b04d50c7e0518411066e1344071807501d1028e13784d703721344051813994ae067419140a38c3a09bc26b85d10b222f741dc826f17ba06c420e861d082604e474284d70ba2)))) (q (q (ReplayFast.packedGroup 6 0x69c22280f700ee074c0579035009a36846d4810922320d747a6816905c20b92084c0050f2602bc18b81d3206a01343b18077034e062c0378f55043e39a403390370212045e50389fb084e1ba2084c0050f2601dc18b81d3043e07a40ba864d0cee069c0c68549031605dc0f3821502ea193437583770362152400e8109006e042e26e8131035a2c5c436410998b229c462940f7834e0794282812f048a12d40bf8eaf000e0bd2075c33707e1038e10f861f00061fc2070c1cf0169037e01b8885133628ba06ec0370c520eec2264005800a072c07440c7821600da020c1c7006e29a477183dd110a20f40b18858800b0104074800502d22d9408b81090321020e0b481d300ee03040d787f70eda187c086837b09c500160418005008203a404681d300de0a3c03380c708fe2d940ce90f90c8a043c17b80dd006e003c12384dd04762c1206ec8130392035e41b86af134a01c2063c041011a231c0e9828f031615f439480de8107001402080e9011a01bc06b817904e605a406e865d0106061c063811707662cc2063c289018d020e0b4827301ba1974046828f0316020c0bb872902fa0a1c397819f01c2050c07140d781d2074c0028041011a029c01680830aee204c02c80c7803a009462e408383a60a3c06b818a805b122c3fb82470ee200b40634005808203a4046800501d6070c07b805900820a3c5a18083024203fc0cf89af0bde0e9c15e8374824301041478169034e011c09040f781d2001402080eb0386061c04680f68387010404688c703a60a3c0c5804d0e523d340a78da101be05a45a18d770c6e1dbc0418a0700021594216842106be0e9a06fc1d300ee029c310845b034e011c0e180df06420dea0e1c8df09c503ae04680eb030e15dc50d40eb811a074c147818b009a1ca40be863702d203aa002c04101d20a3c0028187038600a402c81f182d20f8440641c3851e0104002849d01d2070c04683d116ca067487c82dd0c8a043c8934005808203a40e1808d03a601dc147818b009a1d8c39480051dca087a002c28f014e116c0d38005000206040224005808e029c0028322838706fc3b8853b00a6070c0c38571059e0874257819705c5070e0e9828f03161e84075c0a701af116c05dc1fd03f60abc19c805311a1027e05380a3103d0116023837b13f5010607480410176011406b809f03a60a3c6f78077018206c424987f702de138c5038f410c3e021e216808705f60f2c1ff4087814e3abc0d38001009603ac7df40458082035c0228087014d011607480d7018a01040e980c90176061c03b8045033a00f404f828f093a0e241cb85f30dba09441db8a0700c63f3a022c0c5051e03240c38077034e011c2b7876f0df227ec03181c3032a0d9419e87d5069a011207bcfed0751035e14780e903a640d205dc0e90082074c05d857d013d02ee02080e903a60a3c05d80a701ae021e1ce8449004a021a06bc0a703163d340bb806f01ae03dc071c00d006d02ee1bb8041031603a40e9806f051e02ec5b2819d063640d406480c5007a0d640c080e3073a027a071c5d308b6108c15086e71f160a742e484a109a609945f440d78ec61c3430f90a5062102ee14780e28083010414780bb0066035c359903481af00cc88c818708fe079c03780a70296035c0ba864d0cee07dc05686b9161a228454a8213139e00da05dc033223207c405181f701760e6c018814d01c507c61bb80332232061c03780a703e21ae458682a101c507c62bb83d0808303a40e982b301d201bc02086b3031607f40fd828f037e1ca488c86b302a6028c2be818b02ee094c25d80ff04963fbc0f8425382fe116c0d383391c1e12d4258825308160c8a020c2b300de029c0a582cd015a116c2be818b03f605f40bf81e7051e44640df8339014a065c0d3804f00820b4414085cd05510b4621181750c9a19dc3d2821711d50b360b680a708b6062c0fd817d01d20a3c19c82b10e710b1e12d82b5206e0ed459b42b381d206fc0c581fb02fa0a3c1598359019200f42b78415034d0ace1479034856300f446842ab83060dec00182f4813f005c04f40218042218a07bc44901ed0a9e0b6803c850325344a7828110890a864a68845134a252a147c1cf01d1050e16690ef02860ae2143c1fd055d0a0602e806d0c1e1c5209ac26f0269002633f800907cd09d6425852484e3137424382d50d79093e1ce87ea83e300dc53781f116fa21ca125c14d046b253c422894d13e208da117c16b03ca187c1ce80bb0a421d6446482b720360bd4336835a845700dc3ec899b0541087e386861f0f42138a10dc2ef055d08467b88f4306a907be10d809d03de174c70c81cf0fb907be29181d303b603c20f6c33513b1056e0ad80391f4105be11583811bde0304127837b03a606ba0b2c38b14c904162c38104826f089c30f83c902f6030414e82d104c20dec0ca81a7026e0c6c3b64105820a14446fa416182d20f8431b415f8302258a032c0bf057e0d6401a833d030e01920a8c225014e1b24736818706263a720a3c8b3001d051647c88b912660e0c474413583c206cc0f28f6d04c203ca095c3171b35044e30f8189032e0512052c35901a5016e24e818900661fdc0c3857702a2196c0bc8147014a06fc167805b067900b624e81870aee054401689c0820702bc05f40cb819616ac2d8821f0f51) (q (ReplayFast.packedGroup 6 0x16b465684f519e210f40d38185193611940f6807d80063ffc674401d802a075400e807300fe089c05681d903aa01f402c8091101e2c3434c8812812301640e590a5044101f60378227015a075410481a7031a01f203fc01503aa01cc00e80ad0432089c10480a3067602440ce8059137601fc4bb4091834e036c03781a7031a028c05680f6803b07541048093003a089c112883d204601bc1dd8036803b024c0ec81d5014600740ce8059044e0894063812500dd0076051809303b2075410481a7031a01bc1138225003a024406380b301b72d0c1f0830d066e12dc13e8322818f000c1c6889b120902ce2398607090e0932049c33b0126016411280c681270cec0ea8209034e06341138225012620f2048c00319fa0cc467f401d907a24c477188fa802b0054048805900060a140378219044e0564510818d003a02cc5df831301f902ce1e2822704122dac6138fd7041e3b8c37e8335053e261c444401d81460072048c015044e082402c8285107a01bc1368159144206341e28ac5107e02441f481f511ed024e048883e803b09b44b8813b02d2046c3b78822802b000c104822502a6089c10c806f0166366c0d0819d0272005400181a1003a01bc18b85c701ba048c0278a650466097443989cb1452024c06d4139800604e400acbbf002a31f209cc073024a028c74741258006013c125859f100e0c5c2e3412381462daa06ec03710920eec4a840b38166036618b80e8818f089c0a9820900de20f402e804f066a228c036829f0c5a36d4355868d0eae106a059c0b5044a01bc11382090aca063419d80c680fb3f5c6138ee3079901ce001827707c50096001827b107a0094126860702922b5c27384dd1dc6379c47d88cd0cc616a429685e4804b20f44568ee3116d007600180b3198d005e19a829b05ae0c144098243068a119c03e8e1505860dcc160877e8007000c0d28017003a0094603844702ea192c34e8025002e000c185831b17fa300c28985b107e9007618b800380061e4c5b240058112018c1db400380060c545b2400381ba062c00b8003000a007410686470d2e07ac192832b004a0bc4603401d81ba062c0018021000b2d946cd807301ba062c0bb801700d6000c037830506261c2c00e800505360cec19a83fd01b2077c0d3818d027219943188daf0246053c07887d8824702bc6f78089045a223c880911481b3005c06e806b0006076c0cd857d070e1122002c0170e16037403580031d2604745dc800504aa153c06f401d80e600742b9407396ca2e1c03982e102462202039c01701ba000c0f083050626001415f818b03d205d432486e10c961a740ef8255052e0ddc035826f033601cc03780af02be09c4092801d01b1057e0af8c2518221534342415f8d52130c5e941518306015c10d414393b2097a098c2e902570cd40f5412581ba229c4cd8a588247000c06e8b8703be0954170803708a601ba039c26d011e1b647628b8900ea01cc19b912682430cdc115410b934a0faa06ec02510e203740858017180d042e012810b03aa005c13c85150c8e03740018bdb024a2f3c0ce80dd16c9042e07480dd862e005c085879301b9042e4388e51003a0c4c070801721aa192c34e844104f22e6c2d88513060a2e5a084c4591c06028c207833704e903860d0803e81bb00745ce403f83aa366a010c2d71711001600e8ba08007000c18b8004800f037450e4003800600140e58007000a000c10c80e106e200841138225007e042c0e688710aaa0422063c037018e3f5c1dd83cc82173d041a68193032a0a8c1a34109800a000c1138225043203841b8803f0536011c0c68871041201bc19d82d7018e04544098463114100fe0c68871000a1e4c0e681cb041201bc070803f1e0e288407bc03701ee3b8c4408897089a121c12040f78c52289a059c0b304f102860e081708043000c00281cb000e03840018371000a21c40e68219031a089411381cb041201bc01f8f0705c21e4c1d383530752054c0f481750c8e188c19b8021006e29bc513828d1dc6103443f402181ba008201fc3130009000e0028315000600fa022c1a7088a03da001c045089200143c980e1008a042400181d300ee062c0dd817d03fa07ec050810b0d6625dc35981a70ade05a481a410b8f26062c0be80a100ae1e4c0c5817d014201bc0d3818d032e15bc19c812102461b0414d83fd0f26062c0bb8e8f0e1600741f98527166a2964085887a82431e4c0c5817d0142069c0cb81e703d205d4326867702da02b410b87a5114205442e94003800a1e4c0c5812100060c5c0e0800503ca11643c9818b034e08fc0c9815f0555000e0018004824300140f284590242028c1414121800a1e4c0c581fb03ca116419c81fd02fa06f4069812106f20a9c1434121834e065c3354109808a00143c9818b00de03841bb8317034e04240e98157206a01346d08da9024201c441b876f134a05a43574121800a1e4c18b81d30316069c0ab9035009a05f431b816912c904260958004808b00143c9818b01c204242be8df72212074c0908bd10382410418b81a702be0112090c0050f2604242be81d30316038400181bd02fa04841bc800786262882001c2f5000e000c18b8ae7034d048608480050f2615f40e980d3221203840c5817d03fa07ec0bc833902da0ac4335410981c200143c9818b062e) (ReplayFast.packedGroup 6 0xc65640b380062f02054c003187502960018ce88143000c677408f8006338203ac003197d01c60018bc480db000c67c4061800633b202ac00319ad013e0018cc28087000c663403d80060f8a010c007002e0084052803d009e0ddc0c5806f05c20b6c02c856500aa01346d48043147605f47d8836d0c6e065c0b4829d05fa116a02ac37703ba288420480d700a224d2027c055009e06740c582e106ee01bc19d806100da035c78381d315b901b6234833501de0c8c819836280ab013c0ce818b05c201bc0ee806d02ee1b6402a802b014101b60ee83770316028c74e80d7074a0a1c0cb873680ab0ddc02a833b0541013e02786d900e9013e2b2818b05c20ddc03781dd009e028c74e816d074a035c39b81fb05620a1a027c18b06ee05dc037804f02a6010c1ab82810166012e542827880870cec06b403d814a001c0c58021002e00f40ce806d00e20ba42248e2f08f6023c1b68043009637e419180a90f4d023e46381dd0ece02ec0fe8621083e3fc402883ae80e3000c0ce88c704c606340c5817700de01c4505833b10262efc0098c3a80e301c441b84511bce18243328b7d0da616c471b833b0d5d01b6003803d033a029401080170e0e062c036808f014601f2047c003031601b413184491476035422c808f1ee2071206ac003122244644a7406d8006098c0a9818d02ee01bc29781dd107a01740d586650da618c403680cb014605b406a81fb0ade0a1a06ac15300e222a41f686ae807b0294003818b0042005c2b2803d05d21124717847b00b20d5c0278007031605dc037815301660c2c05b82811d3a054205bc00304f202dc66340b382a620f402e806d0c5a37743798aa90bb61e2447b88e704ae2dd201ec017007902960038017014a067405940cb84ce0792052c00300d6046401ec3170ac9008600380a50316005c01080cb018a032417080d5007a0d640be844881ab0324062818b06de15940ab856f03be0d640c085f502fa01cc06c851b1d3a0ee470783950962035206cc06f07360ddc8868f7105420cd44258249072a19f206ac5bb07bd032e0378007014a005c1b7839b06ee008400e844917a200dc25389a51571029600380210196062c2248e2f05d2034c0528057000e062c00b8565032e1b2422d81d30255032e18b8007002e034c19d818b00421594065845906260cd4819843903de1122065c00303be1594069818b04c60b5c06581bb0891032e001891103be022407c8117129e027410782388043001c04983170006001c010401784de005a063c00300d632ec2c08cb3086a32d2059c003004301ac0098c30802f005c010839906ee001c12a806f00f7003c08580368043005c003824703a2062c0d0819b00420ba47a685750bf60cfa010c0070676068413682470a32074400382b70316008400fc20f00f617241828eb905763c6200bc017003e076c003818b02ee095413681a100de0b84059805582a60ddc19d833502820152059c007031605dc864814102960ddc19a805580aa2d2c26f86651bba35e4343828b14810156063902112da29fc54188cb1111005e00f800703a2062c098819b034209b400f81db000e034c0e884590676005c2248305070d005e0b68621002e160200fc055000e06840cd80b5039e02cc170800306760e9433484491862007c65840c7946a21d44d28a3681670b8422d839b039e02b40ff8343070e0bfc1ac40ad8892024e001812680f3000c5e1854d178d01561368003000e244413081a1033601540e78079067601f60b68075866a01d203cc0030316022403c87bd00f614d442e81eb08f600bc259830105d60f9c40e870080f7083c0018bc1002630f203cc18b0faa0354182872e80ab034c001852f03c206cc0a24025800601fc3dd401b800605ac1ce807b0b8d005600182c88023000c67e8bb100fa25e2003c015044e01541128f3f044e001c0128055044e00541128f3f000600541138007003601541128079007e17642ea81cb00b2022c0a7834b034e0e9c1b081691686050c2b78a57002101e618b8dcb0ffe010620f816113120004757402583b2175200dc22704da001e00d800703b20362003c0030036015418d8225004a0c5c10c82090ba600fc1c6800700dd00fe00185d314ca032c6808ccd0b5e33e2012c1a1003701541128219002a082400d81cd03ae3cfc084800302a600941bb81a700de06340a18337008100962ec8079034e0cdc0a1401b8e0e000c02a8225062600fc13185d3003631046808cf9020216bc4c1885112be059445d401b80060054189803f04c6089436c80550432082400d87ff066e01d200dc5d3012229940378235034e063423486d903c6011c0128245063e024c00d8b8b130621441c5895e8037000c1658c37003631e2049c0031786052401c88508123000c2d68aa280ff000c5e385ab178101f60018ab680ab000c03f8317012201fc18b80e10522000c00a82db062e360c15f818501b2072c02a830b033a01f432c829901961a52048cbc50032336a03fc70705c2005203ec003194e336466e822319ae334c27a85ab1ffd00760018110802b00540ec81d50396007403f800319e6331c67a85ad195a13d4678843d030a326c232807d060a0c1c2e38f0714c901fe001801503b2007467a81d5198e072c6568cf300fe06743128ca280ff000c6798cc719ea))) (q (q (ReplayFast.packedGroup 6 0x124c1de80af011a37bc0b78a0715e6021a002c01700fa006c053819b00120ef40578031030e06840028261011a0d2c1e28035828e03d2018c031001201f40578007002e048c01d8110803700c40048035003500c600483bd00fa0234003803100de00d404b805e80c701bc003801704aa098404a405f80fa00240188035002e02341de83ef02961264249806f08fe001c6f7837b029a015e01b84dd139e3eac5154035893200cc003816b073a41dc0408057060e044c2594031802e00241de8a65006e01f4046800700de062c01883ef006a018c1bb839700d2017c82481a910920974439405f87de025402f883080c7005c04683bd02de010e0a68072806b01bc1de8007002e0954130801f06ee0252018c16b073a10dc127400980fa02340038017001200d48678187013200c4053806308663b0c35c8801027a010c29f88a080c702240198031067a018c7b38a07013a0e843a480ed00c902763c9844900d701ac05880fc813300d40c3801700661e4c004807d000e0264053809d161a1ae4056409d802e001c03e8009006a00cc0c38099014e1e4c037808d14ca04e414a844908663b0c400813d018d02663c9808d0146299404c844901a23b0c571814d04ee04e204cca1d152900d6004807d0112001c00b818b006a0264064809d014e0e8405080a50cd20b7c11440a5814e062c7a680ad05ca030c6e540a1801201f401a8099002e02741d080a706ee01bc0468007014202a47c18094813b01f400480350132031406480070316028c04e8fad02fa10541b58358813b001c00b80a108ae02b201ac10300690266003818b001201bc03e8089002e026405380a5015202e404e817d04720d6405f8e9d0672065c02b8a66817f029c6e582c701860b9205ccdef03163d3422481b7067a44740498b37017102a60c5808d002e0284118814c814b090454a80430aa2037a050c0ad1d260292004c07d010a001c12a81cf01421e4c0c38e1d01510016046833d000a0be400483228153112403580190211028603e81cf04de098412a806f011a001c00b80a106ee062c5c480a90742025433480be8153005c03e81cf00de001c050818b171209bc12a808d072202a40888337081e0c1418988c3002a03340be8327019f0a4c01b899b085d0336003801703162e2405fc449016b03e403582cb020102a600b806f000e095422e8036814b2994056844901b201d418985ab01ed028603e81cf03b609540378007002e049c06f809f83162e2409d409982d637bc0c586b307ee0eb4056407d800e02d40f2803300fa08bc08383770a3e01bc4bd800e80fb026400380b503ca07742818033002e034c0c58377013e01f40508e9d074202940de817d0dbe02a402b89628153069c0cb8340814b062c00b8f4d0222033c01b40a180fa001c05a81e501a60ddc4bd8099006601bc00b80ad0ea20a8408c809480fb028c03e4099800e02d40f28459022a0774281803300de005c069897b031602fc1bb809f062e05dc01b81a7050613740c680a3035a052c53486650da602642248751080e411204cc06f000e005c3aa80e101f6037203dca650f9e01ec2b68a2a812f0ddc00740238eaa008c07e4095806e01ec51589a510e501f6003816b0f46005c4c080cd0f8e02647b58811089501ee0a5803714ca0fbc3e78e591c221a3c3438689142218e433c86fb0209001e4388189000d008604b83db0645005e0508017006601f403d802103be01dc4bb8021002e127403d807d0066029407f8793012602a40d391191eaa06340ef8af30c2200dc04a866506760c8c36986d70da20f1477e40c78542010a054c021002e12743c980ac814b061c00b40a1802e00cc03d802103c901f600b8033092a126c0c382e700f6008403e836f002e127407f8def06f6112435c8b0d114201ca03ec01700421e4c049407b802e1e4c030c1a10e0d00860c48016803f07540ed857c802f007c07f8007002e0084030839300d201ec02c804d034e0b840774061803e03fc003818b002e047c01082b70afa074c03d808b00b240240d38f5500c20ba423d885d032e07e2030c0070afa074c884833b056e062c00b81b10a92045415683351f2a07ac0cc820f029e03c403e835100c21f4c06b8013802602a2030c20b018e0354052806101420eac0da40c7957e09641be407d81f2036421d80c680f7007c19d811f00f9007e07f8017000e07740c58021003e011402c801f01fe005c010800707320ddc03781b1001f01ec01b800f134a113200fc01f01fe001c010801703ca14840ee818b017603fc003818b003e01645108f4d041d007e08f80ff000e008400b81e5067607740c5816d003e0ba4717847b1e9a07e40fd81bd0562258a00fc0ff000e008400b81e50676045c15b81dd0a06062c0d8811f022a08dc1018f4d04d2007a08fc021023e0e7c07f80070afa0f041358f4d03a638a208fc021073e03fc00380d28093047c0b4843102e5008607f80208007000c0244035800600d2032c00300c904ee001815c8273000c214413180061e5a095c0030aad049e0018910824b000c21e41238006171a08dc0030ca90466001838c822f000c297411180061762085c0031ce904260018dba8203000c65940fd800632c207cc003197503de0018cb881c3000c61840db8006335206cc0031979035e0018bbe81ab) (ReplayFast.packedGroup 6 0x3c00d81d30012028c00b90a5002a06741bf8042802b005400880050006001c037800f031605dc0948069001200dc00681548037062c30f81df0ec6006c71880e32082009c85280e502d21df2007c0030022001c30f80050342068c13681db214a3f6400d84930932158c007401b8fe2062a008c0070016079428c826b0006077400480a3002e004400e80150092287200ac4090005002e0018007001201bc0d0800a80272a5407b85b101b100460038003001201bc005c0170146299401b84091442220451388cb12c1002600487930006028c0378005000e005c00580110026047408a813b0316006c01781bb046a01640b04013802e001c001800900161e4c002826104da004c0e7809e802700443c980a30276062c00d809f022e399410381b3024e0512008c79302f2006a005c0090006028c0028007002e0c5c0058011023a032c6e5902708ae0102008c00b00121e4c003818b000a005c13680111b9642947ec83a7083a0d040c1401184da068c00580090f26001c18b80030146001400b8013016a1024749801100e201e403f8aa080230d2401b84870021004e0048793000e062c001801705b239940758f4c801700243c9800703160c5c00180170c3e0c54208800b023a069c0158e930fe1002e001861f00121e4c003818b000a09b400581db214a1fc2005c26d04aa000c0048007002e04a4204806f000a0a9400587930316399409080b480171e4c0c581291cca005430f80a302fe1c8c0b380ce8013000c00380170012048c085806b0016004c1fc400b8016001c0048003024600cc0bc817b003304dc503400b8012000c00380170336068c091810b00d6002c09482b702f642dc167832b07ad002e2248337056900260038093000a005c00483a70016004e2bb84488017005c00380050316044421582b880130ddc00180a300de001400380170252002423f80330016079404280290256102401b80f50c4e273c2c686ef0c6a004c2d780b300aa0b140474013951a22640ad891c8017005c00380030252002400583f90235002e13681a30342005c0038003025200242b184990926187c002800b1fb2003e20481b88017068c0cd81a104aa005c003800302520024019806f000a078401b800b0fb2266c07a400b830e12643b88205037e0bfc16740098316399408840038006005c0028e8f002e001400180090752035c18b80128013005c002800900063a3c06b801901b5002600280090007005c00380030136001c00180c1002e0014037800b003e003c0d88a65014e0084249803303ca077c09c8077052a00940168977034d00b600b804706f6206412c8a26804b001c0108033000600b2010c017000e001403780030016007c007802100b206c450e40218042001c0c58177000615f400b801f006e002c0d88a650c1201bc26e82b7000a029c0d3818d035a199436980250062074c8048f5500ce029c00b8323078a10140554031800e000c00b800500de007c01b8117144220ec48183c50351009601b81b114ca1824033803907de1012010c007000615f40c58017000a01bc005801f001e06c4053853b15e2080c0bf814d03f223640ac819710b5003e54a80b7001d007e00580070006001400f803303ca077c03b89770006002c00f87930e0d007e0d88005000e005c0c5857d0276046404f801b04b606f40e982031056045c028823680170954001800500ce029c0378007002e26b4136800b001e045c00f847f07de015a005c26d04c2029c00581a1000e000c00b801b0f26042c1a583c5014e26b401a401b83163d3409d400f806e20ec4cd88ec801714ec0018005000e005c005800f0066061c10081170269003e00b8007000a000c005826d014e26b42be82070476018a005c05b0afa074404f400386ee029c0378005000e005c4d68003006e2994018800b001e1e4c0198139052a24fc4d2801a801f005c003800500de0ddc05389ad0062002c007818b1e9a00940458059009a069c0a78445224e0b940109036807324fc8248a94804b002c003818b1e9a005c002800300621b6c1d180a7135a0774022819d0c8a00741ea8a1c8017001400b8007000600c41d180a7135a29941bb806f040615dc21986690016074c3948763034e3d54012804d017639a422d88a5022a134c2d6806c804b053404a400b800e001400b800300620e8c33486db15e210cc2bb8203014e26b41bb81e5008a144446c814d00f5000e05389ad06ee0014033806f000e005c001847f0f2600cc018800b07121364012811b026204ac01c85ad12a607cc1948b0500ba1614498403984f200f4162804e804b0e240f285630ae21e4c81a802500a6043a012c5f3002e0cb2005c563030e04ca001c0a7000e005c0c5803100063d340888317023a0cf4022838500ee0b92001c0310232001c0c58177014e26b41bb800500ce01bc00b820302fe05f415088d90746069c334818d088a3d540d98045037a04bc001800b009a0b94092860505720c94012803b0072101c3658ddd0cf206b40d585df025a017411e886e807324a401c889c8077019c26e81ad0cca377436986ed1e0213b45a08091007224b2012c02500e100c6003826d014e26b41bb800f00dd006e41e887304162162004c0170751001600483bd00fa0234003801b006200cc0378187000a025c32990930932)) (q (ReplayFast.packedGroup 4 0x10481a400b80021e4c0018005000e005c136800b1d26372c0e790a5083a062c0c187a121ad00060378017001200dc26e8003014629940028007000201840748011001e2a542c0801302d2235c00a807503a62044334826b07ee04fc0738e06802b00dc2d68a63144e152c31384e880272a5400b8a1c802303a403080010006001c30f817907920044790808302d2043432983f704d5004607480010006001c008803304d60efc3f54011800e0004001817902f6018400c400f800e00040048003000a005c00a8179031d00060378017001200dc26e80030146299413d8005000e0004007800d00362a5400e83a7003e14a41358011009a01647a680131b521154108401f952a01d42d783e101ed00760428377006e29943048153029a166c239801d105e251405e852d0b4a1a6a00ec0112231006e0008009000a005600b8b3e8023074c86b400f800e008c0038001002e0034209818b03ba06cc0048003014600142248751001e05a41e38286801f053402580f2801b001c004801704aa117a000c00f000200cc0068001030e00cc0078003002200a4004801703e2069418d803e801b001c00290348003003c0018011000e01bc00480050316006c2b0801502ee187c01b8169009a01645a18637000209fc0068322802b004400380050006) (ReplayFast.packedGroup 1 0x170006028c0048a65000e00043c980050136003408a8e93024e28bc2cd8259122a284a002c001000600140038017062e002c7498dcb08ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26040 : (runProg 6 (evenMask 217) (s26040,get4 s26040 0) p26040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h42 h68 h82 h84 h86 h88 h90 h102 h104 h106
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26040 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4656 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1389,Z5652,Z1389,Z1389⟩,⟨(R Z2476 u40 40),(R Z6843 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1618,Z5833,Z1618,Z1618⟩,⟨Z2652,(R Z7051 u82 82),Z2652,Z2652⟩,Z3595⟩,⟨⟨Z691,Z5016,Z691,Z691⟩,⟨Z1912,(R Z6104 u82 82),Z1912,Z1912⟩,⟨(R u113 Z2946 113),(R Z7292 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3861⟩,⟨⟨(R u84 Z953 84),(R Z5191 u120 120),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2251,Z6684,Z2251,Z2251⟩,⟨Z3123,Z7765,Z3123,Z3123⟩,(R (R Z4162 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z4712 u120 120),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u84 Z1429 84),(R Z5706 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2527 113),(R Z6878 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u79 Z550 79),(R Z4900 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1770,(R (R Z5852 u42 42) u106 106),Z1770,Z1770⟩,⟨Z2700,(R Z7194 u82 82),Z2700,Z2700⟩,Z3661⟩,⟨⟨Z721,Z5045,Z721,Z721⟩,⟨(R u102 Z1968 102),(R Z6194 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u90 Z3006 90),Z7594,(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z3974 u72 72)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5462 u87 87) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2289 u106 106),(R Z6730 u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3175,(R Z4364 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4749 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1482,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1482,Z1482⟩,⟨(R u49 Z2545 49),(R Z6915 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3463⟩,⟨⟨Z590,(R Z4958 u87 87),Z590,Z590⟩,⟨Z1820,(R (R Z5962 u68 68) u82 82),Z1820,Z1820⟩,⟨(R Z2774 u38 38),(R Z7238 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3735⟩,⟨⟨(R u79 Z748 79),(R (R Z5120 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u42 42),Z6403,(R (R (R Z2108 u9 9) u33 33) u42 42),(R (R (R Z2108 u9 9) u33 33) u42 42)⟩,⟨(R u127 Z3061 127),Z7655,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4034 u72 72)⟩,⟨⟨(R u90 Z1267 90),(R (R Z5506 u87 87) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2345,(R (R Z6760 u68 68) u82 82),Z2345,Z2345⟩,Z3215,Z4466⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z4835 u72 72) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R Z5771 u42 42) u106 106) u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2596 49),Z6998,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3539⟩,⟨⟨(R u79 Z645 79),Z4992,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 Z1855 104),Z6032,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2846 127),(R Z7261 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3794⟩,⟨⟨(R u15 Z766 15),(R (R Z5150 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2217,Z6567,Z2217,Z2217⟩,⟨Z3100,Z7731,Z3100,Z3100⟩,Z4104⟩,⟨⟨(R u90 (R Z1338 u82 82) 90),Z5616,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u102 Z2389 102),(R Z6814 u68 68),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u63 Z3241 63),(R Z4538 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4668 u42 42) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1394,(R Z5659 u96 96),Z1394,Z1394⟩,⟨(R u104 Z2491 104),(R Z6847 u68 68),(R u104 Z2491 104),(R u104 Z2491 104)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u90 Z488 90),(R Z4879 u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1629,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1629,Z1629⟩,⟨(R Z2669 u20 20),Z7118,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3615⟩,⟨⟨Z702,(R (R Z5029 u42 42) u106 106),Z702,Z702⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6140,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2955 113),Z7444,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z5436 u42 42) u87 87) u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2261,Z6708,Z2261,Z2261⟩,⟨(R u63 Z3137 63),Z7787,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4720,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1436 90),(R Z5712 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2532 113),(R Z6884 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3326⟩,⟨⟨(R u79 Z557 79),Z4908,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z5860 u120 120),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u113 Z2727 113),(R Z7218 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3668⟩,⟨⟨(R u15 Z728 15),(R Z5051 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2002 u40 40),(R Z6200 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3019 63),Z7635,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3998 u72 72)⟩,⟨⟨Z1142,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1142,Z1142⟩,⟨(R Z2294 u106 106),(R Z6739 u68 68),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3186,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4758 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1493,(R Z5739 u96 96),Z1493,Z1493⟩,⟨(R u49 Z2549 49),Z6972,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3489⟩,⟨⟨Z604,(R Z4964 u87 87),Z604,Z604⟩,⟨Z1827,(R Z5984 u68 68),Z1827,Z1827⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7244 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3756⟩,⟨⟨(R u79 Z752 79),(R (R Z5131 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2130 u106 106),Z6474,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,Z7691,Z3071,Z3071⟩,(R Z4046 u72 72)⟩,⟨⟨(R u90 Z1315 90),Z5594,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2352,(R Z6769 u68 68),Z2352,Z2352⟩,Z3222,(R (R Z4488 u42 42) u106 106)⟩⟩,⟨⟨⟨Z354,(R Z4839 u72 72),Z354,Z354⟩,⟨(R u86 Z1535 86),Z5784,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2610 49),Z7029,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3557⟩,⟨⟨(R u79 Z656 79),Z5000,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1868 u68 68),Z6063,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2881 u24 24),(R Z7267 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3817⟩,⟨⟨(R u79 Z788 79),Z5156,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2224,Z6596,Z2224,Z2224⟩,⟨Z3109,Z7739,Z3109,Z3109⟩,(R Z4112 u120 120)⟩,⟨⟨Z1343,(R (R Z5633 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2401,(R Z6820 u68 68),Z2401,Z2401⟩,(R u127 Z3249 127),(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4676,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1413,Z5668,Z1413,Z1413⟩,⟨(R u104 Z2498 104),(R Z6854 u68 68),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R u63 Z3270 63)⟩,⟨⟨Z512,(R (R (R Z4884 u42 42) u72 72) u106 106),Z512,Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,Z7133,Z2681,Z2681⟩,Z3619⟩,⟨⟨Z709,Z5034,Z709,Z709⟩,⟨(R u102 Z1960 102),Z6160,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2965,Z7458,Z2965,Z2965⟩,Z3879⟩,⟨⟨(R (R (R Z1048 u5 5) u17 17) u22 22),(R Z5441 u87 87),(R (R (R Z1048 u5 5) u17 17) u22 22),(R (R (R Z1048 u5 5) u17 17) u22 22)⟩,⟨Z2275,(R Z6720 u68 68),Z2275,Z2275⟩,⟨(R u127 Z3152 127),Z7794,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4320 u87 87)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4732,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1455,(R Z5716 u96 96),Z1455,Z1455⟩,⟨(R u113 Z2536 113),(R Z6905 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3397⟩,⟨⟨Z579,(R (R Z4914 u42 42) u106 106),Z579,Z579⟩,⟨Z1808,(R Z5869 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R Z7228 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3686⟩,⟨⟨(R u15 Z735 15),(R Z5055 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,(R Z6216 u82 82),Z2015,Z2015⟩,⟨(R u63 Z3031 63),Z7641,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z5489 u42 42) u87 87) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2318,(R (R Z6748 u68 68) u82 82),Z2318,Z2318⟩,Z3197,Z4448⟩⟩,⟨⟨⟨(R u2 Z258 2),(R Z4767 u72 72),(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1497,(R Z5748 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2569 113),Z6982,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3498⟩,⟨⟨Z614,Z4983,Z614,Z614⟩,⟨Z1834,(R Z5995 u68 68),Z1834,Z1834⟩,⟨(R u102 Z2796 102),(R Z7248 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3761⟩,⟨⟨Z758,(R Z5138 u96 96),Z758,Z758⟩,⟨Z2135,Z6539,Z2135,Z2135⟩,⟨Z3091,Z7696,Z3091,Z3091⟩,Z4072⟩,⟨⟨(R u90 Z1321 90),(R Z5602 u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6784 u68 68),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3227,(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R Z4848 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1545 90),(R (R Z5818 u42 42) u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2624 113),(R Z7040 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3578⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5005 u42 42) u96 96) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u38 38),Z6080,(R (R (R Z1894 u5 5) u33 33) u38 38),(R (R (R Z1894 u5 5) u33 33) u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7284 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5173 u42 42) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2238,Z6616,Z2238,Z2238⟩,⟨Z3114,Z7754,Z3114,Z3114⟩,Z4120⟩,⟨⟨Z1356,(R (R Z5637 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6830 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3253 127),(R (R Z4624 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4690,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u49 Z2515 49),(R Z6870 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R Z5848 u42 42) u106 106),(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R (R Z1733 u33 33) u38 38) u42 42)⟩,⟨(R u84 Z2688 84),Z7167,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3644⟩,⟨⟨Z716,(R (R (R Z5039 u42 42) u106 106) u120 120),Z716,Z716⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6176 u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u90 Z2995 90),Z7588,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3883⟩,⟨⟨(R Z1075 u87 87),(R (R Z5456 u87 87) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2285,(R Z6726 u68 68),Z2285,Z2285⟩,(R u127 Z3163 127),(R (R (R Z4344 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨Z159,(R (R Z4740 u72 72) u96 96),Z159,Z159⟩,⟨Z1470,(R Z5730 u96 96),Z1470,Z1470⟩,⟨Z2541,(R Z6909 u82 82),Z2541,Z2541⟩,Z3456⟩,⟨⟨Z586,Z4919,Z586,Z586⟩,⟨Z1814,Z5934,Z1814,Z1814⟩,⟨Z2750,(R Z7234 u82 82),Z2750,Z2750⟩,Z3704⟩,⟨⟨(R u79 Z743 79),(R Z5094 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2061 104),(R Z6227 u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3050 127),Z7647,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4022 u42 42) u72 72) u106 106)⟩,⟨⟨(R (R Z1261 u9 9) u17 17),(R (R (R Z5493 u42 42) u87 87) u106 106),(R (R Z1261 u9 9) u17 17),(R (R Z1261 u9 9) u17 17)⟩,⟨Z2340,(R (R Z6755 u68 68) u82 82),Z2340,Z2340⟩,Z3208,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4828 u72 72),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1504,(R Z5752 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2575 113),Z6991,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3517⟩,⟨⟨Z618,(R Z4988 u120 120),Z618,Z618⟩,⟨Z1846,(R Z6008 u68 68),Z1846,Z1846⟩,⟨Z2806,(R Z7254 u82 82),Z2806,Z2806⟩,Z3765⟩,⟨⟨(R u15 Z762 15),(R Z5144 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2197,Z6555,Z2197,Z2197⟩,⟨Z3095,Z7723,Z3095,Z3095⟩,Z4092⟩,⟨⟨(R u90 Z1330 90),(R Z5607 u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u102 Z2382 102),(R Z6807 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3233 63),(R (R (R Z4526 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z4855 u72 72) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5822 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R Z7044 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3589⟩,⟨⟨Z680,(R Z5010 u96 96),Z680,Z680⟩,⟨(R u102 Z1901 102),Z6091,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2929 49),(R Z7288 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3842⟩,⟨⟨Z935,(R (R Z5177 u42 42) u106 106),Z935,Z935⟩,⟨Z2247,Z6664,Z2247,Z2247⟩,⟨Z3119,Z7761,Z3119,Z3119⟩,Z4142⟩,⟨⟨Z1366,Z5648,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6838 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3257 127),(R Z4640 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4660 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1390,(R Z5653 u96 96),Z1390,Z1390⟩,⟨Z2477,(R Z6844 u68 68),Z2477,Z2477⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z452 65),(R Z4864 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1619,Z5834,Z1619,Z1619⟩,⟨Z2658,Z7078,Z2658,Z2658⟩,Z3598⟩,⟨⟨Z692,Z5017,Z692,Z692⟩,⟨Z1923,Z6124,Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z7332,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3862⟩,⟨⟨(R Z969 u87 87),Z5192,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2252,Z6688,Z2252,Z2252⟩,⟨Z3124,Z7766,Z3124,Z3124⟩,(R (R Z4164 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4714,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1430,Z5707,Z1430,Z1430⟩,⟨(R u113 Z2529 113),(R Z6880 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3318⟩,⟨⟨(R u79 Z551 79),(R (R Z4901 u72 72) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1786 u33 33),Z5853,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2706 49),(R Z7197 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3663⟩,⟨⟨Z722,Z5047,Z722,Z722⟩,⟨(R u102 Z1975 102),(R Z6195 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u90 Z3009 90),Z7602,(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5463 u87 87) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R Z2290 u106 106),(R (R Z6731 u68 68) u82 82),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3177,Z4422⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4750 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1490,(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),Z1490,Z1490⟩,⟨(R u49 Z2546 49),(R Z6916 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3464⟩,⟨⟨Z591,(R (R (R Z4959 u42 42) u87 87) u106 106),Z591,Z591⟩,⟨Z1821,(R (R Z5963 u68 68) u82 82),Z1821,Z1821⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7239 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3739⟩,⟨⟨(R u79 Z749 79),Z5121,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2121,Z6440,Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z7657,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4036 u72 72)⟩,⟨⟨(R u90 Z1268 90),(R Z5587 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2347,(R (R Z6761 u68 68) u82 82),Z2347,Z2347⟩,Z3216,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z4836 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1532 90),(R (R Z5772 u42 42) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2597 49),Z7004,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3540⟩,⟨⟨(R u79 Z646 79),(R (R Z4995 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z1856 104),(R Z6034 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2849 127),(R Z7262 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3810⟩,⟨⟨(R u15 Z767 15),Z5152,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2218,Z6572,Z2218,Z2218⟩,⟨Z3105,Z7736,Z3105,Z3105⟩,Z4106⟩,⟨⟨(R u90 (R Z1339 u82 82) 90),Z5626,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2390,(R Z6815 u68 68),Z2390,Z2390⟩,(R u63 Z3244 63),(R (R Z4542 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4670 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1400,(R (R Z5660 u96 96) u120 120),Z1400,Z1400⟩,⟨(R u104 Z2494 104),(R Z6851 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u90 Z491 90),(R (R Z4880 u72 72) u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1630 u24 24),(R (R Z5841 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u20 20),Z7123,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3616⟩,⟨⟨Z703,Z5030,Z703,Z703⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6148,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2956 113),Z7448,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z5437 u87 87),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2262,(R Z6713 u68 68),Z2262,Z2262⟩,⟨(R u63 Z3139 63),Z7788,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4722 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1440 84),(R Z5713 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2533 113),Z6889,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3328⟩,⟨⟨Z562,Z4909,Z562,Z562⟩,⟨Z1796,(R Z5863 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2731 113),(R Z7221 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3680⟩,⟨⟨(R u15 Z731 15),Z5052,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2004 104),(R Z6203 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3024 63),Z7637,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4000 u72 72)⟩,⟨⟨(R Z1150 u24 24),(R Z5484 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2300,(R Z6743 u68 68),Z2300,Z2300⟩,Z3194,Z4432⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1494,(R (R Z5740 u96 96) u120 120),Z1494,Z1494⟩,⟨(R u49 Z2550 49),Z6977,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3491⟩,⟨⟨Z607,Z4979,Z607,Z607⟩,⟨Z1828,(R Z5990 u68 68),Z1828,Z1828⟩,⟨(R u102 Z2787 102),(R Z7245 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3758⟩,⟨⟨(R u79 Z753 79),Z5134,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2131 u106 106),Z6476,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3085,Z7692,Z3085,Z3085⟩,Z4052⟩,⟨⟨(R u90 Z1317 90),(R Z5598 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2358,(R Z6774 u68 68),Z2358,Z2358⟩,Z3224,Z4498⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4842 u42 42) u72 72) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1536,Z5785,Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z7030,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3560⟩,⟨⟨(R u79 Z657 79),Z5001,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,Z6067,Z1871,Z1871⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7268 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3823⟩,⟨⟨(R u79 Z791 79),(R (R Z5165 u42 42) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2229,Z6608,Z2229,Z2229⟩,⟨Z3111,Z7740,Z3111,Z3111⟩,Z4114⟩,⟨⟨Z1344,(R (R Z5634 u42 42) u106 106),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6824 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3250 127),(R (R Z4564 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4678,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5670,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2503,(R Z6855 u68 68),Z2503,Z2503⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5845 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2682 84),Z7140,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3620⟩,⟨⟨Z710,(R (R Z5036 u42 42) u106 106),Z710,Z710⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6164,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2986 u42 42),Z7463,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3880⟩,⟨⟨(R u86 Z1057 86),(R Z5446 u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2276,(R Z6721 u68 68),Z2276,Z2276⟩,⟨(R u127 Z3153 127),Z7795,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4324 u87 87)⟩⟩,⟨⟨⟨(R u2 Z152 2),(R Z4733 u72 72),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1457,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1457,Z1457⟩,⟨(R u113 Z2537 113),(R Z6906 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3399⟩,⟨⟨Z580,Z4916,Z580,Z580⟩,⟨Z1809,(R Z5870 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z7229 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3688⟩,⟨⟨(R u15 Z737 15),Z5056,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2029,(R Z6219 u82 82),Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z7642,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4010 u72 72)⟩,⟨⟨Z1235,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1235,Z1235⟩,⟨Z2327,(R (R Z6752 u68 68) u82 82),Z2327,Z2327⟩,Z3199,Z4452⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1499,(R Z5749 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2570 113),Z6986,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3500⟩,⟨⟨(R Z615 u68 68),(R (R Z4984 u42 42) u106 106),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1838,(R Z5996 u68 68),Z1838,Z1838⟩,⟨(R u86 Z2797 86),(R Z7249 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3762⟩,⟨⟨(R u15 Z759 15),(R Z5140 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2189,Z6540,Z2189,Z2189⟩,⟨Z3092,Z7700,Z3092,Z3092⟩,Z4074⟩,⟨⟨(R u90 Z1324 90),(R Z5604 u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2376 102),(R Z6785 u68 68),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3228,Z4506⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4849 u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1546 86),(R (R Z5819 u42 42) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2632 113),(R Z7041 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩,⟨⟨Z669,(R Z5007 u96 96),Z669,Z669⟩,⟨(R (R (R Z1896 u5 5) u33 33) u38 38),Z6084,(R (R (R Z1896 u5 5) u33 33) u38 38),(R (R (R Z1896 u5 5) u33 33) u38 38)⟩,⟨(R u49 Z2920 49),(R Z7285 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5174 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2240,Z6620,Z2240,Z2240⟩,⟨Z3116,Z7755,Z3116,Z3116⟩,(R Z4132 u87 87)⟩,⟨⟨Z1357,(R Z5640 u120 120),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6834 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3254 127),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4696,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u90 Z1423 90),(R (R Z5691 u42 42) u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6874 u68 68),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z543 79),(R Z4894 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u102 Z1750 102),(R (R Z5849 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u84 Z2689 84),(R Z7183 u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3645⟩,⟨⟨Z718,(R (R Z5040 u42 42) u106 106),Z718,Z718⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6184 u82 82),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u90 Z2998 90),Z7591,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3884⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2286,(R Z6727 u68 68),Z2286,Z2286⟩,(R u127 Z3164 127),(R Z4348 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4741 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1471,(R Z5731 u96 96),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R Z6912 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3458⟩,⟨⟨Z587,Z4920,Z587,Z587⟩,⟨Z1815,(R Z5954 u68 68),Z1815,Z1815⟩,⟨Z2753,(R Z7235 u82 82),Z2753,Z2753⟩,Z3716⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5095 u42 42) u87 87) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6228 u82 82),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u127 Z3051 127),Z7648,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩,⟨⟨(R u90 Z1262 90),(R Z5495 u87 87),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2342,(R (R Z6756 u68 68) u82 82),Z2342,Z2342⟩,Z3209,(R Z4460 u120 120)⟩⟩,⟨⟨⟨Z300,(R (R (R Z4831 u42 42) u72 72) u106 106),Z300,Z300⟩,⟨Z1510,(R (R Z5768 u42 42) u106 106),Z1510,Z1510⟩,⟨(R Z2593 u82 82),Z6992,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3521⟩,⟨⟨(R u15 Z621 15),Z4989,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z1849 104),(R Z6012 u68 68),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 Z2814 63),(R Z7255 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R u15 Z763 15),(R (R Z5145 u96 96) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2198,Z6556,Z2198,Z2198⟩,⟨Z3096,Z7724,Z3096,Z3096⟩,(R (R Z4096 u42 42) u106 106)⟩,⟨⟨(R u90 Z1333 90),(R (R Z5610 u42 42) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u102 Z2383 102),(R Z6808 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u63 Z3234 63),(R (R (R Z4528 u42 42) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z4857 u72 72) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5826,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7045 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3591⟩,⟨⟨Z688,(R Z5011 u96 96),Z688,Z688⟩,⟨(R u102 Z1905 102),Z6092,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2932 49),(R Z7289 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩,⟨⟨(R (R (R Z941 u3 3) u17 17) u20 20),(R Z5184 u120 120),(R (R (R Z941 u3 3) u17 17) u20 20),(R (R (R Z941 u3 3) u17 17) u20 20)⟩,⟨Z2248,Z6672,Z2248,Z2248⟩,⟨Z3120,Z7762,Z3120,Z3120⟩,(R Z4146 u96 96)⟩,⟨⟨Z1381,Z5649,Z1381,Z1381⟩,⟨Z2454,(R Z6839 u68 68),Z2454,Z2454⟩,(R u127 Z3258 127),Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1392,(R Z5655 u96 96),Z1392,Z1392⟩,⟨(R Z2478 u40 40),(R Z6845 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3264⟩,⟨⟨Z459,(R Z4866 u72 72),Z459,Z459⟩,⟨(R Z1627 u24 24),(R (R Z5838 u42 42) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2659,Z7107,Z2659,Z2659⟩,Z3613⟩,⟨⟨Z694,Z5019,Z694,Z694⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6132,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2952 113),Z7353,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3863⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5432 u87 87) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2259,Z6692,Z2259,Z2259⟩,⟨(R u63 Z3127 63),Z7767,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4166⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4716,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5709 u96 96),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 Z2530 113),(R Z6881 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3320⟩,⟨⟨(R u79 Z555 79),(R (R Z4902 u72 72) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5855,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 Z2707 49),(R Z7216 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3665⟩,⟨⟨Z723,Z5049,Z723,Z723⟩,⟨Z1977,(R Z6196 u82 82),Z1977,Z1977⟩,⟨(R Z3012 u106 106),Z7633,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2291 u106 106),(R Z6737 u68 68),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3184,Z4424⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4756 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1491,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2547 49),Z6961,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3465⟩,⟨⟨Z595,(R Z4960 u87 87),Z595,Z595⟩,⟨Z1822,(R (R Z5964 u68 68) u82 82),Z1822,Z1822⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7242 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3742⟩,⟨⟨(R u79 Z750 79),Z5125,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2122,Z6456,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z7678,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z1280,Z5588,Z1280,Z1280⟩,⟨Z2348,(R (R Z6762 u68 68) u82 82),Z2348,Z2348⟩,Z3217,Z4474⟩⟩,⟨⟨⟨(R u79 Z344 79),(R Z4837 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1533 90),(R (R Z5773 u42 42) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2598 49),Z7006,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3542⟩,⟨⟨(R u79 Z647 79),Z4997,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1858,(R Z6035 u82 82),Z1858,Z1858⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7263 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3811⟩,⟨⟨(R u15 Z768 15),Z5153,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2219,Z6584,Z2219,Z2219⟩,⟨Z3107,Z7737,Z3107,Z3107⟩,Z4108⟩,⟨⟨(R u90 (R Z1340 u82 82) 90),(R Z5629 u120 120),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u102 Z2394 102),(R Z6818 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 Z3247 63),(R Z4546 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4672 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1401,(R Z5661 u96 96),Z1401,Z1401⟩,⟨(R u104 Z2495 104),(R Z6852 u68 68),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u90 Z497 90),(R Z4881 u72 72),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1631 u24 24),(R (R Z5842 u42 42) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2672 u20 20),Z7128,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3617⟩,⟨⟨Z704,Z5032,Z704,Z704⟩,⟨(R u102 Z1958 102),Z6152,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2958 113),Z7449,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3874⟩,⟨⟨Z1023,(R Z5439 u87 87),Z1023,Z1023⟩,⟨Z2273,(R (R Z6714 u68 68) u82 82),Z2273,Z2273⟩,⟨(R u63 Z3140 63),Z7789,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4724 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1447,(R (R Z5714 u96 96) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6890,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3392⟩,⟨⟨Z565,(R Z4910 u96 96),Z565,Z565⟩,⟨Z1799,Z5864,Z1799,Z1799⟩,⟨(R u113 Z2732 113),(R Z7222 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3683⟩,⟨⟨(R u15 Z732 15),Z5053,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2009 104),(R Z6204 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),Z7638,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z1151 u24 24),(R Z5486 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2303,(R Z6744 u68 68),Z2303,Z2303⟩,Z3195,(R (R Z4444 u42 42) u106 106)⟩⟩,⟨⟨⟨Z244,(R Z4764 u72 72),Z244,Z244⟩,⟨Z1495,(R Z5743 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2551 49),Z6979,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3493⟩,⟨⟨(R Z612 u68 68),(R Z4980 u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1832,(R Z5991 u68 68),Z1832,Z1832⟩,⟨(R u86 Z2788 86),(R Z7246 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3759⟩,⟨⟨(R u79 Z755 79),(R Z5135 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2133 u106 106),Z6484,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3086,Z7693,Z3086,Z3086⟩,(R Z4064 u87 87)⟩,⟨⟨(R u90 Z1318 90),(R Z5600 u96 96),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2364,(R Z6782 u68 68),Z2364,Z2364⟩,Z3225,Z4500⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R Z4845 u72 72),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5786 u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2622 113),Z7031,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3572⟩,⟨⟨(R u79 Z658 79),(R Z5002 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6071,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7278 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3826⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5168,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2236,Z6612,Z2236,Z2236⟩,⟨Z3112,Z7743,Z3112,Z3112⟩,Z4116⟩,⟨⟨Z1349,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6826 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3251 127),Z4574⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R Z4682 u120 120),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5671,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2509 49),(R Z6859 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5846 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2683 84),Z7148,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3635⟩,⟨⟨Z714,(R (R Z5037 u42 42) u106 106),Z714,Z714⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6168,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7568,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3881⟩,⟨⟨(R u86 Z1058 86),(R (R (R Z5447 u42 42) u87 87) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2277,(R Z6722 u68 68),Z2277,Z2277⟩,⟨(R u127 Z3154 127),Z7843,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4340 u87 87)⟩⟩,⟨⟨⟨(R u2 Z154 2),(R (R Z4736 u72 72) u87 87),(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1464,(R Z5728 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2538 113),(R Z6907 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3434⟩,⟨⟨Z581,Z4917,Z581,Z581⟩,⟨Z1812,(R Z5872 u120 120),Z1812,Z1812⟩,⟨(R u113 Z2744 113),(R Z7232 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩,⟨⟨(R u15 Z741 15),(R (R Z5091 u87 87) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6220 u82 82),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3045 127),Z7643,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4012 u72 72)⟩,⟨⟨(R (R (R Z1259 u9 9) u17 17) u26 26),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R (R (R Z1259 u9 9) u17 17) u26 26),(R (R (R Z1259 u9 9) u17 17) u26 26)⟩,⟨Z2328,(R (R Z6753 u68 68) u82 82),Z2328,Z2328⟩,Z3200,Z4454⟩⟩,⟨⟨⟨(R u102 Z282 102),(R (R Z4811 u72 72) u87 87),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1500,(R (R Z5750 u96 96) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2572 113),Z6987,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3505⟩,⟨⟨(R Z616 u68 68),Z4985,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R Z1844 u40 40),(R Z5999 u68 68),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7252 u82 82),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3763⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2191,Z6548,Z2191,Z2191⟩,⟨Z3093,Z7702,Z3093,Z3093⟩,(R Z4078 u96 96)⟩,⟨⟨(R u90 Z1326 90),(R (R Z5605 u96 96) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2377,(R Z6789 u68 68),Z2377,Z2377⟩,Z3229,Z4510⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z4851 u72 72) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5820 u42 42) u106 106) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z7042 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3582⟩,⟨⟨Z671,(R Z5008 u96 96),Z671,Z671⟩,⟨(R u102 Z1899 102),Z6087,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2921 49),(R Z7286 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩,⟨⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R Z5175 u42 42) u106 106) u120 120),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,⟨Z3117,Z7759,Z3117,Z3117⟩,Z4138⟩,⟨⟨Z1361,Z5645,Z1361,Z1361⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6835 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3255 127),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4704,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u90 Z1424 90),(R (R Z5692 u42 42) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2525 113),(R Z6875 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z4898 u72 72) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R (R Z5850 u42 42) u106 106) u120 120),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u84 Z2693 84),(R Z7191 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3649⟩,⟨⟨Z719,(R (R Z5041 u42 42) u106 106),Z719,Z719⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6188 u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3002,Z7592,Z3002,Z3002⟩,Z3885⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5460 u87 87) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2287,(R Z6728 u68 68),Z2287,Z2287⟩,(R u127 Z3165 127),(R Z4352 u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1473,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1473,Z1473⟩,⟨(R u49 Z2543 49),(R Z6913 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3460⟩,⟨⟨Z588,(R Z4953 u87 87),Z588,Z588⟩,⟨Z1817,(R Z5956 u68 68),Z1817,Z1817⟩,⟨Z2755,(R Z7236 u82 82),Z2755,Z2755⟩,Z3719⟩,⟨⟨(R u79 Z746 79),(R Z5116 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z6231 u82 82),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u127 Z3056 127),Z7649,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4026 u72 72)⟩,⟨⟨(R u90 Z1264 90),(R Z5497 u87 87),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2343,(R (R Z6758 u68 68) u82 82),Z2343,Z2343⟩,Z3210,Z4462⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4832 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1516,(R (R Z5769 u42 42) u106 106),Z1516,Z1516⟩,⟨Z2594,Z6996,Z2594,Z2594⟩,Z3524⟩,⟨⟨(R u15 Z622 15),Z4990,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z1850 104),(R Z6016 u68 68),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2815 63),(R Z7256 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨(R u15 Z764 15),(R Z5146 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2203,Z6560,Z2203,Z2203⟩,⟨Z3097,Z7726,Z3097,Z3097⟩,Z4098⟩,⟨⟨(R u90 (R Z1335 u82 82) 90),Z5613,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2384,(R Z6809 u68 68),Z2384,Z2384⟩,(R u63 Z3237 63),(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z4858 u72 72) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5828,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R Z7048 u82 82),Z2645,Z2645⟩,Z3593⟩,⟨⟨Z689,Z5013,Z689,Z689⟩,⟨(R u102 Z1906 102),Z6095,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2940 113),(R Z7290 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3854⟩,⟨⟨(R u84 Z951 84),Z5189,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2249,Z6676,Z2249,Z2249⟩,⟨Z3121,Z7763,Z3121,Z3121⟩,Z4150⟩,⟨⟨Z1382,(R Z5650 u120 120),Z1382,Z1382⟩,⟨Z2466,(R Z6840 u68 68),Z2466,Z2466⟩,(R u127 Z3259 127),(R (R Z4652 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1393,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1393,Z1393⟩,⟨(R Z2479 u40 40),(R Z6846 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3265 63)⟩,⟨⟨Z486,(R Z4867 u72 72),Z486,Z486⟩,⟨(R Z1628 u24 24),(R (R Z5839 u42 42) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2664,Z7108,Z2664,Z2664⟩,Z3614⟩,⟨⟨Z695,Z5020,Z695,Z695⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6136,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2953 113),Z7424,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5435 u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2260,Z6704,Z2260,Z2260⟩,⟨(R u63 Z3128 63),Z7768,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4174⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2531 113),(R Z6882 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324⟩,⟨⟨(R u79 Z556 79),(R Z4903 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z5857 u120 120),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u49 Z2719 49),(R Z7217 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3666⟩,⟨⟨(R u15 Z727 15),Z5050,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2001 u40 40),(R Z6199 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3018,Z7634,Z3018,Z3018⟩,(R (R Z3992 u72 72) u87 87)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z5469 u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2292 u106 106),(R Z6738 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3185,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4757 u72 72) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1492,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1492,Z1492⟩,⟨(R u49 Z2548 49),Z6971,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3488⟩,⟨⟨Z603,(R Z4962 u87 87),Z603,Z603⟩,⟨Z1826,(R Z5968 u68 68),Z1826,Z1826⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7243 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3746⟩,⟨⟨(R u79 Z751 79),Z5128,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2125,Z6464,Z2125,Z2125⟩,⟨Z3068,Z7688,Z3068,Z3068⟩,(R Z4042 u72 72)⟩,⟨⟨Z1287,Z5592,Z1287,Z1287⟩,⟨Z2351,(R (R Z6763 u68 68) u82 82),Z2351,Z2351⟩,Z3220,(R (R Z4486 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4838 u72 72) u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u86 Z1534 86),Z5779,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2609 49),Z7028,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3555⟩,⟨⟨(R u79 Z648 79),(R Z4999 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1861 104),(R Z6036 u82 82),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2870,(R Z7264 u82 82),Z2870,Z2870⟩,Z3813⟩,⟨⟨(R u79 Z785 79),Z5155,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2223,Z6592,Z2223,Z2223⟩,⟨Z3108,Z7738,Z3108,Z3108⟩,(R Z4110 u120 120)⟩,⟨⟨Z1341,Z5630,Z1341,Z1341⟩,⟨(R Z2397 u106 106),(R Z6819 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3248 127),(R Z4548 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4674,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1404,(R (R Z5665 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u104 Z2497 104),(R Z6853 u68 68),(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R (R (R Z4883 u42 42) u72 72) u106 106),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5843 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u20 20),Z7132,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3618⟩,⟨⟨Z708,(R Z5033 u120 120),Z708,Z708⟩,⟨(R u102 Z1959 102),Z6156,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2961,Z7450,Z2961,Z2961⟩,Z3875⟩,⟨⟨(R (R (R Z1046 u5 5) u17 17) u22 22),(R (R Z5440 u87 87) u120 120),(R (R (R Z1046 u5 5) u17 17) u22 22),(R (R (R Z1046 u5 5) u17 17) u22 22)⟩,⟨Z2274,(R Z6719 u68 68),Z2274,Z2274⟩,⟨(R u127 Z3151 127),Z7791,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4726 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1452,(R Z5715 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z6891,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3395⟩,⟨⟨Z574,Z4911,Z574,Z574⟩,⟨Z1800,(R Z5867 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2738 113),(R Z7227 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩,⟨⟨(R u15 Z734 15),(R Z5054 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z2010 104),(R Z6212 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3030 63),Z7640,(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4004 u72 72)⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5488 u42 42) u87 87) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2304,(R Z6746 u68 68),Z2304,Z2304⟩,Z3196,Z4446⟩⟩,⟨⟨⟨Z247,(R (R Z4765 u72 72) u120 120),Z247,Z247⟩,⟨Z1496,(R (R Z5747 u96 96) u120 120),Z1496,Z1496⟩,⟨(R u113 Z2568 113),Z6981,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3496⟩,⟨⟨(R Z613 u68 68),Z4981,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1833,(R Z5992 u68 68),Z1833,Z1833⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7247 u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3760⟩,⟨⟨(R u79 Z757 79),Z5136,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2134 u106 106),Z6524,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3087,Z7694,Z3087,Z3087⟩,Z4070⟩,⟨⟨(R u90 Z1320 90),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6783 u68 68),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3226,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4846 u72 72) u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5788,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2623 113),Z7035,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3575⟩,⟨⟨(R u79 Z659 79),(R Z5004 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u38 38),Z6072,(R (R (R Z1893 u5 5) u33 33) u38 38),(R (R (R Z1893 u5 5) u33 33) u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7283 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3828⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5172 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2237,Z6615,Z2237,Z2237⟩,⟨Z3113,Z7744,Z3113,Z3113⟩,Z4118⟩,⟨⟨Z1355,(R (R Z5636 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6829 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3252 127),(R Z4578 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4686,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5689 u42 42) u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2510 49),(R Z6869 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,(R (R (R Z5847 u42 42) u106 106) u120 120),Z1712,Z1712⟩,⟨Z2687,Z7165,Z2687,Z2687⟩,Z3642⟩,⟨⟨Z715,(R (R Z5038 u42 42) u106 106),Z715,Z715⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6172 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2992,Z7573,Z2992,Z2992⟩,Z3882⟩,⟨⟨(R u86 Z1059 86),(R (R Z5454 u87 87) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2278,(R Z6723 u68 68),Z2278,Z2278⟩,⟨(R u127 Z3162 127),Z7852,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z4342 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u2 Z156 2),(R Z4738 u72 72),(R u2 Z156 2),(R u2 Z156 2)⟩,⟨Z1465,(R (R Z5729 u96 96) u120 120),Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R Z6908 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3437⟩,⟨⟨Z585,(R Z4918 u120 120),Z585,Z585⟩,⟨Z1813,Z5918,Z1813,Z1813⟩,⟨(R u113 Z2745 113),(R Z7233 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩,⟨⟨(R u79 Z742 79),(R Z5092 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6224 u82 82),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z3049 127),Z7646,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4018 u72 72)⟩,⟨⟨(R (R (R Z1260 u9 9) u17 17) u26 26),(R (R (R Z5492 u42 42) u87 87) u106 106),(R (R (R Z1260 u9 9) u17 17) u26 26),(R (R (R Z1260 u9 9) u17 17) u26 26)⟩,⟨Z2338,(R (R Z6754 u68 68) u82 82),Z2338,Z2338⟩,Z3201,Z4456⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4827 u72 72) u96 96),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1503,(R (R Z5751 u96 96) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2573 113),Z6989,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3506⟩,⟨⟨(R Z617 u68 68),Z4987,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u104 Z1845 104),(R Z6000 u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7253 u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3764⟩,⟨⟨(R u15 Z761 15),(R Z5142 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2192,Z6552,Z2192,Z2192⟩,⟨Z3094,Z7704,Z3094,Z3094⟩,(R Z4080 u96 96)⟩,⟨⟨(R u90 Z1327 90),(R Z5606 u96 96),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2378,(R Z6790 u68 68),Z2378,Z2378⟩,(R u63 Z3232 63),(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5821 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z7043 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3585⟩,⟨⟨Z679,(R (R Z5009 u96 96) u120 120),Z679,Z679⟩,⟨(R u102 Z1900 102),Z6088,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2927 49),(R Z7287 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3832⟩,⟨⟨Z917,(R (R Z5176 u42 42) u106 106),Z917,Z917⟩,⟨Z2242,Z6656,Z2242,Z2242⟩,⟨Z3118,Z7760,Z3118,Z3118⟩,Z4140⟩,⟨⟨Z1364,(R Z5647 u120 120),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6836 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3256 127),(R Z4638 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z4710 u120 120),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u84 Z1428 84),Z5704,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2526 113),(R Z6876 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z545 79),(R Z4899 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1765,(R (R (R Z5851 u42 42) u106 106) u120 120),Z1765,Z1765⟩,⟨(R Z2694 u120 120),(R Z7192 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3658⟩,⟨⟨Z720,(R Z5044 u120 120),Z720,Z720⟩,⟨(R u102 Z1967 102),(R Z6192 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u90 Z3004 90),Z7593,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3886⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2288,(R Z6729 u68 68),Z2288,Z2288⟩,(R u127 Z3166 127),(R Z4356 u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4747 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1479,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1479,Z1479⟩,⟨(R u49 Z2544 49),(R Z6914 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3462⟩,⟨⟨Z589,(R (R Z4955 u87 87) u96 96),Z589,Z589⟩,⟨Z1818,(R Z5960 u68 68),Z1818,Z1818⟩,⟨Z2764,(R Z7237 u82 82),Z2764,Z2764⟩,Z3721⟩,⟨⟨(R u79 Z747 79),Z5117,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2083,(R Z6232 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z7650,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u90 Z1265 90),(R Z5504 u87 87),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2344,(R (R Z6759 u68 68) u82 82),Z2344,Z2344⟩,Z3214,Z4464⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4834 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5770 u42 42) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),Z6997,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3536⟩,⟨⟨(R u15 Z634 15),(R Z4991 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1852,(R Z6020 u68 68),Z1852,Z1852⟩,⟨(R u63 Z2826 63),(R Z7260 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩,⟨⟨(R u15 Z765 15),(R Z5147 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2214,Z6563,Z2214,Z2214⟩,⟨Z3099,Z7727,Z3099,Z3099⟩,Z4100⟩,⟨⟨(R u90 (R Z1336 u82 82) 90),Z5615,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u102 Z2388 102),(R Z6813 u68 68),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u63 Z3238 63),(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z4860 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5832 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R Z7050 u82 82),Z2647,Z2647⟩,Z3594⟩,⟨⟨Z690,(R (R Z5014 u42 42) u106 106),Z690,Z690⟩,⟨(R u102 Z1907 102),Z6099,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2943 113),(R Z7291 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3860⟩,⟨⟨(R u84 Z952 84),(R Z5190 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2250,Z6680,Z2250,Z2250⟩,⟨Z3122,Z7764,Z3122,Z3122⟩,Z4158⟩,⟨⟨Z1388,(R Z5651 u120 120),Z1388,Z1388⟩,⟨(R Z2475 u40 40),(R Z6842 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u127 Z3260 127),(R (R Z4654 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26040 ok26040)
