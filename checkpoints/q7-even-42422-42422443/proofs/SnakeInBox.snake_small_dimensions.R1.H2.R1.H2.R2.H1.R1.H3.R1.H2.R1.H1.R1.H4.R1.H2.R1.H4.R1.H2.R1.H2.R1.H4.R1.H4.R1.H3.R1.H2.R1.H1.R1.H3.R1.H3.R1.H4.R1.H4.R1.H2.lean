import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s33100 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1056889) (lf 8707908146763358076998) (lf 155653)) (node (lf 270363) (lf 7822203192758487072784) (lf 270363) (lf 270363)) (node (lf 7010609527555859234970) (lf 1062954524547579912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 7453313345080875483148) (lf 7047274567) (lf 7047274567))) (node (node (lf 6198790635083801870468) (lf 3309863) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 8043744270026546003992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 945860936248999974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 8560117993903508357140) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 82209907356971112272592904) (lf 3539287) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538124849165) (lf 819750793317302316) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361361107) (lf 6936606350433440595976) (lf 133605361361107) (lf 133605361361107)) (node (lf 9224480056519836713138) (lf 8117396144929766834212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026202252887867526) (lf 89620667007004) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416491669) (lf 9150539919346505515054) (lf 12416491669) (lf 12416491669)) (node (lf 68725718556749) (lf 8117459179931387346952) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599027) (lf 8707755008982864412714) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 872488965) (lf 3318163) (lf 9003074068540780544074) (lf 872488965)) (node (lf 1564823) (lf 1134986279256686608) (lf 1564823) (lf 1564823)) (node (lf 16980091067) (lf 936825694683004940) (lf 16980091067) (lf 16980091067)) (node (lf 8121032807) (lf 7674737324360576057356) (lf 8121032807) (lf 8121032807))) (node (node (lf 10403029131) (lf 3424567) (lf 10403029131) (lf 10403029131)) (node (lf 57728185999397) (lf 954848888547016732) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285802504204) (lf 936853738202202168) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16175194343) (lf 9002902902068126203924) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3309923) (lf 3422724115) (lf 3422724115)) (node (lf 1071961176664227982) (lf 1116992771199516716) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804051) (lf 7674512142180183867400) (lf 14832804051) (lf 14832804051)) (node (lf 139104664461525) (lf 7674755351953225105444) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715631349897) (lf 837765199141748782) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107957927) (lf 963883575726948428) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 9002956938666584981512) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 8707709980683172020280) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1006706695) (lf 3522833) (lf 9003074072938827055186) (lf 1006706695)) (node (lf 319523) (lf 8855139800492854706200) (lf 319523) (lf 319523)) (node (lf 1867908) (lf 909808494965243924) (lf 1867908) (lf 1867908)) (node (lf 1080992019110461608) (lf 8560235083095773691916) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81000834017446539126980612) (lf 3375433) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828755251310133384) (lf 9150422815860589019164) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405532717199) (lf 936859779543466058) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991999184976) (lf 8560280123490093989908) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 15944596496403) (lf 3309941) (lf 15944596496403) (lf 15944596496403)) (node (lf 925741) (lf 963883575726948396) (lf 925741) (lf 925741)) (node (lf 14430036119) (lf 8560027915313891016712) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 8707854084876131860516) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111123) (lf 8855121781696298680336) (lf 14698111123) (lf 14698111123)) (node (lf 8120639543) (lf 9298122896727891165262) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 8559955859918876213260) (lf 942187) (lf 942187)) (node (lf 139104664527037) (lf 8707854095871248138296) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7305658333200028598407) (lf 3522845) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 1116976278525018136) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 909817291058266148) (lf 7047094343) (lf 7047094343)) (node (lf 16846250187) (lf 8117306064141126238228) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3490127) (lf 9731956875) (lf 9731956875)) (node (lf 1053944578863022218) (lf 963862685005742120) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174948559) (lf 1062964968028889170) (lf 16174948559) (lf 16174948559)) (node (lf 8255348851) (lf 7674611236765148987428) (lf 8255348851) (lf 8255348851))) (node (node (lf 7822122132367603810436) (lf 3539325) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308920467) (lf 1135043453861691436) (lf 16308920467) (lf 16308920467)) (node (lf 121510733439179) (lf 6936804508817045258248) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130745) (lf 8117504232420335550502) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663780156267462668) (lf 9150341744470226436112) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 860277697908342792) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 7674593209172499939340) (lf 7047258149) (lf 7047258149)) (node (lf 2105595) (lf 9002956967253887303740) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105597) (lf 8117504252211544850506) (lf 77978150488493595035746308)) (node (lf 221199) (lf 9150368766067990708240) (lf 221199) (lf 221199)) (node (lf 9224227823600260169882) (lf 860268902083624972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 8560117989505461846028) (lf 16040927463) (lf 16040927463))) (node (node (lf 756688309946753158) (lf 3309867) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 2751782949) (lf 9150666008041444212760) (lf 2751782949) (lf 2751782949)) (node (lf 128656686538890) (lf 1098983323579875366) (lf 128656686538890) (lf 128656686538890)) (node (lf 131957302051044) (lf 7453331363877431509012) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 88520417976457) (lf 3178845) (lf 88520417976457) (lf 88520417976457)) (node (lf 1433647) (lf 954858784151683116) (lf 1433647) (lf 1433647)) (node (lf 1089988771796639890) (lf 7748263089678137262088) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13724936103172250681428) (lf 7305757420083579682852) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 31337759285257) (lf 92369915838504) (lf 31337759285257) (lf 31337759285257)) (node (lf 16443023509) (lf 9150548926545760272430) (lf 16443023509) (lf 16443023509)) (node (lf 12839492372788973043788) (lf 8117477194329896861704) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16846315739) (lf 8560280135584721895466) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483134469) (lf 3457287) (lf 9002956978249003581520) (lf 2483134469)) (node (lf 2214830105) (lf 9298086833846011674640) (lf 2214830105) (lf 2214830105)) (node (lf 1564859) (lf 1044940126306500620) (lf 1564859) (lf 1564859)) (node (lf 66528037642281) (lf 9002902897670079692812) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3391803) (lf 11476885643) (lf 11476885643)) (node (lf 7046766601) (lf 1116978477548273692) (lf 7046766601) (lf 7046766601)) (node (lf 100948774286038799349235726) (lf 909835982755938374) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 8560199058696801173524) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3178861) (lf 5570453523) (lf 5570453523)) (node (lf 3154485265) (lf 954865381221548076) (lf 3154485265) (lf 3154485265)) (node (lf 16443482325) (lf 8707529810309797806088) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 8707773020082839044132) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 1135002774548742190) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669479) (lf 1080980466318344268) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 8707908112678497615880) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 9002902921859335503928) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764852231) (lf 3293461) (lf 9003074085033454960744) (lf 4764852231)) (node (lf 1368227) (lf 6715371531134182948888) (lf 1368227) (lf 1368227)) (node (lf 5839118407) (lf 990873288258060308) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 8707854071681992327180) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3490121) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936279962468488) (lf 1080949679992700956) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1071971074416623758) (lf 1044946171204460618) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141303419347177) (lf 9003056024455457079316) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182981044251920580612) (lf 3424633) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7583637521) (lf 1135020364117164076) (lf 7583637521) (lf 7583637521)) (node (lf 16711868629) (lf 8117315064743311228936) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 9003074047650059616292) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 6420169578360718196752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639513) (lf 8855401042256591503444) (lf 8120639513) (lf 8120639513)) (node (lf 1990885) (lf 6272631652368769122316) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 9003074058645175894072) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1677795335) (lf 3490079) (lf 1677795335) (lf 1677795335)) (node (lf 88859811120685952419553314) (lf 8855220865286147522584) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 180326886932550) (lf 990882084351082532) (lf 180326886932550) (lf 180326886932550)) (node (lf 68726792478797) (lf 6789149498030877360148) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222795) (lf 3293521) (lf 11745222795) (lf 11745222795)) (node (lf 3020251149) (lf 1134999473395957800) (lf 3020251149) (lf 3020251149)) (node (lf 131955422773392) (lf 1062970471157170268) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896947) (lf 8707628904894762926116) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838675991) (lf 3441023) (lf 5838675991) (lf 5838675991)) (node (lf 12685090995) (lf 954858784151928878) (lf 12685090995) (lf 12685090995)) (node (lf 138003407790235) (lf 8117396129536604045320) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114409) (lf 8707854085975643488294) (lf 16712114409) (lf 16712114409))) (node (node (lf 121506572230797) (lf 837748699420786704) (lf 121506572230797) (lf 121506572230797)) (node (lf 67624059232299) (lf 860285394489851912) (lf 67624059232299) (lf 67624059232299)) (node (lf 15906709733) (lf 9002758782482003574796) (lf 15906709733) (lf 15906709733)) (node (lf 2056439) (lf 8707908141265799938108) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 8560235117180634153034) (lf 1335429)) (node (lf 1319067) (lf 8855256889685120040976) (lf 1319067) (lf 1319067)) (node (lf 8389107771) (lf 860278797688422412) (lf 8389107771) (lf 8389107771)) (node (lf 16040911047) (lf 7453331359479384997900) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812045835) (lf 3211569) (lf 1812045835) (lf 1812045835)) (node (lf 3825541159) (lf 756690504405811228) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921869) (lf 945849386612178986) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 8560136008302017871892) (lf 1957999) (lf 1957999))) (node (node (lf 720655664502898824) (lf 3293533) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11142328842320922066958) (lf 1135002771930857516) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327672045651) (lf 9002641686692668473352) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 8560136017098110894116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345582600) (lf 100066497314860) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1098981675118133396) (lf 9298239972726016966702) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 12839492372788570325020) (lf 7748569334452799012872) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 16846119099) (lf 9003056036550084984874) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 8707908152260916215888) (lf 11074084997)) (node (lf 270353) (lf 8855401004873196158992) (lf 270353) (lf 270353)) (node (lf 1056829) (lf 1098983321835044876) (lf 1056829) (lf 1056829)) (node (lf 136905372803303) (lf 8707773006888699510796) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143932939) (lf 3375425) (lf 42333143932939) (lf 42333143932939)) (node (lf 128104447402149) (lf 7600842270470639566876) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858300615) (lf 990900782491205702) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 8117504222524730900500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 3342701) (lf 14161191059) (lf 14161191059)) (node (lf 7583686697) (lf 1135009369000722476) (lf 7583686697) (lf 7583686697)) (node (lf 14832803989) (lf 6567779555349635563528) (lf 14832803989) (lf 14832803989)) (node (lf 7986798679) (lf 8560226089090658467876) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959660571) (lf 5756068777307456864272) (lf 3959660571) (lf 3959660571)) (node (lf 7010591510958326464662) (lf 1080981565829988428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248788689) (lf 6567707499954620760076) (lf 17248788689) (lf 17248788689)) (node (lf 139105067180253) (lf 9002920936257845018680) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 10134560903) (lf 10134560903)) (node (lf 10773096719422698307588) (lf 819738698689380376) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5839052807) (lf 1098983322371915796) (lf 5839052807) (lf 5839052807)) (node (lf 7315742763) (lf 9003074034455920082956) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771571798154) (lf 3260747) (lf 85771571798154) (lf 85771571798154)) (node (lf 90068884478223274941366282) (lf 9298122869240100470812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434573) (lf 945870277333106768) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014928) (lf 7748380198661611896868) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10537312403) (lf 3539321) (lf 10537312403) (lf 10537312403)) (node (lf 11289668611578869858322) (lf 981902372551442476) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2040021) (lf 7674611221371986198536) (lf 2040021) (lf 2040021)) (node (lf 13872528070710259515448) (lf 8707691956389057855526) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143888187405) (lf 8855139796094808195088) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107875993) (lf 9298239994716249522262) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892515) (lf 7453223273088327909388) (lf 1892515) (lf 1892515)) (node (lf 9445872510601273245884) (lf 8707773033276978577468) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196615) (lf 9150404799263056248856) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 1062939679261450276) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 9002776801278559600660) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892968591) (lf 3277139) (lf 13892968591) (lf 13892968591)) (node (lf 59926403964965) (lf 8855256902879259574312) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 1062977062656868447) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 8117369123332002562084) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893319) (lf 79167790276624) (lf 10268893319) (lf 10268893319)) (node (lf 12685041829) (lf 1135002771931103278) (lf 12685041829) (lf 12685041829)) (node (lf 1126020867820175514) (lf 7453331357280361742344) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16712016057) (lf 7674674290458467172394) (lf 16712016057) (lf 16712016057))) (node (node (lf 121506572181645) (lf 963849490866208784) (lf 121506572181645) (lf 121506572181645)) (node (lf 11585104750433446215706) (lf 909801897895477256) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16443613413) (lf 7674611223571009454092) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 7748569368537659473990) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1335435) (lf 3227907) (lf 8707854105766852788298) (lf 1335435)) (node (lf 1269911) (lf 963849490866470928) (lf 1269911) (lf 1269911)) (node (lf 8389107741) (lf 891817738975625228) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 8560136003903971360780) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033287691) (lf 3227955) (lf 5033287691) (lf 5033287691)) (node (lf 57727112241161) (lf 819740897712635932) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625501773) (lf 891817741525762098) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449927759) (lf 7674737328758622568468) (lf 7449927759) (lf 7449927759))) (node (node (lf 936836693155233928) (lf 3162467) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 131403384938639) (lf 954863182198259756) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 6789068426640514777096) (lf 14832804051) (lf 14832804051)) (node (lf 16443662549) (lf 8117459195324550135844) (lf 16443662549) (lf 16443662549))) (node (node (lf 12416393367) (lf 131952334995500) (lf 12416393367) (lf 12416393367)) (node (lf 11437233557518980268054) (lf 9150539923744552026166) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 139103053766869) (lf 9002947931467330224136) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732084797) (lf 8707809056576439468082) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1155205) (lf 3375377) (lf 8707854110164899299410) (lf 1155205)) (node (lf 10805780625) (lf 9150666003643397701648) (lf 10805780625) (lf 10805780625)) (node (lf 680003) (lf 765693306889125908) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 8560226075896518934540) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42334217707533) (lf 3506497) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716168319113) (lf 9150368772665060474908) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858267791) (lf 1062958376529264710) (lf 114912858267791) (lf 114912858267791)) (node (lf 8657969261) (lf 8117513229723985657876) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (node (lf 368681) (lf 131948912148524) (lf 368681) (lf 368681)) (node (lf 12618104422856248573974) (lf 7453223270889304653832) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 8560235096289913225252) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361547) (lf 6715299469142098378768) (lf 10537361547) (lf 10537361547)) (node (lf 9076653868811560468630) (lf 1117024657037197388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 7453151215494289850380) (lf 876645) (lf 876645)) (node (lf 141304224653533) (lf 9002947957855609290808) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 13355835527) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 954846689523761176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117661570228358) (lf 828752497765449764) (lf 117661570228358) (lf 117661570228358)) (node (lf 15906726091) (lf 7305649324896429572116) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973579) (lf 3490125) (lf 1140973579) (lf 1140973579)) (node (lf 129204361715851) (lf 837761893560320040) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583965261) (lf 1098992666073096272) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731804368) (lf 9002758795676143108132) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14295441557) (lf 3391869) (lf 14295441557) (lf 14295441557)) (node (lf 12282388627) (lf 1080983764853276716) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 9002776794681489833992) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 7674737338654227218470) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569877) (lf 756683907336044560) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622825) (lf 860264503768612872) (lf 16711622825) (lf 16711622825)) (node (lf 1089999768121016482) (lf 8560027917512914272268) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 1007727) (lf 8707800054874742849596) (lf 1007727) (lf 1007727)))) (node (node (node (lf 84122371432581) (lf 3162407) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617059360903) (lf 1080947480969445400) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385855918146) (lf 860288695038050342) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016382146554406048989228) (lf 7453313349478921994260) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140957193) (lf 3408215) (lf 1140957193) (lf 1140957193)) (node (lf 7315234853) (lf 8855401018067335692328) (lf 7315234853) (lf 7315234853)) (node (lf 102158438020456222074355730) (lf 5460866824533992112136) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 7305739405685070168100) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 963859940119330832) (lf 14429642899) (lf 14429642899)) (node (lf 16443138197) (lf 9150512897748741242926) (lf 16443138197) (lf 16443138197)) (node (lf 51133398294557) (lf 8707709954294892953608) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 8560136020396645777450) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615939732) (lf 1134986279256424464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001394393259) (lf 990896930509520904) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443547813) (lf 7748434228663000907788) (lf 16443547813) (lf 16443547813)) (node (lf 8658067577) (lf 8560235114981610897478) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 286725) (lf 1056881) (lf 9003056051943247773766) (lf 286725)) (node (lf 270359) (lf 7895990169053459496976) (lf 270359) (lf 270359)) (node (lf 9224227824150620029098) (lf 1062924286098661384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 7674674273965792755724) (lf 7047274535) (lf 7047274535))) (node (node (lf 684626317392527492) (lf 3162411) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322021408760414342) (lf 8855401009271242670104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 990896932522786854) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 8707691946493453205524) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79724190736521) (lf 3359067) (lf 79724190736521) (lf 79724190736521)) (node (lf 59927477723173) (lf 837765192095219756) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410819158163) (lf 7305541231908302716936) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 85766403620892) (lf 1253401) (lf 1253401)) (node (lf 16443187365) (lf 9298113871936450363438) (lf 16443187365) (lf 16443187365)) (node (lf 51132995575837) (lf 8707754990291166740488) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599019) (lf 8560199070791429079082) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 8117513262709334491216) (lf 1409359877)) (node (lf 1564815) (lf 7896134284241535614992) (lf 1564815) (lf 1564815)) (node (lf 139100906021021) (lf 945860934504169484) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500754985) (lf 8117459182130410602508) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476770955) (lf 3506487) (lf 11476770955) (lf 11476770955)) (node (lf 57727112224777) (lf 963856087935975452) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 936852082962071612) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 7674755343157132083220) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3342691) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 1135007169977434156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206611) (lf 7748299118475156291592) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549861) (lf 7748542328248197529636) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780617) (lf 954858789453594670) (lf 10805780617) (lf 10805780617)) (node (lf 101717107957911) (lf 981897974504865868) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135028616763703452) (lf 8560280116893024223240) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329366077) (lf 8117459206319666413624) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 8707908158857985982556) (lf 2617319431)) (node (lf 352291) (lf 9150287705672744402968) (lf 352291) (lf 352291)) (node (lf 15302557828) (lf 936853735786283028) (lf 15302557828) (lf 15302557828)) (node (lf 1117020816129425576) (lf 8707809035685718540300) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81000834017453136196747268) (lf 3408201) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1044936279962468516) (lf 9297996768450533867548) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071971074416656582) (lf 945866978798223434) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192107241) (lf 8707854076080038838292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190542357) (lf 3342709) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583670289) (lf 981897974504865836) (lf 7583670289) (lf 7583670289)) (node (lf 16577650839) (lf 8707601867903835865096) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 9003001990056021557284) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 9150269686876188377104) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136281) (lf 9150666037728258162766) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 8707529812508821061644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664395965) (lf 9003002001051137835064) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1122313) (lf 3359007) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 1134990677302935576) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436399625) (lf 936838888822538276) (lf 5436399625) (lf 5436399625)) (node (lf 16846250155) (lf 8560027921910960783380) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3539279) (lf 9731956871) (lf 9731956871)) (node (lf 8633913991695749628042) (lf 981877083783659560) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448465) (lf 1098993765584724050) (lf 14027448465) (lf 14027448465)) (node (lf 7852679251) (lf 7748398213060121411620) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 102816619585683) (lf 7822239238048180518958) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139083) (lf 7453313342881852227592) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 8560226090190170095654) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736230924) (lf 9297915697060171284496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064487979) (lf 738665112055087112) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 8117315066942334484492) (lf 7852630117) (lf 7852630117)) (node (lf 2105591) (lf 8560280145480326545468) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1106053) (lf 17249018097) (lf 8560226109981379395658) (lf 1106053)) (node (lf 188431) (lf 9297942718657935556624) (lf 188431) (lf 188431)) (node (lf 1548349) (lf 666609717040283660) (lf 1548349) (lf 1548349)) (node (lf 16577798375) (lf 8707691942095406694412) (lf 16577798375) (lf 16577798375))) (node (node (lf 756688309946753156) (lf 3326251) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31338833174565) (lf 9298239960631389061144) (lf 31338833174565) (lf 31338833174565)) (node (lf 128657491845258) (lf 891817740988891178) (lf 128657491845258) (lf 128657491845258)) (node (lf 138554573168874) (lf 7674692292762348781588) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 114908697043081) (lf 3195229) (lf 114908697043081) (lf 114908697043081)) (node (lf 3154468903) (lf 963865983540641836) (lf 3154468903) (lf 3154468903)) (node (lf 1089990970819895442) (lf 8117197971152999383048) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13724918087124272316500) (lf 7453331372673524531236) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330428900450345598996) (lf 92363473387560) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 846777896962130068) (lf 9298122879135705120814) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12839352759550854397980) (lf 8560199052099731406856) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16846315707) (lf 8707854088174666743850) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 8560280156475442823248) (lf 2483200005)) (node (lf 270365) (lf 7896161305839299887120) (lf 270365) (lf 270365)) (node (lf 1564855) (lf 1044912086343999500) (lf 1564855) (lf 1564855)) (node (lf 7584161833) (lf 7748542315054057996300) (lf 7584161833) (lf 7584161833))) (node (node (lf 13624369291) (lf 3506491) (lf 13624369291) (lf 13624369291)) (node (lf 57728185999369) (lf 1134992876326191132) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 936857580520210502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 8707773011286746021908) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 7583686701) (lf 981886979388424236) (lf 7583686701) (lf 7583686701)) (node (lf 2007253) (lf 9002677715489687502856) (lf 2007253) (lf 2007253)) (node (lf 8121147495) (lf 9002920925262728740900) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 116553870311459) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 1117009263874179148) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810641) (lf 9003056017858387312648) (lf 1810641) (lf 1810641)) (node (lf 114852675792889672121417788) (lf 8117477220718175928376) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 4765048839) (lf 4765048839)) (node (lf 1400995) (lf 8855193843688383250456) (lf 1400995) (lf 1400995)) (node (lf 6912860231) (lf 1044940126843371540) (lf 6912860231) (lf 6912860231)) (node (lf 7449976939) (lf 9003001976861882023948) (lf 7449976939) (lf 7449976939))) (node (node (lf 702640716170477700) (lf 3539273) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1044936279962452104) (lf 1134992876326453276) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1071970524325265550) (lf 1062960575552520266) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057856721) (lf 9003074038853966594068) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981046450943836164) (lf 3449251) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 925713) (lf 981901273039798316) (lf 925713) (lf 925713)) (node (lf 14430150809) (lf 8560036922513145774088) (lf 14430150809) (lf 14430150809)) (node (lf 66528440393833) (lf 6936804525309719674918) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286173) (lf 6715317483540607893520) (lf 1286173) (lf 1286173)) (node (lf 12416639145) (lf 8855419057754612645974) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 6789140486433576091660) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345000124) (lf 8707755018878469062716) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1677860873) (lf 3522847) (lf 1677860873) (lf 1677860873)) (node (lf 88859811084653856798556166) (lf 9150368770466037219352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 180325276237832) (lf 1044940127917113380) (lf 180325276237832) (lf 180325276237832)) (node (lf 68726792478765) (lf 9002758786880050085908) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13892706443) (lf 3162451) (lf 13892706443) (lf 13892706443)) (node (lf 7315234859) (lf 7822203205952626606120) (lf 7315234859) (lf 7315234859)) (node (lf 1728595) (lf 1062970465587028060) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 9002776810074652622884) (lf 8255332435) (lf 8255332435))) (node (node (lf 5838659591) (lf 3473791) (lf 5838659591) (lf 5838659591)) (node (lf 12416606373) (lf 963865983540887598) (lf 12416606373) (lf 12416606373)) (node (lf 1126020867820241098) (lf 8560117987306438590472) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16712114361) (lf 9003001991155533185062) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521223348365) (lf 79169937834000) (lf 88521223348365) (lf 88521223348365)) (node (lf 67624059232283) (lf 891817738707189768) (lf 67624059232283) (lf 67624059232283)) (node (lf 16443580645) (lf 6789167508031340363788) (lf 16443580645) (lf 16443580645)) (node (lf 2056431) (lf 9003056046445689634876) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 8707809069770579001418) (lf 1138823)) (node (lf 1319063) (lf 9150404794865009737744) (lf 1319063) (lf 1319063)) (node (lf 68723570860061) (lf 860280996711710732) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 7674692288364302270476) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3244337) (lf 2885787659) (lf 2885787659)) (node (lf 2751782921) (lf 8855193845887406506012) (lf 2751782921) (lf 2751782921)) (node (lf 59929625469003) (lf 1044940128319766570) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 8707709960891962720276) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674566190327676371080) (lf 3342685) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 96218744414351) (lf 837769590141796396) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 6051198663690790535176) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114419) (lf 8707709969688055742500) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893333) (lf 102265520603180) (lf 10268893333) (lf 10268893333)) (node (lf 1098981675520786580) (lf 9298276001523035996206) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14832853205) (lf 8117504215927661133832) (lf 14832853205) (lf 14832853205)) (node (lf 9298289549712696230074) (lf 9003074050948594499626) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1122437) (lf 3260685) (lf 9003056057440805912656) (lf 1122437)) (node (lf 10805813401) (lf 9150548910053085855760) (lf 10805813401) (lf 10805813401)) (node (lf 1441222253529727008) (lf 1098955282677751820) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 132506789404841) (lf 9002920912068589207564) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 15944059559941) (lf 3408193) (lf 15944059559941) (lf 15944059559941)) (node (lf 101716168335497) (lf 7822203199355556839452) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967755) (lf 990900776048754758) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 8560226080294565445652) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 385041) (lf 113254932774956) (lf 385041) (lf 385041)) (node (lf 1761367) (lf 6789140484234552836104) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8707800041680603316260) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 6198790635077291409424) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651925158) (lf 1117010363385823308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2105553) (lf 6789068428839538032652) (lf 2105553) (lf 2105553)) (node (lf 139105067180221) (lf 7748569360841078079544) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 11208302727) (lf 11208302727)) (node (lf 10773348923201055662114) (lf 837753097467297816) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 56630687883271) (lf 1098959680724262932) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 6272631656766815633428) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771370446980) (lf 3293515) (lf 85771370446980) (lf 85771370446980)) (node (lf 90068884532266470469812234) (lf 9150666010240467468316) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583965263) (lf 990906273606893648) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837160) (lf 8117315080136474017828) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295408787) (lf 3187075) (lf 14295408787) (lf 14295408787)) (node (lf 11289920813158002606098) (lf 1080981565829988396) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1745049) (lf 8117333079141820743688) (lf 1745049) (lf 1745049)) (node (lf 13872496543863466164280) (lf 9002839861568947552294) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537319477269) (lf 9150287701274697891856) (lf 33537319477269) (lf 33537319477269)) (node (lf 136901614297257) (lf 9150666044325327929434) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990891) (lf 7674584201973245181964) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 9002920938456868274236) (lf 1056887) (lf 1056887)))) (node (node (node (lf 84122371432583) (lf 3260709) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338443943) (lf 8855274908481676066840) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829174317131) (lf 1098968476817285156) (lf 58829174317131) (lf 58829174317131)) (node (lf 68726792233005) (lf 8707664924895688933396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600842263877932630150) (lf 3293523) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 59926403964941) (lf 9150404808059149271080) (lf 59926403964941) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 1099005865245966440) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 8560090981101837107236) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282175639) (lf 89619861700624) (lf 12282175639) (lf 12282175639)) (node (lf 16443220147) (lf 7822347324439237607470) (lf 16443220147) (lf 16443220147)) (node (lf 1126020317460381850) (lf 7748479262460251439112) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445854497302812360888) (lf 8560118005998136262698) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730829) (lf 981863889644126224) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399648939) (lf 936823495659749384) (lf 103916399648939) (lf 103916399648939)) (node (lf 1941733) (lf 8560054939110678544396) (lf 1941733) (lf 1941733)) (node (lf 1958079) (lf 8117504250012521594950) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1335443) (lf 3260675) (lf 9003002010946742485066) (lf 1335443)) (node (lf 1269903) (lf 981863889644388368) (lf 1269903) (lf 1269903)) (node (lf 68723570745373) (lf 891789698409218060) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266164902) (lf 8707709956493916209164) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033385995) (lf 3309875) (lf 5033385995) (lf 5033385995)) (node (lf 3825541157) (lf 837755296490553372) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 909832140035276850) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927727) (lf 8117459186528457113620) (lf 7449927727) (lf 7449927727))) (node (node (lf 936836693155217544) (lf 3195235) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 855780147877691534) (lf 963870381587218476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1745107) (lf 6936642379230459625480) (lf 1745107) (lf 1745107)) (node (lf 139104933028069) (lf 8560181053094384680996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805780629) (lf 131948912074796) (lf 10805780629) (lf 10805780629)) (node (lf 11437512781245968695334) (lf 8855401025763917086774) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733455517) (lf 8117513223126915891208) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727732019293) (lf 9003056040948131495986) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1220741) (lf 3440913) (lf 9003002015344788996178) (lf 1220741)) (node (lf 1319065) (lf 9298239956233342550032) (lf 1319065) (lf 1319065)) (node (lf 15369674885) (lf 891817739512496148) (lf 15369674885) (lf 15369674885)) (node (lf 136904835899561) (lf 8707800028486463782924) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217805837) (lf 3522881) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160357) (lf 9297942725255005323292) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967695) (lf 1062958370959122502) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194641) (lf 8560235087493820203028) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161436819) (lf 3506545) (lf 14161436819) (lf 14161436819)) (node (lf 3020234769) (lf 136347495530540) (lf 3020234769) (lf 3020234769)) (node (lf 14430134471) (lf 7674584199774221926408) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 8707809048879858073636) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550643867) (lf 684626313297985552) (lf 12550643867) (lf 12550643867)) (node (lf 1515577) (lf 1135039055815114828) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 7674512144379207122956) (lf 942181) (lf 942181)) (node (lf 141304224653501) (lf 8117513249515194957880) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 11208417415) (lf 11208417415)) (node (lf 11342749829) (lf 963853888912719896) (lf 11342749829) (lf 11342749829)) (node (lf 126457663250566) (lf 891817740586237988) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906726059) (lf 7453223277486374420500) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 3359055) (lf 5301739535) (lf 5301739535)) (node (lf 837765199679471754) (lf 92364077367336) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436448785) (lf 990907373118521426) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011597586640) (lf 6789167521225479897124) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10537312389) (lf 3416479) (lf 10537312389) (lf 10537312389)) (node (lf 16308953267) (lf 1117012562409111596) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 7748434226463977652232) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130805) (lf 8117459196424061763622) (lf 16712130805) (lf 16712130805))) (node (node (lf 51131384569869) (lf 7600815242275805528080) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622809) (lf 630578720997998600) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 8707601870102859120652) (lf 1876069) (lf 1876069)) (node (lf 974959) (lf 9002947960054632546364) (lf 974959) (lf 974959)))) (node (node (node (lf 92918464454789) (lf 3211559) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875364007) (lf 1134990677303197720) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 860290894061338662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824881924623630434348) (lf 7674674278363839266836) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 44531361882121) (lf 3424599) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094009357) (lf 8855419032465845207080) (lf 4094009357) (lf 4094009357)) (node (lf 120410953392339) (lf 6051162634893771505672) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 7453313358275015016484) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 1080953530431176720) (lf 12282159239) (lf 12282159239)) (node (lf 12685090981) (lf 9298086850338686091310) (lf 12685090981) (lf 12685090981)) (node (lf 68725718605901) (lf 9002857859474782650376) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615675) (lf 8707709972986590625834) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939724) (lf 6862972500923845558288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816351084699) (lf 990866691188293640) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876133) (lf 9002812825677532119052) (lf 1876133) (lf 1876133)) (node (lf 8658067569) (lf 8560280150977884684358) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 155655) (lf 17249050873) (lf 9003074066341757288518) (lf 155655)) (node (lf 778273) (lf 8043564121643404345360) (lf 778273) (lf 778273)) (node (lf 9224227824150620029082) (lf 1098983321566609416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449927719) (lf 7748461250260765179916) (lf 7449927719) (lf 7449927719))) (node (node (lf 756683911430455428) (lf 3244331) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 9150548914451132366872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128657491869899) (lf 1044940128051331110) (lf 128657491869899) (lf 128657491869899)) (node (lf 1135039063399416036) (lf 9002839851673342902292) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697059469) (lf 3391835) (lf 114908697059469) (lf 114908697059469)) (node (lf 59926403915789) (lf 95662612267052) (lf 59926403915789) (lf 59926403915789)) (node (lf 133604958691475) (lf 7453115184498247565320) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867123) (lf 8707691955289546227748) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13745439023113) (lf 783715955829489692) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684927125) (lf 8043744282121173909550) (lf 12684927125) (lf 12684927125)) (node (lf 68725718556701) (lf 9002902895471056437256) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 8560226092389193351210) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2483101701) (lf 3358983) (lf 8560235120479169036368) (lf 2483101701)) (node (lf 855771900466610318) (lf 8043708236831480463376) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16980091037) (lf 945832893937762316) (lf 16980091037) (lf 16980091037)) (node (lf 8121032805) (lf 8560181039900245147660) (lf 8121032805) (lf 8121032805))) (node (node (lf 13624254603) (lf 3522871) (lf 13624254603) (lf 13624254603)) (node (lf 3825541129) (lf 981870486713892892) (lf 3825541129) (lf 3825541129)) (node (lf 44535523139655) (lf 1098981670956818492) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 7748542319452104507412) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422773267) (lf 3178857) (lf 3422773267) (lf 3422773267)) (node (lf 3154485289) (lf 102259682132012) (lf 3154485289) (lf 3154485289)) (node (lf 14295916693) (lf 8117233999950018412552) (lf 14295916693) (lf 14295916693)) (node (lf 16980549845) (lf 8117477209723059650596) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416458905) (lf 1080959579020197934) (lf 12416458905) (lf 12416458905)) (node (lf 135802102669491) (lf 1080977167783411788) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 8707854069482969071624) (lf 778331) (lf 778331)) (node (lf 68727329235005) (lf 8560181064089500958776) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4764803079) (lf 3227925) (lf 9003056064037875679324) (lf 4764803079)) (node (lf 417827) (lf 9297861658262689251352) (lf 417827) (lf 417827)) (node (lf 15302557828) (lf 936830092729516052) (lf 15302557828) (lf 15302557828)) (node (lf 1117024664621465768) (lf 9002956940865608237068) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 81000834017453136398098436) (lf 3424585) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1044928033423917192) (lf 927827290380402716) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 936862535504150670) (lf 990902981514461258) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192107217) (lf 9003001981259928535060) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10182728842672787832836) (lf 3252619) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 335889) (lf 1080977167783411756) (lf 335889) (lf 335889)) (node (lf 1108003719927611542) (lf 9002749773083725561864) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 8707908128071660404772) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 6198808649475800924176) (lf 14698111115) (lf 14698111115)) (node (lf 3825541145) (lf 9298239990318203011150) (lf 3825541145) (lf 3825541145)) (node (lf 1892581) (lf 9002677717688710758412) (lf 1892581) (lf 1892581)) (node (lf 139104127525053) (lf 8707908139066776682552) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13745036271623) (lf 3440927) (lf 13745036271623) (lf 13745036271623)) (node (lf 56628003266567) (lf 783709903146827800) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047012361) (lf 945846088077295652) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 8707601874500905631764) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3211601) (lf 11745239183) (lf 11745239183)) (node (lf 3020251173) (lf 1080956277062205480) (lf 3020251173) (lf 3020251173)) (node (lf 132505178595473) (lf 1044956072647655516) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 8117333094534983532580) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910023) (lf 3383707) (lf 1677910023) (lf 1677910023)) (node (lf 133603213598867) (lf 7822257252446690033710) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 7674674271766769500168) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018101) (lf 8707800042780114944038) (lf 17249018101) (lf 17249018101))) (node (node (lf 86322065875085) (lf 783705503087034384) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064487963) (lf 860278797419986952) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315693605) (lf 8560036924712169029644) (lf 7315693605) (lf 7315693605)) (node (lf 2105583) (lf 8707854098070271393852) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138821) (lf 2105593) (lf 9002947967751213940810) (lf 1138821)) (node (lf 778263) (lf 819734302119346192) (lf 778263) (lf 778263)) (node (lf 4094124077) (lf 860277698176778252) (lf 4094124077) (lf 4094124077)) (node (lf 15638257863) (lf 9002839847275296391180) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3359023) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 9298275989428408090648) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212746) (lf 909832139498405930) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 138554371817700) (lf 7748479269057321205780) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114909770817677) (lf 3244381) (lf 114909770817677) (lf 114909770817677)) (node (lf 7449468967) (lf 1080959575597105196) (lf 7449468967) (lf 7449468967)) (node (lf 1089990970954113170) (lf 8559919828922833928200) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13724936101522781798484) (lf 7674692301558441803812) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330428896601853558792) (lf 1080956280485314600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098981675520901284) (lf 9150566940944269787182) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 12839492372788973043740) (lf 8707773004689676255240) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846250203) (lf 9003001993354556440618) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 8707854109065387671632) (lf 9463472261)) (node (lf 2214797329) (lf 8855391997673941401616) (lf 2214797329) (lf 2214797329)) (node (lf 1564847) (lf 1062954524816015372) (lf 1564847) (lf 1564847)) (node (lf 8121032745) (lf 8117477196528920117260) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624500363) (lf 3277117) (lf 13624500363) (lf 13624500363)) (node (lf 101716168335525) (lf 6862972507520915324956) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 945864786217418822) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 9002920916466635718676) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 3260781) (lf 10403094675) (lf 10403094675)) (node (lf 385065) (lf 1080966172666970156) (lf 385065) (lf 385065)) (node (lf 1745045) (lf 6125057697579801018376) (lf 1745045) (lf 1745045)) (node (lf 8121147479) (lf 7748569349845961801764) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378259) (lf 1080981565829988387) (lf 1946378259) (lf 1946378259)) (node (lf 135801968418983) (lf 1135023662652096588) (lf 135801968418983) (lf 135801968418983)) (node (lf 2105565) (lf 9003074032256896827400) (lf 2105565) (lf 2105565)) (node (lf 114852675792886373586534460) (lf 8560199078488010473528) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 79187223900077411688054791) (lf 3375385) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1466531) (lf 9150341748868272947224) (lf 1466531) (lf 1466531)) (node (lf 5302181895) (lf 1044916484390510612) (lf 5302181895) (lf 5302181895)) (node (lf 8255283307) (lf 8707908114877520871436) (lf 8255283307) (lf 8255283307))) (node (node (lf 702640716170477700) (lf 3162443) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1400875) (lf 8855364982673246896156) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1062960569982378058) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 6789149506826970382372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10182981046451145187332) (lf 3473785) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11216124825265393434640) (lf 1080980466318344236) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 2040023) (lf 8707610875103090622472) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 7674674288259443916838) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944730714125) (lf 7600761199080276983824) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639129) (lf 9150566962934502342742) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 6936714439023520940044) (lf 1925351) (lf 1925351)) (node (lf 9445872513899808129212) (lf 7748542341442337062972) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2751602697) (lf 3178789) (lf 2751602697) (lf 2751602697)) (node (lf 88859811120682653817520134) (lf 7896026202248525037592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477237857751449608) (lf 1044925280483532836) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 68727060930637) (lf 6936741465019331723284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 3195219) (lf 11745222791) (lf 11745222791)) (node (lf 33538124898341) (lf 8855220874082240544808) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 1098999263142862940) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332403) (lf 7674647265562168016932) (lf 8255332403) (lf 8255332403))) (node (node (lf 5838921751) (lf 3506559) (lf 5838921751) (lf 5838921751)) (node (lf 12416606357) (lf 1080959575597350958) (lf 12416606357) (lf 12416606357)) (node (lf 990912328639266970) (lf 8707691939896383438856) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018089) (lf 8707908129171172032550) (lf 17249018089) (lf 17249018089))) (node (node (lf 103914654638221) (lf 927820693310373904) (lf 103914654638221) (lf 103914654638221)) (node (lf 32439015923739) (lf 891787499385962504) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908965) (lf 6936741460621285212172) (lf 1908965) (lf 1908965)) (node (lf 2056383) (lf 7674755370644922777670) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 9002956974950468698186) (lf 1204359)) (node (lf 1319055) (lf 7896044212248988041232) (lf 1319055) (lf 1319055)) (node (lf 4094009373) (lf 765688908842614796) (lf 4094009373) (lf 4094009373)) (node (lf 16577781959) (lf 7748479264659274694668) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3162419) (lf 5033271307) (lf 5033271307)) (node (lf 7046766631) (lf 9150341751067296202780) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688525) (lf 1044928579018416170) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 9002857866071852417044) (lf 7584210991) (lf 7584210991))) (node (node (lf 936828446616682632) (lf 3318163) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403384971431) (lf 100060658843692) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 6272559592575707807752) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 9002857874867945439268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715094462601) (lf 116559171977260) (lf 101715094462601) (lf 101715094462601)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 8560226073697495678984) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 7748569357542543196210) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 9003074071839315427408) (lf 10000375941)) (node (lf 10805813393) (lf 9298122862643030704144) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 738671709124853780) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 7748569336651822268428) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 24740957921293) (lf 3440961) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160359) (lf 8043564128240474112028) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300559) (lf 1044943978019749958) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 8707800032884510294036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161207443) (lf 3441009) (lf 14161207443) (lf 14161207443)) (node (lf 925743) (lf 116553870311468) (lf 925743) (lf 925743)) (node (lf 12617996332616565440534) (lf 6936714436824497684488) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130803) (lf 9002947946860493013028) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107389979) (lf 684626311150501904) (lf 6107389979) (lf 6107389979)) (node (lf 9076653869361651925142) (lf 1135024762163740748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1712289) (lf 6936642381429482881036) (lf 1712289) (lf 1712289)) (node (lf 139105067049149) (lf 8560226100085774745656) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 83567984345112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 860278799299035172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 6789140490831622602772) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771571798148) (lf 3342667) (lf 85771571798148) (lf 85771571798148)) (node (lf 102816082649227) (lf 783718697226567720) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436465169) (lf 1044949469739343952) (lf 5436465169) (lf 5436465169)) (node (lf 1085498367919587536) (lf 8560036937906308562980) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537345173) (lf 3219847) (lf 10537345173) (lf 10537345173)) (node (lf 11289920815357025861650) (lf 1117010363385823276) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2039961) (lf 8560054936911655288840) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259417144) (lf 8560136018197622521894) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537050976269) (lf 756683905188560912) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297241) (lf 9298276037806919712880) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925283) (lf 7748371178268217606156) (lf 1925283) (lf 1925283)) (node (lf 1056879) (lf 7748569363040101335100) (lf 1056879) (lf 1056879)))) (node (node (node (lf 92918464454791) (lf 3309861) (lf 92918464454791) (lf 92918464454791)) (node (lf 100616656707719) (lf 9150422813661565763608) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979623499) (lf 860280998456541222) (lf 58829979623499) (lf 58829979623499)) (node (lf 110016824881924623630630988) (lf 6936804515414115024916) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1187857) (lf 3342675) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 1080956277062467624) (lf 4094009381) (lf 4094009381)) (node (lf 102158438002440724053245970) (lf 1099005860212703327) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 8707664933691781955620) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429659287) (lf 79169333854224) (lf 14429659287) (lf 14429659287)) (node (lf 12013838485) (lf 8043708253324154880046) (lf 12013838485) (lf 12013838485)) (node (lf 1810525) (lf 8117414143935113560072) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 8707691958588081111082) (lf 2056315) (lf 2056315))) (node (node (lf 6936696433977169445004) (lf 1080943082922672144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001394393267) (lf 945860934235734024) (lf 138001394393267) (lf 138001394393267)) (node (lf 15906676901) (lf 8707628891700623392780) (lf 15906676901) (lf 15906676901)) (node (lf 1153058960071049406) (lf 8560226107782356140102) (lf 1153058960071049406) (lf 1153058960071049406))))) (node (node (node (node (lf 729663413244969092) (lf 3285391) (lf 8707908148962381332554) (lf 729663413244969092)) (node (lf 1564827) (lf 1080943082922934288) (lf 1564827) (lf 1564827)) (node (lf 11658900734477227884572) (lf 909832137485139980) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1908841) (lf 9002857861673805905932) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3326259) (lf 5033517067) (lf 5033517067)) (node (lf 2751766537) (lf 85767007600668) (lf 2751766537) (lf 2751766537)) (node (lf 59928820162573) (lf 936846585403932722) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 8560181044298291658772) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3228003) (lf 1204243) (lf 1204243)) (node (lf 1071961176664260774) (lf 981884780365135916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416787) (lf 7305577260705321746440) (lf 16443416787) (lf 16443416787)) (node (lf 16980582645) (lf 8707755005684329529380) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876937) (lf 136350381572140) (lf 10268876937) (lf 10268876937)) (node (lf 11437512781245968695318) (lf 9150548930943806783542) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16980353237) (lf 8560235080896750436360) (lf 16980353237) (lf 16980353237)) (node (lf 68727732019261) (lf 8117414170323392626744) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1351813) (lf 3457297) (lf 8707908153360427843666) (lf 1351813)) (node (lf 1319057) (lf 9298275985030361579536) (lf 1319057) (lf 1319057)) (node (lf 1867988) (lf 891794096455729172) (lf 1867988) (lf 1867988)) (node (lf 136905372803241) (lf 9002947933666353479692) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 837755297698627612) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532717255) (lf 1098987173548294214) (lf 131405532717255) (lf 131405532717255)) (node (lf 8657969257) (lf 8707809040083765051412) (lf 8657969257) (lf 8657969257))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583670313) (lf 138546787221548) (lf 7583670313) (lf 7583670313)) (node (lf 14430134423) (lf 7748371176069194350600) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 9002956954059747770404) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 7895891089861657165840) (lf 14698127515) (lf 14698127515)) (node (lf 3825655849) (lf 8043744299713359953998) (lf 3825655849) (lf 3825655849)) (node (lf 876647) (lf 7748299120674179547148) (lf 876647) (lf 876647)) (node (lf 141304224522429) (lf 8707809059874974351416) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 13355901063) (lf 13355901063)) (node (lf 15369314469) (lf 981868287690637336) (lf 15369314469) (lf 15369314469)) (node (lf 126458200121478) (lf 891802892548751396) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040943819) (lf 7674584206371291693076) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3440975) (lf 3154239495) (lf 3154239495)) (node (lf 1053944579064422562) (lf 927833887449907240) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583965201) (lf 1044950575089516626) (lf 7583965201) (lf 7583965201)) (node (lf 1990771) (lf 6936741473815424745508) (lf 1990771) (lf 1990771))) (node (node (lf 14295474325) (lf 3441021) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 1117024657037197356) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 8117369107938839773192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554745) (lf 8117477210822571278374) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280084) (lf 8043537100045640073232) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614182553) (lf 860268901815189512) (lf 136901614182553) (lf 136901614182553)) (node (lf 7315726437) (lf 9002749775282748817420) (lf 7315726437) (lf 7315726437)) (node (lf 974943) (lf 8117513251714218213436) (lf 974943) (lf 974943)))) (node (node (node (lf 92919001325701) (lf 3227943) (lf 92919001325701) (lf 92919001325701)) (node (lf 6715398561535624495238) (lf 8855364980474223640600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291179273090748661770) (lf 891817740720455718) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824868412175078228012) (lf 7748461254658811691028) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5435957261) (lf 3473751) (lf 5435957261) (lf 5435957261)) (node (lf 7315365933) (lf 9150666016837537234984) (lf 7315365933) (lf 7315365933)) (node (lf 133605092925651) (lf 6124949611188743929864) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 7674674287159932289060) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 83567380365336) (lf 14429642887) (lf 14429642887)) (node (lf 12685090965) (lf 8043735274921919152174) (lf 12685090965) (lf 12685090965)) (node (lf 51133398229021) (lf 7453376393276635529224) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255332443) (lf 9002857878166480322602) (lf 8255332443) (lf 8255332443))) (node (node (lf 8117414155484147122316) (lf 783705505100316688) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138001260109995) (lf 1044940126038065160) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449944167) (lf 6936804511016068513804) (lf 7449944167) (lf 7449944167)) (node (lf 1056893) (lf 8707854103567829532742) (lf 1056893) (lf 1056893)))))) (node (node (node (node (node (lf 155659) (lf 17249050865) (lf 7748569370736682729546) (lf 155659)) (node (lf 221207) (lf 8855220860888101011472) (lf 221207) (lf 221207)) (node (lf 9224227824150619963546) (lf 1098953083654496264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 8117396131735627300876) (lf 6912794663) (lf 6912794663))) (node (node (lf 756688309476966532) (lf 3260715) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1384489) (lf 8855419023669752184856) (lf 1384489) (lf 1384489)) (node (lf 119860593516682) (lf 1062954526560845862) (lf 119860593516682) (lf 119860593516682)) (node (lf 1135039063399416036) (lf 7305757411287486660628) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114908697059465) (lf 3490139) (lf 114908697059465) (lf 114908697059465)) (node (lf 59927477723149) (lf 927837185984806956) (lf 59927477723149) (lf 59927477723149)) (node (lf 981902380739747986) (lf 7674476113383164837896) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 68727597867093) (lf 9002839860469435924516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18143619751945) (lf 92361929850915) (lf 18143619751945) (lf 18143619751945)) (node (lf 16443220133) (lf 8855401021365870575662) (lf 16443220133) (lf 16443220133)) (node (lf 68725718491165) (lf 7748542312855034740744) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980598971) (lf 8707800044979138199594) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1409392645) (lf 3408135) (lf 8707809073069113884752) (lf 1409392645)) (node (lf 1318945) (lf 8855364976076177129488) (lf 1318945) (lf 1318945)) (node (lf 138551150198940) (lf 990896930777956364) (lf 138551150198940) (lf 138551150198940)) (node (lf 8121098345) (lf 8707754992490189996044) (lf 8121098345) (lf 8121098345))) (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 7046897705) (lf 1080949679992438812) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465414) (lf 909835989198389318) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943823) (lf 8117477200926966628372) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570256915) (lf 3211625) (lf 5570256915) (lf 5570256915)) (node (lf 385069) (lf 927843783054671916) (lf 385069) (lf 385069)) (node (lf 1810645) (lf 8559955857719852957704) (lf 1810645) (lf 1810645)) (node (lf 9298276040563618513108) (lf 8560199067492894195748) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416393353) (lf 1116988376039227438) (lf 12416393353) (lf 12416393353)) (node (lf 101717107859607) (lf 963886874261880908) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 9003001974662858768392) (lf 778327) (lf 778327)) (node (lf 68726792364093) (lf 8707755016679445807160) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 9003074078436385194076) (lf 2617368583)) (node (lf 1351843) (lf 756688303235072024) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 945837291984273428) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449384) (lf 8560280119092047478796) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 86321394720907) (lf 3457353) (lf 86321394720907) (lf 86321394720907)) (node (lf 8560118005452542083208) (lf 981870486714155036) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1071971074416656526) (lf 990902975072010314) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192074449) (lf 8707908119275567382548) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981046451145187346) (lf 3375481) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 925737) (lf 1117005965339246636) (lf 925737) (lf 925737)) (node (lf 1761493) (lf 6936723444023752441864) (lf 1761493) (lf 1761493)) (node (lf 9150697582724241866934) (lf 9003056033251550101540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698373275) (lf 702640709660016656) (lf 14698373275) (lf 14698373275)) (node (lf 8120639529) (lf 8043744303011894837332) (lf 8120639529) (lf 8120639529)) (node (lf 1925349) (lf 6125057699778824273932) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131228) (lf 9003056044246666379320) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1140924423) (lf 3473695) (lf 1140924423) (lf 1140924423)) (node (lf 88858040197222780681601030) (lf 7600842268271616311320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094281) (lf 990896932388569124) (lf 7047094281) (lf 7047094281)) (node (lf 1941613) (lf 9002749779680795328532) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3260753) (lf 13892722831) (lf 13892722831)) (node (lf 4094009387) (lf 1116985074618040360) (lf 4094009387) (lf 4094009387)) (node (lf 16174948497) (lf 1044956066809110620) (lf 16174948497) (lf 16174948497)) (node (lf 7986896979) (lf 8560054952304818077732) (lf 7986896979) (lf 7986896979))) (node (node (lf 3691192343) (lf 3408255) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 9150422825756193669166) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 7748461248061741924360) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283577) (lf 8560280133385698639910) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914386186381) (lf 819734300642869264) (lf 103914386186381) (lf 103914386186381)) (node (lf 67624059232307) (lf 860280996443275272) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564517) (lf 8707610877302113878028) (lf 7852564517) (lf 7852564517)) (node (lf 2105535) (lf 9003002003250161090620) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204357) (lf 2105585) (lf 8117513259410799607882) (lf 1204357)) (node (lf 10551960966120767406094) (lf 8043600150440423374864) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 4094124061) (lf 738667311078342668) (lf 4094124061) (lf 4094124061)) (node (lf 15638257831) (lf 7305757406889440149516) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 3178801) (lf 1006739467) (lf 1006739467)) (node (lf 57727112241189) (lf 756690502258327580) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 936842187357421610) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554573168868) (lf 8117414150532183326740) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 114909770817673) (lf 3277149) (lf 114909770817673) (lf 114909770817673)) (node (lf 25841409253391) (lf 1116988373152940076) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 8707493781512778776584) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250566740) (lf 8117414159328276348964) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330428900450345598984) (lf 95668450738220) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098979476094877844) (lf 9150666020136072118318) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 12839492372788972978204) (lf 9002920909869565952008) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846250171) (lf 8707908131370195288106) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 9003002014245277368400) (lf 10000343173)) (node (lf 270361) (lf 8043744265628499492880) (lf 270361) (lf 270361)) (node (lf 499769) (lf 1062926485121916940) (lf 499769) (lf 499769)) (node (lf 108807751488355205487820840) (lf 8560199054298754662412) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (node (lf 92919941079177) (lf 783712102170083356) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 945864779774967878) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 7748569341049868779540) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (node (lf 3154452497) (lf 1116994970222805036) (lf 3154452497) (lf 3154452497)) (node (lf 16443482325) (lf 6272631650169745866760) (lf 16443482325) (lf 16443482325)) (node (lf 8121147447) (lf 8117504231320823922724) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378251) (lf 1080981565829988419) (lf 1946378251) (lf 1946378251)) (node (lf 135801968320663) (lf 981902372551442508) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810593) (lf 6051198665889813790732) (lf 1810593) (lf 1810593)) (node (lf 139105067245805) (lf 8707773031077955321912) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 783709901133545496) (lf 1351717) (lf 1351717)) (node (lf 6912925767) (lf 1062930883168428052) (lf 6912925767) (lf 6912925767)) (node (lf 7315742795) (lf 9003056020057410568204) (lf 7315742795) (lf 7315742795))) (node (node (lf 79174300680324) (lf 3244363) (lf 79174300680324) (lf 79174300680324)) (node (lf 32438747504683) (lf 8855401011470265925660) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465229) (lf 1098989367538212938) (lf 5436465229) (lf 5436465229)) (node (lf 141303419314385) (lf 6936723459416915230756) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268876947) (lf 3506553) (lf 10268876947) (lf 10268876947)) (node (lf 1466419) (lf 1135023662652096556) (lf 1466419) (lf 1466419)) (node (lf 1761433) (lf 9002758780282980319240) (lf 1761433) (lf 1761433)) (node (lf 66528306077753) (lf 8560118003799113007142) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537051025429) (lf 7895909104260166680592) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622839) (lf 9150666042126304673878) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 7305649320498383061004) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 8117477222917199183932) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2751668233) (lf 3195173) (lf 2751668233) (lf 2751668233)) (node (lf 100617059377319) (lf 8855256894083166552088) (lf 100617059377319) (lf 100617059377319)) (node (lf 180326886932488) (lf 1062954526426628132) (lf 180326886932488) (lf 180326886932488)) (node (lf 68727060930605) (lf 8707628896098669903892) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706439) (lf 3227987) (lf 13892706439) (lf 13892706439)) (node (lf 24741897609229) (lf 9297942731852075089960) (lf 24741897609229) (lf 24741897609229)) (node (lf 63228026183699) (lf 1062977068226936936) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 7748434241857140441124) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893331) (lf 3539327) (lf 10268893331) (lf 10268893331)) (node (lf 16443187379) (lf 1116988373153185838) (lf 16443187379) (lf 16443187379)) (node (lf 1126020867820241050) (lf 9002839845076273135624) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249018041) (lf 6936804527508742930474) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914386137229) (lf 954842291477250064) (lf 103914386137229) (lf 103914386137229)) (node (lf 11585104750433446281242) (lf 909832137216704520) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15638241445) (lf 7305676342096147333132) (lf 15638241445) (lf 15638241445)) (node (lf 2023663) (lf 8707773038774536716358) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 8560280153176907939914) (lf 1204363)) (node (lf 1564833) (lf 954842291477512208) (lf 1564833) (lf 1564833)) (node (lf 8389107757) (lf 860285394758287372) (lf 8389107757) (lf 8389107757)) (node (lf 16577781927) (lf 8117414146134136815628) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3195187) (lf 2885804043) (lf 2885804043)) (node (lf 57728185999399) (lf 783712100156801052) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 1098971775352168490) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960527) (lf 7453376399873705295892) (lf 7449960527) (lf 7449960527))) (node (node (lf 936836693155233932) (lf 3514795) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 131403384971407) (lf 927841584031383596) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 6567707497755597504520) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549875) (lf 7674737337554715590692) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893321) (lf 131948911886371) (lf 10268893321) (lf 10268893321)) (node (lf 30239992635415) (lf 9150422830154240180278) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 8707800026287440527368) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 9002947954557074407474) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11074117765) (lf 3326221) (lf 8560280157574954451026) (lf 11074117765)) (node (lf 1319069) (lf 9150566924451595370512) (lf 1319069) (lf 1319069)) (node (lf 614467) (lf 860278798225293332) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 8117504218126684389388) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143965709) (lf 3473729) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447402121) (lf 8855220867485170778140) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967751) (lf 1044943972181205062) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194665) (lf 9002947938064399990804) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013756563) (lf 3457393) (lf 12013756563) (lf 12013756563)) (node (lf 7583686673) (lf 117653516156972) (lf 7583686673) (lf 7583686673)) (node (lf 12618104422856248672278) (lf 7305649318299359805448) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 8117513238520078680100) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361555) (lf 6420151563962208682000) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 1080983764853276748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752254009504) (lf 7305577262904345001996) (lf 140752254009504) (lf 140752254009504)) (node (lf 141304224719085) (lf 8707800052675719594040) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 11208351879) (lf 11208351879)) (node (lf 10773348921001831055364) (lf 927825091356885016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 126458200178887) (lf 765702102982148132) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846266603) (lf 6936714443421567451156) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3375437) (lf 1171471) (lf 1171471)) (node (lf 129205167055019) (lf 819747494782402600) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 1062963868517261392) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837136) (lf 8707610890496253411364) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10268876933) (lf 3375485) (lf 10268876933) (lf 10268876933)) (node (lf 12550856883) (lf 1135024762163740716) (lf 12550856883) (lf 12550856883)) (node (lf 136353804877976) (lf 8707628889501600137224) (lf 136353804877976) (lf 136353804877976)) (node (lf 13872528070710125199416) (lf 8707709970787567370278) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51129237020685) (lf 6420223621556246741008) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 105014501302310) (lf 12416524441) (lf 12416524441)) (node (lf 1990819) (lf 8117306059743079727116) (lf 1990819) (lf 1990819)) (node (lf 1056863) (lf 8117504244514963456060) (lf 1056863) (lf 1056863)))) (node (node (node (lf 92919001325703) (lf 3326245) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875314855) (lf 963853888912982040) (lf 127005875314855) (lf 127005875314855)) (node (lf 50032947060747) (lf 860285396503117862) (lf 50032947060747) (lf 50032947060747)) (node (lf 110016824881924623630630956) (lf 7305739396888977145876) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973577) (lf 3359063) (lf 1140973577) (lf 1140973577)) (node (lf 3020201997) (lf 8855364989270316662824) (lf 3020201997) (lf 3020201997)) (node (lf 102158438020455122562727954) (lf 1099008059235991647) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 6936804524210208047140) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 783715955024183312) (lf 12282159251) (lf 12282159251)) (node (lf 16443138213) (lf 8855364992568851546158) (lf 16443138213) (lf 16443138213)) (node (lf 68725718605909) (lf 8560136001704948105224) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615723) (lf 7674692304856976687146) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117288054694580748428) (lf 1116971880478507024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399583387) (lf 945830694914506760) (lf 103916399583387) (lf 103916399583387)) (node (lf 2007269) (lf 9002776796880513089548) (lf 2007269) (lf 2007269)) (node (lf 2105473) (lf 8707800060372300988486) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1089541) (lf 3293443) (lf 9003056054142271029322) (lf 1089541)) (node (lf 1237135) (lf 1116971880478769168) (lf 1237135) (lf 1237135)) (node (lf 12685107357) (lf 909804096918732812) (lf 12685107357) (lf 12685107357)) (node (lf 7584161895) (lf 7453376395475658784780) (lf 7584161895) (lf 7584161895))) (node (node (lf 9597722763) (lf 3359031) (lf 9597722763) (lf 9597722763)) (node (lf 7046766629) (lf 927827290380140572) (lf 7046766629) (lf 7046766629)) (node (lf 59929625468941) (lf 1044940128856637490) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 8707754996888236507156) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812111379) (lf 3260771) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176664260750) (lf 1080963973643681836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916693) (lf 7453151213295266594824) (lf 14295916693) (lf 14295916693)) (node (lf 16712114405) (lf 9002902910864219226148) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416393365) (lf 138549404860460) (lf 12416393365) (lf 12416393365)) (node (lf 11437512781245968597014) (lf 9150666024534118629430) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14832803997) (lf 8707809033486695284744) (lf 14832803997) (lf 14832803997)) (node (lf 70926889558125) (lf 8560136028093227171896) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1105927) (lf 3490065) (lf 9003056058540317540434) (lf 1105927)) (node (lf 303139) (lf 702645107706527768) (lf 303139) (lf 303139)) (node (lf 1736836) (lf 909832138022010900) (lf 1736836) (lf 1736836)) (node (lf 1117024664621465828) (lf 8117513225325939146764) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81000833945388945089052676) (lf 3162439) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128105521160329) (lf 8855274910680699322396) (lf 128105521160329) (lf 128105521160329)) (node (lf 113813078204559) (lf 1098987168514957382) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 9002956945263654748180) (lf 7584161873) (lf 7584161873))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 368657) (lf 954876376337989676) (lf 368657) (lf 368657)) (node (lf 16577650887) (lf 8117306057544056471560) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 8560280132286187012132) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 8043465042451602014224) (lf 12550627475) (lf 12550627475)) (node (lf 3825655833) (lf 8855401038958056620110) (lf 3825655833) (lf 3825655833)) (node (lf 942183) (lf 8117234002149041668108) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 9002956965054864048184) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13356032135) (lf 3490077) (lf 13356032135) (lf 13356032135)) (node (lf 1026913085091496068) (lf 1080947480969183256) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035945575865442438) (lf 909832139095752740) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943787) (lf 7748371182666264117268) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3457359) (lf 5301985295) (lf 5301985295)) (node (lf 1053937981793255562) (lf 954855485616783400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396716465226540220432) (lf 1044950569250971730) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986913395) (lf 7305676355290286866468) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408773) (lf 3506557) (lf 14295408773) (lf 14295408773)) (node (lf 16308986035) (lf 1135039055815114796) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825607806998102042) (lf 9002812823478508863496) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130793) (lf 8560199068592405823526) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736280076) (lf 8855193839290336739344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1116994424628641944) (lf 666607518017028104) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7852597349) (lf 6936723446222775697420) (lf 7852597349) (lf 7852597349)) (node (lf 14093889000144529899614) (lf 8560235109484052758588) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 92919001391241) (lf 3260711) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322024707362447522) (lf 8855392002071987912728) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233316286277107722) (lf 909832139229970470) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623227781164) (lf 8117396136133673811988) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5435957257) (lf 3490135) (lf 5435957257) (lf 5435957257)) (node (lf 7315234829) (lf 9298239969427482083368) (lf 7315234829) (lf 7315234829)) (node (lf 118211795902611) (lf 6272523563778688778248) (lf 118211795902611) (lf 118211795902611)) (node (lf 16309182643) (lf 7748461263454904713252) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 1080953530968047640) (lf 14429905047) (lf 14429905047)) (node (lf 16443220153) (lf 8855392014166615818286) (lf 16443220153) (lf 16443220153)) (node (lf 68725718605853) (lf 7748524298456525225992) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255135803) (lf 7674737340853250474026) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615890572) (lf 7600842263873569800208) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138001260109979) (lf 1044909887320743944) (lf 138001260109979) (lf 138001260109979)) (node (lf 7986815079) (lf 7305739392490930634764) (lf 7986815079) (lf 7986815079)) (node (lf 8658034801) (lf 9003002008747719229510) (lf 8658034801) (lf 8658034801)))))))
set_option maxRecDepth 524288 in
private def p33100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e621b847889ef10e427b515f855e457a8aec2b122b945462149150a26f1fac89b5135849244d2896c429225943ee30c90faa23b194c88e50b98bca42e28c2c055217d421e2169086a30700e4220506d8bda41b283ec5fb20f9460601d9072863b10b418e4323885a0c8a16dc24b05b50b7e12582de85bb092c16e43b388560eca1dbc42b076d0ee621583b8881310a420444038852100a200c42908010a0e124828284ff092413f428584920a12170c24b05c1416e053905a84fb092413e43b188560ec21dac42b07690d9e126836685c7092c171516387aa458a8bfc5f521f1448e1259122a15310ac854517d8072234a882c12106a644140a5517b8232015c14048519296214218fc27d0506184c18f5179863603b4072808091ff245c47f48a1929622828bbc057044945d635286d2a2e708e408c5171837607d28b7c849128145b630b860f0ee511162f98444a2d71a0434185d886331fd418c8224a2d3017c30c845ea2cf09343c3878106cd459607680e90039458e215873b02e60ed28b0c42d01ca421a8afc247006244d42e280d4a2bb091c30790ff00160a0a8adc22b081e06c40ee5159838a455e0708224a2ab17a43214861917a21828a9d15313aa0d044ef5153867e0d2c57251518f0e100a8a7c2d7080545360198442a297183c32151498d421a7c2ec5147885605cc1d85145836e00724a4c94b129129261e383c9078229228a1d143228a07640ed8cf8a28b34940ea8d0aa287346c68081d71ae944662fd9118a27f1f8c3f487c695e71bfc8a14a4d95e62932560d13f158210345545143827614228a0ca75081a298289fc415081e2cba202c429080944f610882190351222e457888a95e70f141df8af2949b29c41de8a4ca27744cc89a513986ce007416a81c3080d44de3f286550f9944d60298282a267185c30987f486a709141a95131846606a2897c1310a1144b63c38404a1bb201c86e482d922a20b2895c5d90caa1f22894c02f033a021a893c60d08b5101e2148406a24b10a43c38406a247199405682e0864310b41905121863a447e35686a90bb10b4e121809305a54476121809d05a5446e091802b0a2a427c84c814890932454424484b915e212a88cc03d01a9445e88b85170a26368288bcd9b0a2a369a3c9c5cd0b9e1e4a88ac5c70b921e4a830c61920c1444e2f4860f21dd444627180e7098d443e0728116a21b1ff421950d38bc60094869510b8bc61e8c33e51098bca1944121809321720b44883c88310d9441608d8842a20743bc40287f484bf08f412f4895813a0b4208dc9531129045608d8215022944060738112a1ff17bc06a50fd80b203c422f50fb8742418287cc03701a943de0528486a1eb06f40dc8486a1e705e4878c01d036e0892446c9651119216e4ad885aa1df1e0c876c7810bb1097e072811881ab091c12f40d181a2003406a428184920a02875c0a5091141861249060a1d31984244848500321e242ec507b81e241ea873c0a5091543963c485010add438e01a812b003943863bf81b507dd437e214878f21bb1a7c3fa50db88521e443fa41ff807611020fec1fd042207fa86cc5e104ad174605485d10b9a0b8c86bc1bf003920ae43789551055435635286d6a1a708fc1818258a1a3072c2d150cf8f0e1fd2866c1f301a5432e40387c6a19324ac43850c791ee259442650c585460952861c7a1093e19f2860c021093a03ec06050bf8b8a116a85ec5c31252254c48c50bb8f42145c38650b9847e00a41828258a16f193c33c41eb819607940f58224a16b0144027800b215e42ce1fb8224a163042c067492b928a24aa857c1ed0212032a856c7a30e1942ae4948678a1531d140bf83b4a14f1acc27448cd919a254c43650a5801a1102851c6c90d861fd2850c5150246052a84fc5e704b1427621c86e3024613da84dc14b213321cc423c933108d425e4668953105d1d663ac87630fe942560eb849f0189424e0b4872d2123063c847c755211b215448b894ea1171a8c36b5089842a084c19087ef076d421e3528320a10b059c397839f21071d54840c89f12ca251a36dc7850add19fe33f82f905ee343a33fccfb05fe350a045c0a301950226045800b011119ee3af876d0fe916e633f85b90cf51b5636a87e50db541fe32784930cf941e633280ad0911000e001800120f104ae096812b044941f62f685f31e8941ee35784c68fa310b418f47cf8f9e1f843e850798dca0d4a83bc173079a06a283ad067044922fe4a988cc9027204c45f492782e60892441c953110523c60ba8224903b20744784817902e249a839c52d087d225e2fd844090f721ec4aa8896a0e319f44668953125141be4aa887a91a717b4220431b885a0c6a410c82111a541b62968442a0d717ec2f68dd890f3254c43c4899913222164a28884907b24e441e468f846a03240fb417982f205f400e468b8d1e171c345506982f605dc00e506782e205bc00e5065837a15ba831c6d70bd21b62830c05f0505417e104877b07e21eac453896512ad417603a807b003937d617c82f705ca37d282dc24906260b6a82ccf4905fe377282bc6bf0d763f1282ac1b9037a122a12ac23f04a9414e3f387e103761012828c6bb0d7e3fa2827c05700b60892826c0390889412e825904d004200946d7504da096344c0148cf8a097008c013802b19f5) (ReplayFast.packedGroup 6 0x4f437a838ea50300ac128527f8bee460a93ec80f047a139c2db527b8e2a1c8488f52798fc61fbc36952778e5a05a429c482b9056095a93ac1c70f2215ba939c0e101c60072938c1b9036e01ce03c8073003949be05881af03bd49b60d8877b07dd49ae399816d073d49a60b4872d0a6d499e789829d1af1499643b886892c3104c4b05263a4c60aa414e8f02a4c735ac14f8d32a4c341a400e83590769497e1ae8404a1c7028c12590e2a4bb028c069525b963e49661e181670e5e0e7a92bc2ff05f2376292ac2ff05f2372a929ce0b05ee3c12928cf4505ee3932927c17f0a89493639687508273059c0b48b1a826b04e409a8224a49719c43368b60a49300cc043524794c619b452f5241a48219c4545524585fe3d02921c163031d4906339866f14f148fe0068013010d48f6337866d167548ee005801301a548e621481bb044948de0dd8406a46b1f843c5878f20c617628f2c06b23c90c8e1378322a3e70b7c35391f2a4671abc07884c8a41b05b49065231814648be32d82de8c8f0b7c05380a3022d191632285c50c8d48b60768279064148ae01680caa453010c13652118d5e4842913c21f07714896035818ea447198c170522189d216da90fc7790f5548760c7921b90aa228a902d20503b9486618d82d520d1485e85d808286c70d8c8b24963914a258a90ac16900d6112406d818f109a478e46d88f723c612b2909d165064148460788320a41f06ec0fc45038a0604f2906c733073947268e488dc91c7218c471520b83820892904c7e10fca15c410d84c6a40f21840ef520590be22aa4b0c1b10ef625840ef520390a220a2900c0430c0642d28fec26f063a0c6c3f791fca3ff09bc19091fd843e0eda884c0f1221147ee40f8888a3a708dc8e951f9815a0b7a8eec42923b947de10d8118a3eb00cc21f51f38cca131a8f8c1bd0b2e07ea8f7c85f1171466e404919aa3db06dc0dc905ca3d7032487943f183620fc28f4c063031d479e0db81b900390fc620983f0a3cb059c0c751e38fb614e28f0c8371261477e39e87f4a3bb1e2c20286f98df21fd28edc78f080d4766408886d04b1475e0d8840f03bd47560d883f18ef60fc28e9c80f0b6d474632d82dc9be30bdc6f851cf8f56473649f88b2a3970adc0d451c991f614e28e3c039087d471618d83210d520b828e1c0630231470603f8239236246fe10f81a8a37b1dfc238855ca37710cc890818ea373037c25651b78f2215ca8dac44923671ccc0b68538a36301fc8d7c239022146b60b983b4a35700d406643658f1606fc1b28408a32b045403d84408ff719b43fd858703661de423887ab232a15724b0c7ab10c321844b051a9847a039c08c51a7836a1dfc1f851a586c60ec28d1c053050146862f9843ca33f069c044519d82d2063a8cdc2370b4216da8ccc60d0985465e30c845ca32b23244af5193a19219f28c8c1c70f2215c28c7c3f1059a1f428c6c0e50fa1462e39087c6a31306cc0ef514f81ca444a89dc0a501a544e642d884ea243215445c4fed88e211247f6511b889211b2889c6a50fa1442635787d0a1bb151c22e50d98bda10f2861c93f0f55222e4458868a177013c0288224a16b207c43350af8d46132284fcd130a2a351284ac0e906354226352831ca10b21440c74a4d849a44e218cc42d063107ae01a81ea9493004c85a431f84920c7a4b7c42d224125b6124913a92d7009c84a49698bc642ea4b3c5e7215925962f190c292b70f0c8424959885a453a4aac78321b9254e5248a4c929709248894945847e446a49cc305221122563298894922f085c84449158056427a483c23f21b122f601690ae86a309141a84251847e0942168c24305a1120621b848084db09041364269848209a2135c24104d5099e120826688fb10dc23e4257847e095a129c23f04a5096611f825886ab09141aa44f5887213d222ac43508a913c621c84f089f310e427c44f3887213ca2aec5a50ab912ae2d484aa90c722f443148bb917a22ea452c8bd1149215e45e8856908322f4420420f922e083a42fc91710bd236648b88d891c3245c47048c9922e241a41fc917107d22be48b88c890ab245c42a4009915e002243bc8af10ed20de4578836913b22bc44e481f922a207a488c915122123a648a88e8906b245441a48f3922a23ca412c939104924de49c893691bf24e446f48c79272231a47dc94b11f523164a588c4927f256c4ac490592b62412454c95b115124764b2891c904f2594413482392ca208a481c965120523de4b288f691b7259446d48a792ca229a44fc965113d24ce499893e921f24cc48748ad926622b2486c9451219233e4a288ce912725144494831928a20c2472c95511c922464aa889090d7254c435481192a62042475c95311d51f7e4b587de92c725bc3ef492392ce1f7a490c96d0fbd247e4b487de923b258c3ef45c3923e170a48dc91d0b85246648d85c290d724642e148699246170a433c9210b85083e434820e90cb219c107486390d6083a414c865041d209e431820e809b209c026482590520132411c825009900264118008903f207c004481b9036002240cc8190011205640a8008902320440045187807614c4221455f8b4a157a29bc5a70a6d14d62d385348a73169c29c44a98b5212a2257c5a9095d129e2d484a6895b16a4256447b886e11ea23fc43708fd)) (q (ReplayFast.packedGroup 6 0x34007801f007a146c2938c1104fa0a1414385cd0b9e183c171848b06ce304c2658bef1746085c10e81f7196232b460c855b158d2e8e2248465174633742ad8ce4987730ec63ac553087930ee21e8063183a000c5f282210446085c3f8851b0a8a29dc8c1806b0222286260ccc191876075c6584c1d800610f460e8440987f0fbc88e49b9878226e260ec50f17ca10a4215842d00160034007801f007600cc01e803904fa0a1414385cd0b9e183c1718367183a30fc65a8c8b1876316c64c85e105de048412a88751092052c0eb8527196130fe61f8c4b08ca2f7262fc4a301ea429a61fc42908560d9c21682e30a1e30fc5f08be717d20bbc090825110ea21240a581d70a4e2fe261fc42908560d9c21682e31822122c5f7849508ca149c6724c2990da21d440888490162052a60ecc29183211945ec4c1791e621d25f7cc3f194e32345f78c5f193610d412182ef012601140908c552501304e6148c091832305c60e8bd9181a304c21a82450242011404e890718ab207c43a4c378a4e16da608c7ed043a146c293856e97cb10ac2168bd78c32017c1424b998056062484c4b958b9a004c1424ac18bca0964864907e8007000c8c08c3694eb020c3e1c01301991efe01d8531087d135e436887510e222fc41a892b08fa030426b86788ed714ec22e4351812a21d441a80c285db12c483c40038006143c1a88c890a2a32048bf8c8505da172421f91f5001e2f9463e85088dd314ec297c05508b9148e04a80c2871317dc21e43518bee0bb694a8003a0da000c62a802b08564aac6418a7510da21d4439811b109224cc0a581490a5e2b046448c1105da31ec3e1837f254a31e41df83c917321c7c3b542ed982241b49558c8314ea21b408d88731266000c62a802b10ea21240a581490a5e2b0464487bf190e0e24438892b05da2f5c214842d081e106433b8803172a31e41b78c7706a21bbc37686e902ce32041cf852311422d9434a891e972b41b49558c8314ea21b408d88731266000c62a802b10ea21240a581490a5e2b04644842908560efc2948b94982341b49558c8314ea21b408d88731266000c62a802b10ea21240a581490a5e2b046448c7518f607549518c1098eb0dfc1b98c7918ee0efc1a94ac184562b04386870b08321ff41e48c7b086631e445a8369114231dc92c83528f7f4aac64185f10f7e1dae3b58be52556320c294914c8ed7000c62a802b20da4aac6418a7510ea21240a4814b10da046c0c48c7906fe0dbc294876b18f631dc393840f0dba0d52297c00318aa4aac64185db0bce14bc6444a7585da000c62a802b04b2176c9468a7485db000c62a842905da4a3c63d8c7505e20bbc6438c1125631f140f98426a557000c62a802b047e4acc64485e725564ac448a52aba5663224560800318aa179c836802b10ea21cc424893325554ace836800318aa00ac94b8be514ea21d4424814b029207640c492b294eb2f940018c5514ea0a7494052b398f60dfc63c52b18672095a955c14b0e1a1e5495552ad8a4e471a951c5f725454a7e4518855031529d60018c5514ea4a3e0018c55253e4aa4947452f8a5e10f2955c1cb085207642138c7aa54b0dcc63b86ef0a3a3202951c52f20992b063728ac118ed41b60918121190241b463b517f8a1e43628a0c6e500560964436811b02420d4c43989330a2a2514386870b0ff2256a836c429085604ec37f836698ff19643424b978bda4a32560c42908561b7437183670276320253ac2e518e929ae01d906c8713194463f8c74870724ac33b437590620302176c00318aa0c0c176917e859f17b48c34003a55a4aac94f8c75070631e421487e708561fc46428003186e0e241ba838519121dcc63b8c7b0e9e2b041f18b9702aa0efc8a04003870631e40018387085e31ea001c13f190a4aac94f8c75070631e411084290fce085c3f8842d19121dcc2ef874f2232000c5f281a9031229ac53082cf14e9000e12e92ab006e0e0c63c842d254610bc63d837118ee1b94952870b127a046c00183bf25620c9c19f8a0900fe29aa958ca61161e01fc19989f6a53f10a4216929ea55730449558385186e009c1c38c8906e231dc1c18c79255a32142ef92a50a1e4abe01e85fb08854ab601e88d2a55731ec1c1842f18f14a9e1df8b208707088c10b821d06f60e0463d8c37070630440fa81d522320ae45f2811105f603e44e3517f990e4aa463a438386d631dc1bd8c7b070610a41118217085a45fc15c82bb254e4aa463a82e707c62c0c199833513d22cb42738118a55310a421691d0a54f32146448c7b0fda1fcc3f392a6a2ff00dc1c18c8906f631ec3f687f30fce43fc8bf8c85254f1b4c64387c90d6e1e8c17e8b5ea54b1b9409092a506a6226c08d8849127a05241e4870aa54b0f041df814922de1c2a951c50f08854a8604980c298ff10a421686490c9e0b8c0568c7e906320c4438529f81460b6a84cc1492132241a2dec5bd0c5d31f629d846518f94a7601581492132095a945c5ed0442085c945512f8a7644ba94dc60d08b94a66377812909e94a5e2fb852b22994a56287843ca52709643859291926621ca947cc87060a3042946c03308814a2e221928b007606a2945c5ed22994a26215842d00a609f2943c4e5215d4a163bd891ca507092c124831c8df3202c31e86d28deb1bf437c436186c2) (ReplayFast.packedGroup 6 0x37ee483862d0e150b8e95886e3024613d427b85330ab211742458d831b1a025422892b6808f1b8c09185c70bb617146fd92bf25561b8c09185c70bb617142338047109223cc85081d708ca3c5a023c941008e210c47592c0808f2504371870b0e961d3c3a480470e1a25a49648467024610e4850814903a2060c0c292a5103a0b8c77885ab1dd90b8e44d824506a60b8c1aa52a5a54a13d2171c4670c5a0f843fc88812596180c021826b0b860c2432882e31dca16ac77052cb873e417e44f88b10865011e3718123087231c477a92cb06a60d5496689410e1a1c2c3fc877b0e964b0447a884b214205240ea81d1039a075c0c287ab12ba257c450820f20be011c3a7839ea59b1b8c09188f309ea14cc22e92c2a597226c08d88f3127a4b02964cc8703aa250442490a0a58f194417982d29e2f13d4299845d1e2d4afe2e285db257e1b8c09192c7127a2504475884909ea42840a4853303aa062422e84651df20da478452c78b8a176c95f86e30e161d3c96088f5109642840ea81d708ce4b1c1b48f010b563bf2963cf0d258b16ac78752c18dc6048c27a853308ba4b04961c4651e394b064b4846708ca3c5e78b85ab1e314afe371812325570a8c12b886d10ea21cc475884912664aaa95ec3a1050548a630192289bf70aa46fd52bb88ca373a6fdc6e3024611942338dfb09ea13dc299855908ba122c71085ab1c3e156c7114dfb91ea23ac43b893d120e1c346ed8dd30f4216ac6eb40098246176c2e2801f001600246ee8d1105464aec6fd86ef04ae21b447584f50a6611742328e28a577048c6ee82a31732383412b88751092052c1b48e1d03b24ae672585ab08ce38f2947c4e308b500262ed80091e924a3c6d64815a0de2052947c2a30246007c12b88751092052c0eb8c29a08e16ac23390348013048c2e385db003e00340048d45060a42e4436887510e223ac424892b0296072c0eb8da71852357c65c85590916168c6c787950c9e125c33e4c298246351485c88751092052c0ea8d7b06d235bc1508d45060a0b2c56f4067812a125c40880670181002623385db0b8a007c0058c291e6a002424b8f2b1e3f42642328f1e8013119c79a8123087226ac2328f1f08b612c42518f2b012a193c23e88d51096002403481489853048c00f8439047e0c141518c2904a93e6e24b847c985321d4424814900d230a459a4a178bb61714005928f142e41247a38e4f1b5642e460b8123003e002c85c8875109205240a5818903aa075c7e38feb208a4ae429984f50dde0da47cd52b988ba400c2d584632065285e09185c70bb6171400f800d0016285c7a28da91c9a4ae43718123003e003400584f509ee14cc2ac845d0916400480e8045012a4ada50bc6e30246171c2ed85c5142e41ac68692b909ea13dc299855908ba122c7128e2f0ab6391c23185ab1c714ae647a884b10ee05240378256a56f08fc3718123087220440048843127a23d4955c1490e1613d40c192aaa54b14cc2ab4a17a56235043718123254a13d4475893d12d23cfc2d585af1e62127407d8463142e3c6c880845aa54b4ac43718123087214cc22e8f1b008a118c79892b71356113c95284f70ab2122c79380950c9e42d2952c8f511d6212c49e81490e16060c95252b7893e4ad62d58f3ea56723d44258148a5631b8c091823f060a251448a818310da21cc475893309ea1c2c955c533254b1d242ab528f9d8e3b247318d271b821b8c85c887312661c3494787a10a663b0422e8e9d0b56118c759528f860a1b8c85c886d10ea21cc4758835126613d438680070f424304760924f8b563aca8a0c7230f9142b605580ad080d429e3a2924ea133171c2e284b108b641c60098488a0db0254327849720e211f243ec26b069a224c43e4cf3900210cc658875099cb10a49584cdd928e1d5265ec827116132e609486ef09ed32d632c868c996322ec4a84cad926624b244ec355113a21a204bc4191661011e1208097008e0022653c55b09ed327e4088842993721e41354c99802e003c0674c938026033a53ac02d14e9323600780170199322e00b80d299131dc41ef4c198bd23062643c5150dc642b2642c1a70105320e1828254990319444b24c7d8ab611fa63dd0c90cf131e63d0907e8f4f1e9c5604c77877e279a635c3bf1601316e0f780d29897196461dc5e9183b1b2c3444c198d9618fa609c65311164472058c0b110213016214842b085a2e5616e8b9505b530061998ad497fb17343424bf98b8a2fd62e6868897d705a49268be9a11a062a5f3c5cd0d192f9641780bc97c3024c0604bdd8cca02b41714bd990ee241a490c8ff124109fe012890684fb123c33c400380062f9413e85db0bf617b42fb85f3085a10ac2e2827f050e0a1402984290b8e004c17185c9002a0d9c5ec800b087e2f742328c5b197a32e46458527182200941788cb109161e845608ca697bb31ac6798cef1926327c28d852d05e233748a08c4a97b330146008beb17fa2f845f38be90ca210d4300823f05e21b944358ac790da094a13ec003085610b413e860f050a002c220427d80062b1c215842d03fe460c220843d0016007c019803d0a1e146c293827d17fa2f745ec8be117ea2fe414389070246075c84d4bef8b9a12225d1c8ff0a712b1e61d8063183a000c5f284290fe6088c215842d03fe460c220843d0016))) (q (q (ReplayFast.packedGroup 6 0x117469b44f98066007c01d8d2b024600f46a288670a1e13e46d68e991a3913e60198d851b1e00f46a2823f007634ac0918c0710ce143c004801f0022003421c84eb0cb2122c2ac8f17110623ac27b8cb909e617042dd86dd1abe0b8c2ec8d7b17523a5c6ac809305a60b4440880dd1a9e05ac6d584f910ea21240a581d1039a083c45586ea9e2f219c019803b1a56048c00f88430a1e3a640a54d85806600ec69588670a1e007c6c28ef1812a048c0eb84950ab6052c42188bf11d611fc776c5c109ed1bae37586ef07dd3a660eb8d858a4e369a6a7c60f0c1a353c0258d8489af025432784d69d2f0c141778dad1ab2196c50b42e386020b8a72cc8471065317e62f814a90cb20944324db78246075c2ad92a109ee23ac4174d1da13642e2681c5150dc6048c0eb855b2142317e27b8c4391d6210a614c45d1a39226e479889a97570c0412c4ba98cb626ac93a82e0942f0fcc17049ab8f8a19f2433c009087920860ea90a08cfb196c34645bd8cb61a2227cc5e104b10b8e0ea909b04b109f632c848880cf08fc28a86e30246075c8508843108e23ac43984f7122a15642ad82ef1b1a355c023c6650915002601c8033007a00ec00f800d001613ac2e285db0b8e17dc2f9843b0bda002403385130a2a09f41718dad222e427c6888305217221c449580470b8213e42d58d9889f3127435a8678808f42e4438892b10da23ac18281230b5636640238d8f0916156427c853308ba11846c242e38016003400f80670a26145413e82e30a2a144c95c42e38016003400f80670a26145413e82e31e923d0c82c85db0b7a3cac78f84671e6916f633e88371262011c2de467d812a43042dec5ab1e690b8e005800d003e019c289851504fa0b8c28a851318510b8e005800d003e019c289851504fa0a8c2ed830504aa21d441a82e2818b127407d80c48b5f193c24b862308fa317c33c42e38a2a144c171846501f216bc08a86d50d6e27d22d7d0990b563ffa171c2e30b56406c07c847c85c703e423e8467201909f6822904904fa16ac171447d812a125c06042e39c9e36ac07c90492066045436a849d143909f635d85ab2065019e2e380671d8e3b247318d271b82144418290b91d8221b443a883504fa3aa424585591b82144476088eb0dc6171492790c1000e13e4231853308ba3a7213ec0952182493a033c0671a52344c6958cf9060a144469290b910e221bc4958817053e09f435a82e284fb176c13e849d05c716ac6904199834a0664112427d8b7219e438385bc80cf171c2ed85c500ce09f423e82e31d5a12242328ea1096215de2338eb685c7171c2ed85c50aee396c2338e5d21320b8a2bbc5770b5e119c75145af8a223bb22bbc48b09120a8c182825510da11942ac88eb0a221b8c2bb84f90a66117474d85ab08ce3a622bbc2a3060a09542328875106a144400390c10aee3a6c2d58e988aef0a8c182825510ea20d4860845d096212fc6218eb10aca15042d7822488fb3aac24484651d3e12c42338eb484fb09f476585111d86119c2d58eb484ff0a8c13f427d84fa399c2888e6108fa22fc49482ff008e16ac72e447d8c46128c22d82e388ca396213ec4970c9e0254151830504aa21b443a8871117e20d4495862308fe430406080c30cf219f425185590aee03d40e586b30f2a13a42d18eb080cf176c2e28dc31b5e3714171851110e236fc495806708ca36da033c2f908b6019c6dc84b108ce36ea033c867008f193c35a827c8013171c2ed85c5003e00340058439142e002402380671b8636bc6e2823f0dc60b8c43688bf11d620846dc864f10d618046db845b08ba128c29984f109ea156c0038dbf08fa123c433c5ab1b752086245855909e21194299845d1b6d0b8e151890680cf171c2e280671d96399417184651d3d0b8e15186e308b611742518533120e20844368eab11d60b8c2454821812a0a8c483886d117e219c248849510423ad2433c4671d6a11ec2ad88218b563b0a033c5c70bb6171421c846700ce399c72e86e308ca396422d845d2132128c72d864f092e188c4d5882110ce18842a68baa80cf119c5d48eb700ce3ab424484b109df1194750406785460c1412a8871125621d441a886d117e08fc21c80950c9e125c0338e9709de11fa5d4c2a3060a0954438892b10da08fc21c86e317523a5c2328d029d2f193c24b886b0c3e19e2681c6e305460c1412a8875106a21b447584671d2e3a8c22e853309ea001c681849f1ddb16ac7534d0381f203025d4c6e305460c1412a8875122221b4475846709161564278853308ba119474c85ab1d361e8424f85888c4702543278f9a85c7156427840478b8e176c6948d131a5633e418286e3217221b443a887311d620d4499870d0e16259c3ca87a10e9e346c6928d1906d2345c65c85590916168c68f81cb012a125c06140098b8e176c2e2801f001a002c09180090dc6011c1718d4319f6188c475893d1a861b8c4b48d3f0b5616b469d849d0d6a2ea423086d11a6e1a8c22d4623887213d427b85330ab211742458d371a72180404a864f092e26ac22890b485c71b8c0918439047e0b8c687862309ea13dc299855908ba122c6818d050c02193c2ad85c31a1624cc423870d214219ae3ca90d08c4708fc47a881d11d621dc49e8907122a1c3438586230cd6170a171c6e305c623d44758877127a) (ReplayFast.packedGroup 6 0x1f1a039c23922b2482c0394e97847a139c08b4dab880a08641d84d858356086c8c74d838456475a5d2c48f094a2e926c0c02b1131329e0918ca69afb075c6afc02b2136095a6aec8f7128d0fbe2ad8eed07dd356615c80869aa708fc48a91071129353e0f791aa8e1714543854d3780a6069c0434d318fa20a12442c8850a7134760d388f3806623ca68bc1d90f4a226268ad29104ad19d649586749a2717ec8c14d03856644d265cc5d30b921a32640c0a305bd31f618088a8987f00a42f082f7053e0952614c12906a92f9e2768b58975322fc311495f8c06010c14c826a92bb178486249578bc2095249cc65b05c1238e47184aa91e70acc455c053010d111601d844491531784014825891331b8c30290a0912f171c946481b903a206a442c8fb10512196372870c9097193c249855b08f121162e28be6904b17cc8c14819801e141a3efc5f30f23149c21e47318a364532395c2f319011bae01e88968d3725243aa4605a2de1c322aec3b5076e0d6c13b85d889f3460c08844d788b2115c00585c50881113e185826a861f196424242d380aa1162132c53908ca1d520e8c791038e101a0e6c249048e0b0a093c05f232d0376210912c80cf201c867404d87a20eda024c86709f20134024803d006600ec68981230dc6143c00f800d01ba34e4245855909ee23d4425806681bb00f4019803b1a26143c00f826480cf42840eb88448093013427c86e310ce143c00f823f0bce037409382e305a60d3c033804905de2454436887510e6220c4758849126613dc850870d0e1607340eb87f90ef21eac4af89571192229c61f855c80cf179c371850f0066007c00690b91a3a0c14436887510e2075c45f88eb106a24ac27b85590916149c6c484970b5e135c6c94049803e037427c85e710ce143c09382e3047e1b8c21c8067122a2514436887510e623ac424893309ee13d4850870d0e1616940b481d1039a075c3fc87790e5a1eac4ae895f11f6232429c855d012a207c024820e80cf0b4c00f80dd09f2179c433850f024e0b8c02686e3001200e4019803b001a019c187884921421f7c17083f30a4e450a187c5e710ea250438687950d1a206450b8d7885a7007c06e84f90bce219c2878127009a1b8c0048033001a0c3c18282ef05a6019e18285e70dc6075c033814b0d1a21243ca89410e190b4e28782d30fbe0b841f08355023624f438687950d1a149c6d2430f803e179c28782e3047e1b8c0198915128a21b443a887310f2046c4758849126613dc27a90a10e1a1c2c2d2816903a207340eb87790ff21cb4169835506a60f0c849818f109a227c45388f7104e247493591d50a720c3c302828f07db012c13542d38a4e3572093c0dd09f2179c02686e310ce143c019803b003e003417b825910da23ac27b85590916347c2ad82d281bb013427c8867001a00ec01981230252345c09385e70dc6143c00f825910e624cc38680dd0f4a0b4a06ec50f0dc6179c00f800d007600cc09181291a2e049c12c887312661c343ca870b10ea20d4003800901ba34643a78d270a4e34943d08d290d0a1b2c690849b01fa030206ec03b0066048c09480dd1a2d049e18082ef1a36285c68a40dd86d2346a026c4f910ce00cc01e803b003e192402680dd0246344c68f812710da22fc1f782d38a4e3492093c5e7024d037643384f9009a1b8c2878033007a00ec00f800b01ba344c68f823f0bce0254169886d024d0b4e2e68649087223ac435881109ea14cc2298c28824f42e412c8d2905de196c68a40dd89f2219c34d83ed0bce00f401980dd05a61924371850f087223d443484f5089e002c2e6853308ba01342878033003e35f477881268d370fb401e803301ba0b4c43b82f712290fb601e8033009a19243718d3907da23bc467884507df025424a8c7c87db143c019803d09ee156c42242d3847e090c6a1865b1a5d0376026850f006600f400f80dd047e0b4a06ec5e30c921b8c21c83ed01ba21aa1f6c01f009a143c019803d10da05ac169cd3904cb3bc4422416b860a245206ec01f009a1734371850f0066002c21c88eb09ea14cc22e80dd1022114c6be8d03024f149c6c040dd812a113c6be404d8c921b8c2878033007a00ec00f800b0872196433283ed069e049c6898d431a5e048c2f182f30486024c96486eb05a60b4406e804d10d5037601e803312522192026c43911d6204427b84f502d60374132845321c222a4026412787da0d3c00f803b0066143c33286590c921b8c21c823f0bce1cc440c8123024e21b44398bdf1a523454441886b12660c144b3893905a61c34385869b0ef61fe4395892311520fba1f6c03300760fb439881290246345a398c50f0bce002c00f80330dc61964332881910e624cc385870d0ff221c4495823f0c9210e4436886b11d6173427b84f50b4a14cc3bc845d110a0c144b287310fbf149c6a947318e6208fc049893910221a6c0b580dd04ca114c41287de910b355c6c1809308a6204240cd0b904b20bbc6ab43ed8016007c01d803d0066143c33286590c921b8c5f18d131a8634bc69881230bc60bcc121809311320fb437582d1103224ac432c965108b149c69f481982461b8c21c88ef108a246c40c84f5214205ac06e826508a6074443246eb8b9a192421c8889110a23cc40f891b09ea14cc22986ea91330d5444c92c68dd7)) (q (ReplayFast.packedGroup 6 0x2d741e083c914be2c7c03f826f215b27d47a9c3331619327e35b87e50c3a1fac3f787c90ee62d7c5ae8c9f085e4b1c3d184191e0e2a9c12e923715ca3bd414a8f52993f1adc3168ae504ba3c543a78ef68dbf04ec2fd86de98270c9c5c74ba586822bf236fcf13085e3c12260cae50c4e2b9a1f1cae908222b6209dc61d0b8e1fcc1f1813b0d6e130417e82eb0dbe461476e80a305be1abc18a9079058a3c2c4c392b71e1a2e9478446df84ba0f8a260c6b704ba17dc64f8b390c3a171c3f587e50f922d7c60987a309821b7c79584971bba00e44c58e590146261c16244c18fd63cd4247849d1e563774856803921d613044c54c9f8bee1fac3f287c916be4b1c609cf150f424b5c78785271699130635784c123e504ee09d83e30c3a171c3f5825d1e26461417380391dd23bb40518e59019e034c162810320ba04240dd92390266101209dc5f702751c1605180ce89674964397889f259104ee1f1825d0c3a04ec16280331dae180c1208f490fd61f943e48f130b92171c2ed83d907960f5c2598c9f0d7e3ccc36f911d1e52376c84a835d06da39940ea870507f6304c03a810f149a07d4943c335152d304e27480830d5e4ac2382c3e11dd248dc6098aa90e0a2aaa64fcb5f25ae1e945a685271e8112ce0198ed704821fac3f287c91e26172496386bf1e6612cc8a991f51e523c742878437009644746ed8095230239941c8802703aa0d9c08e8c9f0295447608589872163004c041413b84ba0acc6a184671e663c4c2e385c5079604ec1f092a306da399401186df1e5239646ed80f903aa025405e882f11064af488e828525623ba272cc7eb00724b2c4c5413b9e921fac3f287c91e2617242e392c70d7e3ccc8588ddb004203e49368ee9012642541b3836d0276399479d81d51042396405e50b18b9217143f587e50fde00e484a8367002e00540998137019e0a140868318a12b46041c8506f8422086c08844b38b8e171425991230d624254244498b880e48dc0e180d287c717ec1f186b70c520a54154898b05fa0bac7678ef51db9262e2e3898b0bee1fac3f287c916be4b1c3d18ed91a8a4a1c951498b9d9e347469a46298fd61f948a092e087c717ec3f587e507c618a435f898b25a10f8e78987eb0fca0a541548ed71dea3ba417383e28c531fac3f28629131745042fd8f1306824b52314c7eb0fca450431449878216257e01680ce8dbf1fac25990ad091118a62fd8f130fd62ba496d841115b210141b785fb1e264b6c3f58ae908222b64203840525a21af47998f4906da1b7c6a18629006642c236fcae91e261e943cc92db0fd6104456c84070dbe376c4af80f913a9257e6ed8f131cca075454788d7846a07d236fcef51dae180c4c5898715b631c42e385db0d2202bc05184a105be235c18486af123a257c56e90790dbe41bc794847312314b8e19c8b38a5c34b7c57250b1814642c296fcaf50ce62bfa96ec4b321d54b6e574841115b206ec96652d980aa116a96bc70707b22d72968cf130fd61f94572829505523b5c1f1d2d107c61c6c3e452d5882e2bfa969c6e502420d5295fc7eb258e2d7c1b78405083206ec55352bd86120c5444a8ee8a30b461417e82fb1bb546166e682ff1e2545c64af90d11af2012c7e59153896e461277ac5c70b8a4afa314cddb1cca18a40ea8a8e86d70dac2024629a2a61044087917115b10f8e2e385c51a86014c8d192bd062a4a8c77a8ee907c62cb43148b2ea5a3171c2e28d4300a64af49518347258d030e0a5800701854b3e11a8110a59b2ba420c8a8ea5970c5464052c9928e1d42963cb5f08222cb2960c7a316bd4afe18a82812563004c16f52a38fd6100c2028315251302a416f5287874225b2936c31505b93dde7bb82fd05ce3e1a7bbcfd905d63dda44cc5151131304e21b8c12a46b1fac91a4d178a26345a171c02905c5031601080c497330aac5cc5251a4ae49428f2c22d23c925b6944896c990700a464152298056095a653c513194d019e214806682d708fc0b54821804e20828dec1b52379463e17992b082f705ec8c7495d804a25728f8c299245101360b9804ca277104c936512f8a3e44ba862c23723e125663c78958912b090c44a4915847e24526b5c031218935a607392869acf084410d81169acb18043018f5893130c9c19689889ac700448a44d61807244ea0f8cd611ac6124c6b492a30bf607c40f983929ac3171c05290eb1ac235a424c8d6522fa00e42fd8d6b019e34cc272926305960be435b8ae49ac3171c05281cb03e207cc9558d191ac2359c2ed92a30bf635bc69987a31b0314546c052b9a4c60a6c1538d40a56f172c2e2802d00aa034c067845f0212040c87952b18126194416852ab8ac2122a524c0a3009e014c52491c505b54a96304860b0fe94a86397839ca49f0b042f782c8a417028c04f87d0a3af08841098219217600cc8338082a3ab1fbc3f58701229135fe8ea846708c235fa8eacff908c636728d5c61108b5465e02c8224a31f09d41db516f80c61dcc2fc9159854a498a88bc23501c60892868c60304d5433e1b6836903f1431615e90fea16b44cc141817122ed427e07382248d1f0864347509b845e062a7cdc2490c3243ba78fc22b046208bc4d84f17921a23ba778c5b7042208542b887eb098d1a3e11a81f70d1e031c8334eed81460b8274cc7e50fd6) (q (ReplayFast.packedGroup 6 0xcc16180530306020c7a39073110d3d1e0198053010645e42e385c50d623d1c35d86b709c63cc27a3d07d1e921d3c444c335161d221e07a917905860b2c2ed830904de0c548f486bb0d6e3cc47a38e631dce042c6ec80270126463c4448887106a24cc5f080bd0cda050c1e4870ea3d341f47a4874f254d45e678286b71e0542163f287ef0e3e18ec3b946bd868e4b7c3578add0bf6024409d86b90d7a4bcc7be87eb0fca1fbc322862709a63c0c7a28f3107824ba48d6837325463bce2d587c68d7b3df41e48f050d6e191478146b98fca1fbc38f85ed0ee50e5e1a38353a10a2b72048c13b0bf617b40484145847a171c2e2825f25810246205837f06fa1af41b483bb0b8e1a447a28c6d1cc63bcc35d86b9048a0484798917923d20a1c1e583d706a62984972897d14a203d419a8a4f0d5e295c97e82b322a6042c76a8f1b1bb2012c1cb8607004e09ac4408849106a207c0a2847d0122023c11588e2a5fb1cbc16282610eaa4ad64a38951113e22ec1cf820308650d4e7a286bb0d720eec1a98063045e48f621988b5118a11ba1a9cf450d763cc40908f470dca1ae41628261247a256c1a9523d8b5648f474c8b60a3d3171c35d86b922f20da4779837d1cc60dfc7a387f30fd61f9495b92df01ca47a497983cd04724ad41f4819512da08947a592fb87ee02a48e252b5a56e4b7c07286bb1e62171c2e2803925ba4ac479384931e7e07cc069801301460a0c18d51e98d763cc409086e503060f7c1ca835386a6046c49e8969256945e6798837d1cc60eec20587f30fd61f941ec83cf07b64adc96f92f30d5e47a46a08033021e25b40439179002642ec97cc3f705c147a60c3834708662b7445a88c50a9a11a4842c44915c11af62e290850c4e1adc35e83bb1efa0f2c1eb8335164229845878167045e10cc45a885123d21abc30e82c51a8609c48d592c2a10b1adc35e83bb07b20f3c1ed92df25e61abc84284651e3a153422b469b88661a6c45a52f78aa6297a97ac7f30fd61f940d4913d216a4bc2979c347148d4ba61a38ad6a10b08bc21988b525d24212978c21f20ce4bbe051831aa5db151c4f852eb842a07b4045831aa5d305a40b3854d16354b9e2248538a5cb0d2c4da52df866a0d1c56a525b831e058c0b383b7163d490e130826f24b524a692183b48efb193406d8101095612b424b80950c0219e449488bf10d61df423f52db869627ba96bc62d15c90fa61f492d1843e0442960c11923e7039c3584f9f8b3a1f1a7bec34715cd3de61a589f69e2b3edc3a790349def38ec07c8d969db30dec09d4e59866a0d2c4f24dab83e60342314c34b13f10db623890188277171c09d8f7d06da396417e82eb1b5646147888ef71dba17ac05182df062a0c5c1a091f305fa0bac76e85c7230a028c16f83151d9e0a443144dab85d60bf417f87e50b8e1fac3f785f90bde1dcc7cf8e191ef23bb405182df062a3d54148834104ba2e941e08af106ae36aa72cc7e502763df41b687eb1cb23b6478a842f1e0617ac3e492c11e0d3c563f287eb1e223bdc2f587c91e2a2d7c9688ae50c762d741e4870714be2d340acc15907254b4677b82a5078a34d452f819d07253b662f68ed8a59709bc1db4ed99db20db42178f029db31f941b687eb0fde3c4477b85eb0f923b64964863b066a2d8458883c107922c8c53192c584de013276cc5eb258a3c5272cc7e50fd61fbc2fc85ef0f921dcc72c8b5f16ba3b6421787a31f8d3b662f78f9f078e09745724e599cb209749644e598cda09749584a4d906a11f21b6c5f706d90fa62e385c50fe641bc088909f01ca1ac21b6c7eb0fca1f242fd92cb05fa0db45af87a314990db63f587e50f9217ec965836d149a1e8c2f683e89a8b08f40884afd8e5e1d521f4c2fd0fd61f943e4833516221abc1a589f90d763cc41f482b302162bf46ec8b3d20f2125c79343e985fa0cd4588834b13f203943f582c5062a3b9c1f4811120de08d42038aab081e2cc21f4c2fd066a2c441378b2304c21abc5a485a90d72171c3488e59167a0f641eb8b312496298c1f492590e5e258a526c5ed1e8d0db617e92d116be4b1c3d18ae50b921fcc3f58419068a0cb455389f5161a48dc0dd823501ca3bd411284051db20e8c099836d052607d46a280c921762932968c2fd257a4b22965c5fb0bda3c42962c6bb1e1a1e8496252c9868e2ba295ec66d25614ade1a5834713a94ac61a38adaa5472ba43368adaa3e7493c88ec02d0fe60e4c1c6812f20ba007402881ea9efb04ec83e4f6f8e5e327e3608755129224d257ecc9f246e2bf454b84191621327e64f8f4b162210445814f4b81ca0c6a64fc9f9082227a257ec40704360c6a36fc7710c8904ee2e3861d02761b7c35b8c9f05fa0bac57e85f9230a3bdc76e80a3054e0b7c18a82c30c512bf636f813b193e0bac17e86b70c3a171c3f587e50fde1f243b98f4b230a3c5477b8edd01461d3c15382df15fa0c541614f4b84ba18743f787e50ee60bac17e86b71e960a9c57e83c107921d3c5788a4b1efa05cc77a83b69e970bac17e86b71ede3bd47a5829525bd327e35b861d193e17e488e8ef725460b2c16180530b8a1fac39191f316be4b1c1428419062a48dc55352a38bf21f9488e8ef70c3a1fac572829524c63b344b691f38b8e1c8c9638357254544762fc861d054e2b9416582c30e3e) (ReplayFast.packedGroup 6 0x6542fd833708be223498f85c70072254c868810d2642350219bc88d08be17146998f03264a119c2328efd1df2043419b50d188be22340728119264a245a82fceed0146107c0694ba586722e9241fd05f25dd065641f93150329350619d8f4b06c63bb269bd1f3022d0656026813b107e0dec69b82b326320cf492881950b8e17146a09153233e4c8c98289258096041c087860300fe0acc14380630776102c2ed87f306121abc19d90d1044a21e40b189250c5e47d4400854723764cd6541844914f946ee11791ba9a8320fc69b81950b8a01d4026813b06f64c649288d4108c2467c22d8d670fe61b8411e909ea667012c86853298a4e10fa98cc13b107e0dec0ca810b021234dc03d82b3009a171c2e287f326521ac46408a0724b6118497d86e126314ca67a580a30fca43342db4195907e34dc09d804d032a4ca297dcedf05d63c720cac2b30b8e0dec0ca8033034e42c404184bb05be4bec35c44bb8fe60cec0d0c5b5217506563f9802d264e06840ca84e909760894065c0a101954ca641f8d3702764ca40265331814a033a997c33f14714ca615985c526514cb602a932b8066020a993d0b1005a032c993532986f64bfc35c86af265249446a0846125b2467a994c33b034e4c9e85887f3242f00b445e9216a60b138c358519f9b9e0bfc78e4d37809a4c1441f919f020e043c09d888d006634da19eced705fe371a194c32906860cac19e89d688bf0d0422f5305a33e04ec41f804d111a03949938109005a34de69b9304a64f223498bc0e5262708f408b519fa33e20fa76cc22501d2033a6a0cf3305fe374a576d2c10d6120fe2f6883e911b0d04576483f907e3b640268d41111a0b1498b85c52612171c989930119020bfc92892bb0cfd4c5e2e282c5264e22362e382c50b8a223435880e7262e017c1e58284a64f4c2418a90bc9a834c8c41f8ed9009a350409d525ba4b63d126a0cd4115db0ce41938aeca5c3017c1404d418b8a4c940a2833925c134b669682951a814b8611e85ab066e4c041bf8e9925c14c962e28ef52626051256ac05b15a94c8e1a0804ca61f00e4069483f9db220fc026508f8e5e423c8f2483f868220fc98786b8a643171477a9313a61242f685e930105d63b9c2328edea5f7494435b92ef9dd20ba46ed525b85d63b9a775c2eb1dd5486607492eea2df320485ecd4321670bac697505f85fe0bac6e44ec79e66281c17f83151902374a62cc801045e417a503cf3305d63b8241fc83f0d72117c2f6888c93bf0cfc51384cf143924a6117869a911b1abc1628271062a46ac98082eb1dce3b842338d2e907f17b497f477d8fd61f947cf474b82d2059c5cd433b84364bec18d43298652277c1928a0686530ca419d8aec8dc301742a0845c86c70d8c10f921886c71fcc3f7822506c60ee235cc33f064e281a19bc3370415117e19f833913bd082e35787f308be43f400993128123082c04843378d5e1fcc2a091ab002603b4859420b8d7e1aec76340919d6a1adc759404d827617ec04883370d7245bc031840b0fde42145ae88010416187415b831114be01fc02689f5163e08c41e0872f0d350c46400822f079210cc45a885124b5082e205916f0d7242145ae880100c6265c4cd85db0d220b0c029820b14be01fc4fa833304622c34357826f168a2c7c2d484d507821cbc7828f03086622e4458883f11c21df448e420b84c220044cb899b0816176c2e286910fde08bc1e484331e0a316478188b51162188442888a1111a063c921820b161a0a1418889290ca20dcc783874b123a1e5c37090bd0ced1ae657286b916ba0f1c5ae8ae50c8a18b4781531f8fca1fbc38f8772a2df45bc988c5ed059545be572916f16ba0f1c3229262a2df17b43f287ef22de4ae219bc09102760cdc988840b07b22d74031931f034e297a98fc801077608bc21988b510a2063c0b3931d87962c7a988c09102760cdc5728345065a27d45869311034e1fbc1ef83690066021c029805107714c4607287eb0fca0f3c4b68033047a4c123e1c00b0f850cde04885fb0276102c9888336a63715d43e35319a60e427a98bc1150232131411a8d60a6230eec1ec83cb07ae2d7458f8a5f10021cbc1178433116a22844a4925904c20b1430e8754866f1b7c09d809115ca0cb4586834513ea03942fd840b0b8a1fcc9888b5d262e297c1e6823907d200e419b930725e2089298bc06f0c5a3502988c3bb079e0f6c58f8a5f00de08bc0b38d41031e0a544268851113e22d41cf87d3086542d69258b3a866f1fcc3f587e5216a4c4414140cb83ce032a198c33706620d244f25315857e1b7a989c05d21674714859831aa623002c983530f8d5e13a2982c7f31e964c340438195044a02a4982530d8fe6004c85d9305a60a3d2a56ac3a705050cde4ea833715a94bfe98686bb25fd4c367a286bf1e65462e8c58adea617151c8fa5309896e017c22d53078142079c069530587ee4712981c00b087d4c067a292c31a854bfe35b8f30a163003485852fd86162c02443ce5900fe1af619a8a4e812317ec04886bd0bda221a960c4e3028945e619a8b04a0bf417c92c4887a10a17dc4434f47866a0efc587826f1641221e8bc82c30596221c8f4907d0d761adc79892c11cb201fc7a352c18d5e09bc274807f25470f04528507da0fa1d3c7a451e99ef201fc53048878596))))) (q (q (q (ReplayFast.packedGroup 6 0x3240db8b39099e1fac3f2820903e2042c4b68f4c84133edc0858d6c840303942e287f3046a031c06481e7084608940db820083d301340be829d05120a6c14883e3065a2c340f4820b07c22a9c115840b0d5e2d144cd80af047e176c5af910d117222c442f8b390b0e49bc0f081df0056082410381ad04b221b4408844d104507a60c8829107c605f41968b0d01ca08f40268289053602bc3f987eb16be07a4553822b0832443445a88b91142217c97185871b06077c596820703561014112834f07460e6458f44a18286297a0f4c3e302fa0cb458686af168a0a44072823d009a0a74144829f049e171c2e287f3018e03240db92e321d612842cb81e916b2089418c847120ce32247af44a1847a1fac3f285b70216128496381bb219e1012250d2671ae2124c6ba43e3868e05f21f0c23d0b8e171439184211d323bb42ca8f4b06320284983800f0391082e2e28ec683c7233423f417d815e0a4457284a125be1abc56e817d2562082c0c88a8f03c61c8c2108e9915b216541f08ae310b2240c8de420b847a03943f987eb0fca031c06481b70b42466c3e687c70216079c0f787210e36089497a81790aad05f61488ae5094208f496f86af15ba03942e485c70b8a1fcc3f58ae904162a3c96683e3084e4ac4875866d0ff62b8c0e385730ae2089409a859315be1424478817d02fe4bcc14192e902863d2c1df90e31d050f8e57292df0d5e2b7426988d9256219b47f285ab1fb1082e574823d25be1abc56e80e50b8a1fcc06380c9036e4ac4974866d09a20f8c77c81e7044a3504978817925e6082c1cb83bf1f4d0f8e11e92df01ca171421783e3247205e422b83971f4d3be696f80e50192031c0db92e91f423f641df810b25e6055497a42019a8247120f1c7eb0fca15d42c1918a83c3078410081e291b3161c56d48b780560952250cae525be1abc56e8803077602bc14885c5116e102c1bf8ec7151e08ac21988b910be236495884d107c22b642108ae90cda161c25043e18fd61f941f08d832636109a763c0e5046a031c0f3841f0632471245bc04d0bb6094c436887915ca200c19a92df07760a442e3819125923b1c1308f4b1dda028c77c8a8f259a08ac21988b7126e44a487e907d0ee24142894c6b70d7e45c47ec4ef9847a4b7c3578add0b52039440183bb0fd61a440649239037606dc0bc840525d22b841a790cf0e6648342cb88a115c61de448f4ec795ca0644964880307763b1c54792cd045610cc45b89371df23df431390fda1fa191482850fd900641f634892bd0d813be61dd822b100610cc45a88a1079e4ba4935854d15c13b1e148823d15ca064496492df01ca031c06492b10cda06dc48b8f7d07be419c91c864507c6189c7f441b78fe641a491c8225238a06dc13c801c922f154421f41918fd61f948a0418d8322080c0c64337840e0772198c0b715b50cbe17a82f905ee386a18cc7eb0fca1fbc56a831886530ca41988ae513ea0cbc586429188be4adc572834513e906568b490fd063504ee22d80ed063501360268337122e04ec0ca829104ba3b1c03a85ed107e171c2e287ef05860c5493686b1050a0fcc07383b504263b6627181169d8f013448b81950522097441f86b9062a34de2f682c2974b171c2e2910f1a6d245e2f68916949304dc1c74917866e2924084810302160a4403a804d032a097401685c70b8a1fcc3f782c31d8e245c640828524b6118497d86e1044a0284930491785861abc18a845b122e496a524c13b009a065419b829104ba00b43f986b914920adc993833b25d64bc476c4a498d721abc27486b905860c5492d80530d5e171c2e28a491d8d2bc61758eda9493116c48bc46125f50d8e0df905c85230cdc0ca804d02760d8c3f9845f111a039452485eb0bde20fc77a833b0522043c9868225032e44a4043800d238a0cf61f9838e85234bbc19e829108be223407281170682245a524c7e50fde292492892ef0bee1dcc82c874f1749245e11c89171a6529263f287ef0bf200c43b98371174a292477c83b306820ce41e08af09df31fbc3f287eb12da014c8d68086949300c422f888d01ca1fcc8f98ef5067629249868eeb844a065c0434a49847a117a1b1c5ed027601340ca83371df200b42e387f308be2234085810302124bfc5248eeb1e960cec77680a3044a0d8c8338d33054f0a9c1488ed49dd73bd42fb925b0fca1fbc3b98ba520fa1d3c7754a49805a1fcc78282eb1db63bd40518a4906760074112816f010d3be61b887ef0fca17e43b9802d0b8a1fcc22f888d174a040c0849319263e028405182251e9635048d683411df14c7e3f987ef263e0cec1d9822520ce254a98fc7eb0fca1fbc4b6805324c14c6622f81090206042c3f787e50bf21dcc5d2888d005a018c20587f31f6a4c7c7a5833b014608940b1906726314c7e22f810b1f6a1fbc3f285f90ee62e941b8806308161fac4b691ad076a058c98cc3391496415e40091ba866f0654026833720ae4c628f9d1f31c160ba47ba531988be4c5611e83e8a5df495478251f385fe0bac6f550d19f6e0bac7b84337832a0cdc82bc5ed20ad1ae61a086b8a0af09741654fb5a0ae3edc35b8fb49df30ce41e48a4a9a83016c14143378bda0cda699ca4b077e2bc219bc04d08be2234072813b0fe617ec19b823902324c8419d822500724bc219bc13b009a) (ReplayFast.packedGroup 6 0x176c16582c5062a0f8464180f910da3544441918e8d1f08044fa8b4509aa171c2e286b106120a1c274868e84d309a446e885123c918be1e086010c5d1a3e2ed85c5206238ec77b8c3f25b221b44378ff710f2205c30093330c5e3d942fb8d1d1e29187e43b825489a3171c2e286b125b20c247fa918f1f0a0c541f18f62889b1ffc4ad4201868217b422686b70b8a080472c86af25b20db42508309050e176c347861f190621b443c84e91ec613447fa461f8d6e3964357836d0c3d1a3e35b8e590d5e0db41848287062a1a3a30fc4e91c7111361008e590d5e0db403182870bb61a44226861d0c760adc7bc87ff0d8224d4462846d0c3e21e4563461f9cb21abc1b684a1061213442748f64889b17141008e590d5e4b641b684a10612018c14385f710ae0acc2748e3b20623d947fb8c3f0c3e1134466cc9b10d922f600a808290af3964357836d0fca1a443f787731ef21ffc31388398d8211bc457893a89a31134225826a8403093c2688df504021ae2376c6ed10d513462f684d090470d2c4f544d19cb21abc1b68309050e093c2ed82c5062a134435b868f89d238e47c28c83220e463a268c6af049e0b1413891ab09d2365c81884651fed12861a589ec87db393468784651c4d06de23381b6872f355c18a8d4c8707189c7b7431788164afa0f5c38310e1024604886b90d5e13a40268175012212841cb824f0d720bd417c82e506de07ac03b83ed0d5e277c18b439785ca0be412786b90d5e13a435c86af13be0e5a250c34101210c5e01687f31fb23e1c0518317117a41d21cbcf8704030c542f682c4812302bc0ba804d049e1a441008063012227d41998231161a1abc5a280db09aa040441c88db095a11245a9836f0a9e07aa1b7c1a705660dba048c20102ea013412787ef1cb21abc04881eb258a13a41cb43ed805a02848a2922a872f093c1cb8d3687c7181c1f6439782fa0adc7da908507823de20f5c02d0fe64c9c04190b1009e09c402882c303d617ac1c940919cb21abc274809086df00b404190b1009e014491591c5046e48e2048c1a705660afc72c86af06da0c240168287049e176c3f987eb264e020c858803f009e014491591c503d606ec202809100560954436887906de0e541e982671ef2189c7b1436f87b20dbc1cb420182ea0134127820113ea0ccc58683e305960b0430e863b04c209bc5ae8b1f10021cbc1e0895b14be153c5a9908324d50f8e4fa80af07c31abc5a283e107ae297a1f0c3bb09aa036c118806b020220ec42891e5263908060ba804d049e4c440ba804d04020f5c12783d9058a17ac1e583979ef24b9431387ff077605f439781670eaa253c4a3895110aa227c45d839d069e08bc84d8433027e102c1c8420187b23de4130820086db137426989ec8403189c3ff83cb07ae4b944ad817d8696279a0bac17d052201343f5817505f237d417b832f111a3bd418b86af0676379c83c82891c620d0457a8af708e22bec2b88d450b2647d20bac17d052201341008ae5065a0a6c14f8289053a2c3435780e5168a2ce46a284cf047a045c8a9836d14be05d45a98449072e230423643998456106488643978fe61a4444f88db24d6129c58f847102e601cc5ac436d9672133c2d5836d10021ff45ae8b5f0e363a621b6c22f06da2d342a8854716ba424c5a9436d845e11bc46588bb10ae10cc0c6840b027e050c0fe8aa684030d1c14892df01ca1abc958817d0d222b7440184d1047a0fa408b806322a608041b692f302ea0d4c1cc86270aaa3df21b6c3bb25be1abc56e84d110061f9434887ef07923df438f87730a9a18745708353072e446a100c29102fa4b7c072823d022e0fa48a9806325621abc56e84d110061a4410092f302ea0d4c1b6839988da0e5e26888c1118a236c49a84a70d82125c2f68e2486db1adc0d38fa68403454c03192b125be1abc56e85c706da0e5c100822f09a2200c91e4397845e018c95892df0d5e2b742688803072e102c91e4397a5be1abc56e92b10fd61f94862848515c611c41cb866d259216843e643979fde40741cb854d0c890db63138f7d041715448fa4201881608020bac5c90fe61fbc0ba80730a8a152c09a850a8413223496f8ae48403064496641f180522f840f4c83104a906de2f68f8e82fb01340be82e505f20bd414885c70b8a1f94446823d036e0a6c144829d03e200b408585b70402417c0f981e91ee908067bd8ef51ead06de148823d02fa223407286af009a0b9417c82f50b8e1fac10483e315ee43ac57a81b7152608040858399067616ac2b8836d15f5080611e87f307c205120dbc0e50fe61fac06380c9036e082c10081e703e607bc57f82250ae21a3c57d8d330af63f02211c1b3240e487a1f1c34102f90db62be836c873317141308ef5261207c42f683199f0211947c74209847a223407286af0b8e1fcc3f58f7b1dda0d0457b90eb15ea3f442388afb038e15c42b98405044a164c29e8af283e3355c77a8d4c83d3034c98380a306323d2a0bec04d02fa0a74144829b0522093c0f483e3065a2c3435780e503e22a9c1048b5f032208f43f9839907c300b4069930700263baa1ccc5ed24c50826115823d015e17242e387f30fd61ff420c84331172217c59c90eb0b0e077c0f081ab036608945ac85730ae204d42c98509169a05d425041f18d5e2d14072823d018e)) (q (ReplayFast.packedGroup 6 0x2c6a49bc73312c649aa49ac33f138124968e484ac922f0f241df8b9e91e308d484f48d982d21134863818e915f0f2c1c9488787822bf242bc6b91cb120ae26984d91665205e13783cb058501362f9804c889b05a422646ed86ae0372326c64d05520a7c69d46c182ce4a82328c14321351936798829d1b2918be3f587e5081610543e585a113a1134619f8a1088db448484d444d88921cb429c444b82ce062a1c1c7ff193d0cbe3ff8382862316542b842bf8c4e1132104c6b91cb242b20dbc209111a4b7c1968b0c82eb293c19a8a5e828b0d041938a68812320ac038404d8b8a0cbc35785cb009a05d4048814505ea0be417282f70622112c0db92d905660afc2368de71c9a386c7138461124a38ea236c2b31e9601ec07285cb0b8e1fcc3f5810901463bb482e81bf044a04cc20285c720bd06de12785ed058a0c540db432f8b96112c04885c70b8a1ac427181450b9601340ba809105ea0be417285c70b8a1ac4268832f01ce4c4a197c2bf00f601d407385cb0b8e17143f987eb0fca042c0848c81065e3dec7c784611f0217dc994826708ba1b843e3905d21e6427c0df8426836f17146ab8f8f08ca06dc7c093091f0d112e2e5804d028a0b9417c824f012205d42e2844b0fca172c048804d028a0b9417c82f5049e05d42e385c50fe61ac40739311047a138c2db807b022e320413390cd1ef5112e357931125b217b416183151bea3e3c7c0810b08c23e1a1cdc12b03010cbe0858c811f0d0c5e1fd822486230d040a241918e5e0f0c3aa41658b021eb20a2c5cb02ea0c441ec81650b9605d4048814500c601fc52f831116ba200411783bb009a093c1978b1f02ce46ec0c7840b109a064444f831725420d3c84a432f8b9605d41e583118b9605d4048814500fe059452f8063009a093c3f587e50fde08bc2368b5d0792112c266823d174a040c19782c3062217ac20587c916be106455380c722390cbe03f8a5f00c60e6c1379243065e2c7a1cdc10300f601d42e585c70b8a1fcc3f7839b0d6111b62e5908502e9112e0b285cb012205d407a8287009a176c31785cb012205940a2817500fe297c11e83c900f601d42e385c50fe61fbc3588b0d01ce138c5d28c811ee20c2c7a6839b850a099c82e9069076a0e5e09b822484cf039c40b4165828a172c0ba809100f6099c48b816484cf134c26c91790d5e2cca0b2c5cb012201340ba8145072e200c19a807f02ca47a4328807f00c6176c34885a90c4e25f41dd8287047e0f2c1298a5110da1cbc43c8755129e251c4a688af113e247449b846d0d820f8c225864d0dda0e6a0b2c5cb012201340ba8145072e08f419a82b3057e0eec14385db10ae0f2c129886d10f23d2c072880300f601d403182870b961fac0b28b2102ce46ec205819116c210642088aa9165e0b540dd925f20b9059611788030b961fcc313909302ca102c0c88267031e058c0b38225164602a420c8b1b21e62a62133c853118e11ba0b2c7f320ae058c0b38165044a099c19d8f5490af172c0488175028a08f403d85c70b8a1f9435884e3265216da41dc72f02ce42421cbc5cb02ea42142e58175009a093c2f682c30122051407a82870b8e17141cb8fb50216454c27186b1061220ec35b86271f4e2d1c224930b16a920ee2e385db1f8a3824641802910da21d44418835231e11f47b98fad062a47e21cbc5cb02ea013412785ed058602440a2807f072d205e05080a5213e1b842624397872e221c8f4826f25451a3e5ab866d166d194644386af14ad05160a285cb012203d40ba8287009a171c2ed85c525821ac4317c309069a22444378252828b172c04884d101ca05146a244d18b8e17142e58aed012112ee1e48a4e872f0f247a34145809a05d404885ed0b8e17140a2830915d90c6629391810a363b04091903685a3149c7fd4145849e0b1414385c70bb617140a2930925ba0e5c6408b0506321adc25d85db004a09544368875110621241688f8309264ab47c443198bb60c646ab8d8d0bee46046d68d531a510e5e2e392dd0b8a4c2413085db062a0e5c35b84bb004a0954436887510e2220c424892b05a23e0c2fb8039087e3e442938c791f110b460128651112a0b4404685f7007210fc8c0901f01a6146c75481cb2142404225dcd551b162254441886d04aa00ac8c08d26872f171c96e85db06320e5c6c6889511062b1a18cc02504aa21b444184bb112a0c6225dd01d08ca3fba100c18f031b42343a84091809a05d4048818d0d5e1ae410089f50d5e3d4a197c1672439063602681750122093c2e385c50d62063417c8df505ee0cbc18a85ed0b8e17143589251058a0b0c96c8e2708c238ec01984bb19090ede0bf83b687c312b446d88c0831b17b4274818c84d333fc6f784651be50636026817501221a3c10089f5168a135406d85c70b8a1ac41848287049e176c1f092d90c5e0b0c1dd818d190621b4441887909a2069c4fa84d51aca1a443f78a5f216209a42248b530066475c2a2851b087d09a626a80db1eb209a4256418d849e0b0c1dd8063050e388471c8de1266608c443c8101034e17dc436883b14be38f448a8851031918be2e292d90b8e1ac418482870bb60c5413782b3163e215c641886d10de220c43c8817231e13447b8862f1efd215e3f287ef1c72380c2fb87731c7a1d3c5ae43e1861205d4143804d049e) (ReplayFast.packedGroup 6 0x1fe43838de7163e0f0c397818d23c905f66b886a50d5a0134572817d0c7e1f4c35486af1ada1a241f3836d0c4e154c52b8a550942298c2a3866d08ae349c52d43e78d4a1aa434486ad0d5e1fac5a3899d167612845b090b507ce151c2cf845716aa11247fe857b16b61406280906487cf2d8455484190ff6161c49d8b5a86db1a9435486890a1e1ab431f87d3079225442a3859f09421abc3ff86271bc208f43f285b710561a441b683e70d5e09bc7a590790d4a1aa4344868f203a410c43d8495021639326f0cb3319ba2cda4a8c6270ffe1a9435486890d5e1a444a88547094220ac31387ff1bc20f9e3968cdd07ce0e0a6f0caa30d1e2d5c81885870b56410a4a8c6af16660f2466e8547166d24ee2c990e51fca071c21347cda0ce43c23cec5a1084a1f32314cdeb0aad128693d877c86db20ac31387ff06da1cb466e838316660f9e3368b4886db24ec347832e82fb2b9435286ad0d5e01343f7863f09423de4313836d25ca4b140be83d70a9e115c1a589f1078211247d2436d9ef21ffc31386af094216a402686ad0d5237841b68ae50d221fbc6f38d9702fa33740b3872f065e2bf4333894f128e254442a889f123a22ec8f292a113e20d3c11784fd08664b6c1f3879d1bea27a431489c70376037266eccdd0899388645a87cb1c07102c2194df58e5e059c1e4822f10061fac3f281432136214442a88b5129e10cc3a8840b08321c0c3e486289bcf0f2c6f3475792921d5c381924c80c309c40304def80c6424a6f3c26f1bcd13f63f587ef09fa1c643804deb84de21ec0bf92d907721bfc853436b86f60daa43dc26f07960b221aac87b06a9379e1ad83b29aab1f943f783d91aa937861a589729b2f0f2495346ff849a1bfc2ec499d933a17624cac9950bb136562aa8b5c95cb2b946a9c04d18e9326e1ad83b495cb1a9402686af1936297c5a28ae500de08bc1e28d950a9a2d4c0b4818f10a6231c2248d5308d536563528a5f15ca0f14117806f0d5e2d145ae88d91b162d4a6c6c02d010d326e1a38c9a9b17151c21e4c9b993635c62a88d6c9937200c97986a50d5e3df46a883c91ada151c64d4d6d809a10f26b2c23d01ca13e26aac7130ee51d5e399816d0fd61fbc47d88a10ead354e2678b3899372b8464d8cdd8e5a23dc66e4d518c4e4b5a3e9c24b04923d2a3abc537241a13ac1a787008ea71d5c3e9875292e725cc2ec4d4b8e5a1d52600d15925712bae1938aea89670cb4584404d8bda013460085fb09652e264fb8333161d12ce2e2804d09661a944eb855323ea10fc16582c500160f441424a079712281a600c4e7180134de3f287eb1de534ce2a991f49a4f112480040f381e608925d1c44902da2e8a64fc4e70da92bbe05382de95d32ba4193833915dd2ba6588832d15d124965a4813916462d5c06f892499372b74573844d15c12e2617c8b64970b037c5bac16d12492ace2ba85470b26115c2428b7516f22acc5b78b891fda2e325bac22f082e1ff464488b5116623ec49f921f16ea11345c24aeb86722baa5b2cf8705ca3cca559cb6f099e2de24b0cb6915662d9411489609913105c1e4910c92c302ec4b0492588921ccc4924c0198020132642c5a90a8e164c2cf8b5516b62aa40b48471036608a44714c79853e0a246a54c018be61b52501ca5714aa29642a3859314b612147f68a5c93cb295c2678a5484c71ddc131889c8f33048c6af44b3809a12cc2f985ed0da912ce25984e700991c868d1917a8bf30aa4149829d1da912ce2fc84b3009a1a9460089e5064e31e450445f98966300402689e50c721a94501832714161a0c36a87210bf201344f286390daa133425986a50b8e1e6417c8c8523ea45bc33f4c85809a18e436a86a50b8e171403182c5261242f4640925108ca467a501c4b3009a1a946008c890d461fe411783270792105c4ff89fd086619cc45a88b311f624fc4b1c44d02ca280c2a38a008f3301344f286390daa12cc35285c70f32258c85882df15e7261c41f49638cfe350c64087ad85ca355a3ccc063009a18e436a86a50b8e1714162930926020b9417b8af319020fb20b2c7f90e0e0592391c0bb0836050c3d644b3980212cc4fc804d0d06279431c86d50fd61f943918ef28bf31fac3f285f88967300402686a313da16a43528c89045e279431c869104ba31e44fb83c9190a12cc03188d925d912ce1e487fd05960b1425983cb04c2279c3978c5924b21e644b14c859802279402686390d4a322463c89f704ba0f243fe89ef0e0e47d4259c2cb058a0f2c13084b313cd300619f8c00907f37d441f4c01809a279431c86a50fd61f9457d8c010666321464d83c90d461a94583822d0c7201ac46c8b0b0a8e17cc36a8b090e0e160464f4c9b965e1a0c3918c9a993f17dc8fa85ab1b4d326e77986d48e431c843be4c89936a26de19389b6990b01343528333161e31e61ec908498030ccc5824be186662c1a5d2c06b11b12cbe1998b1095f70ccc52745f98bf23bca430cbe90ea11eb6339858703c221843d649e5809a1a944ebcafb13ae0ce419689e493af2bec4ea832713ad2bee1a2833f18012bd61ab90a895e71a8c2e285f31f0e1b1c7c784651f02115c22d854726052bb622689f095c705b429b4ac7a4324712534c0630589277e17b82e91dc925f64be8dcb05ca37aa4bec2f705d23b6a49dcb190a8e))) (q (q (ReplayFast.packedGroup 6 0x1340a18801066e102c20789511606098c19687fb15b112ce04d804d0fde265425987fb87961fea236c379013601344ce8507028611b4400832f0e2e21842ba83370816103c45689e906662c0a19bc229066e10ca430c14304521fac3f287cb081610cc45a88b910a2217c0c5820702ce07742c18b14865f1a8434f809b009a25cc1978333131d141e35e89c688db026c4eb83cb0fde26244ce87eb0fca08a40a18801065e1c5c64d835b02c605fc0bb87012136141c42885951c410cbe0269148841f2cfc59a8471169506c61e487eb009a026c1bc869f0d461a443f7886103621af454b8a9f13022aac55089c7100208bc06f85a9229208f427386470ff62a640b3872f15ca02ca0d8c8610fd6013404d83790d3e1a843518229065e267c11e927d09ce15d432381b10816109c1078b4f16462004219814308d9083e114899102862c2459f89951632443406f85a906be059c45c84090356083a4c8c22913262c64886846d82ce11b2197c6a10d3e026c02687ef15f608f493e84e70aea191c19788810ff7326c0bf8556865f1a8434f87ef065e050c4ca84191936058c10f91c320ad0cbe11486a10d3e1fac3f78993132a1fec64d835b065d1fee4c88b290ff6443257dc09b133d21863f5809b06f21a7c351869110c21af454b8a9f15562a844e38801045e0cb406f85a90e0e08f42738a8f0c8e0f2c54c81670e5e1d44572c94f128e083c44f928503564a8454d834f081121863f5804d01360de434f899f047a49f427385750c8e2b940d8842706d210240e385a283631a84351869f10c2050c4ca8b4f083222b40d848618d421a7c4308881164622b40b38b31213644e48ad486184521a8c43088ad132626440d8c22916122cfc58c8b29221a037c2d48167036232f2572c09b07962ba44c984b389662b7a4cfc93b13262676584833313dd24ee59789f8915b1a7c3f5835f12750de6133809b009a06dc55383c9169a2004117814313262d7c59c841d0b0622b458f83cb06f2102c21084330ff62cb21bcc22f10021fac3f287c90e062fac5a990a906ae0de4596840f1ce922b611788010fd61f940b3855f115a426a4c9c143045e10642c2910d066f22d445c885110be0cda131c993229106b639781670ff208a444f8827123a496495081ad04c5266e2a38b5290c31a8434f89950e0e1a8434f888112321fe42afc1670e5e21820dac471036a1dfc870855f09d60d3c8ea4999a1f20354018811486e706ec1b94989931e20f41e58988932f100c94484049323104459449518d3e1fac1ab893b87d6100c0e182de9247087c08c491993224522482c21f022d22064cf85d8903f2bec4da44fd869e13f235ec333152d0fae3f58405049a0d7c8a442678136099c6a986bc84cf35c413343738fd6107c91b84a703e90cbe10c840884cf060c1f586b301361fcc3f2832f0b9e174c2eb86b101ce06dc11e84e30b6e046408b807500f6099c069859f21e6155a197c6b3009a1fac3f28881083a1e7404d888906e6365c42991790d220cbc40f4881813622241b98d9710a61cbc0b386b3009a4a1c440881f083a1df402686b3083a026c11487ff0fd61f94239814303162184456c8510e0622d470187c89103026c348832f22f121fe313875490a70cd4580432f8cda136419743e78caa1a1a1b9c3eb01361f941b9888910a608d42a3859f0b6e138c1e4862707ce1ffc66e887b866a2c1a42bc1bb083e0d5c202485381361acc0db8373009a4a1c20e83cb10a6207c3bec7250ef9214e04d8889009a1acc20e91790b0e19b41e486b31f8216ac2558fb4907b092412683b2894f197c6404337866e062a209c90512450f9e19a8b0a86e70f9c1f586b3013601343f987eb0fca1fbc0db888908e60f2c1db90a92266104c253872706e616848cd91372609129e04d91790d66129c3ca87070b0219b434590470b56136481a44a78136129c212881f866a2c42209c09b0d6606dc1e590a906b20d5c1a787e50fe61fac3f783b7226609240bd847311120134209872706e6176435391370b2a142c22d90a68827026c41e92870452050c209881f094d104e2c28412907b0cd45814413a276104c0d89204903f026c943814304521ffc20591790b060cd41e4843316061fee45c885f22b51a3e2d58e7a8957182431f44a78136013419a87e50fe61fac899824922562c42239c3351611107632a868887d7026c0bec6b310ad026e026830915ca0a1c0be809b01ea0d344488d6d0aa21a944cc911f0dba1abc5a286a90d222d743448b3909422d7c3fc854716a64bdc22484cf1336265c1e4844d19ba23f4312862111be246423984a687cf060c2ab409b8d4a05f404d92f70d4a0f9c2a88b5c87cf1a944fa86af168a0f242a38b5306db08b45d2409b8d4a05f44fa809b16990636553841916bd02ce3fc87070ea1026e35786a502fa2d1406d804d1332447c57286910fde02cc52f809b0a9a2d4c26a8b751bce2c7a059c6af0d4a2d1406d86910fde4b142a78b1f16a613545ba409b8d4a05f45ae822d0d5e1a940be8b4501b616a40268999223e266c4cb8ae5050e0c2434887ef09aa01ac0c6836d163e0f0c397816723ca2134429889f11b6209c41e839f073a12b4255809b02020f8c0258125110221fc40f88ad0166200482b891d07d610721b6c6a51332447c3f78de6831b) (ReplayFast.packedGroup 6 0x50c20a80bb03c2216448191bd07d62d9a19bc1d1036a06b404d804d066e1a8420686290c5e160a350c3c9045e200421988b9119218a435086a3009a2ac42c1927d0aea165455a91bd0c5d1a863148aae8c5f0fac55646298b4249f219bc09b066e168e2ce927c866f20041e48229082a10cc45c885f24fa15d42ca833702862da45be80bb2311160e4c2914883a306d40d6809b009a07445c9869f0d421a8c5b7867309ce49f4559843c8a03084c48241d18d3e1a8c0da81ad013601340e8868d0a022ba45b88b7b157608d426784e724fa191c8ca81f31eed140634f804d0d1a074435086a3036a06b404d822f0792322445a89490a02139c93e859f156619cc557450181361fe40da81ad009a1fbc27386d50c3a1d4c443870716c62bac4d187fb2291074634f86a10d4606d40d6809b009a08f427386470d1a1b5430e81d116e22dec40083c909d633745c185471715074693e84e703a2151c559867316d613f61e4820e83a313f43fc85750396168c5b98b69079219cc4b084cf21a22d941bd81d089fb0f244c941b5835a06d404d84d1867e26da0dac1ad036a026c193809b0d721a8c25084d1045e282c64488b3127e22d447d841713fe27f4339896289a30cfc04d41b581360cfc268809b035a128435c804d07922004117897722921a8c4ff87eb0fca1c5c1f589fb13fa103421988b91162232445381b5140a16543e587c7084a1b144e485b7042243942758a0089a30c9c04d44a1864e0cfc50443e79ca60bac732435f8cbe0b720d6c09b009a1a940d688ad12fe2a2488f833914960f9c20e8a79094229fc27e8a6f07820d7c3148a4086bf200420a822b0b0602ec21988b910be077c6c181ab06be29ca1f3c6a512fe447c3578a7d0d5a1fac1f38a8b087a151c53c933508ae19cc2678ff70b563ff42c3857b1482140454341ad8d4a01340d684d10fa610742508d6c8c53168447044fd8d4a12ac35486ad0d5e1fbc31444eb882a050c2c1833689a306b445686a50d5e026c99784eb07920cfc1178801144e35b493d85470c5e28c4219844d11fe22e20d6c8ad0d4a1ab4357809b009a1fac1f384d10fa606b45e18bd5223e10f42a38bb9179e115c33984cf08923fdc2d58ffd0b0e15ec569850117a506b6026809b115a1a94268822f0fa6039435783c91ada06b427e8bc50a8e2f4446c806310a3460c6a244fda23e151c1e48417045e443445a894911f6200435286af0d221fbc27e872d02d214e43aa8465237513f636e83c9082e08bc88688b51292228442888b1100226b45df89af0b52379c5cd874b0e5e13f20d6c3c9045e0ce435286af15fe2bdc96a910d0a8e22d40d68af889fb221c1ce891d250a426c310862509f9134602686a5115a1abc04d87ef265e0a44275911f07920cfc1178a271476322445a88fb129211345188547145a02cc3978de709a1238638b8e9891bf2fa43aa48ad8682026a440c0510301218617c82f71b85209e383855e8e471c1c391481f819e20fa3bfc2eb1db91dde92a92528eaf0be41728e6e8a0f0da41b882ca86bf0d7c06e45018b36140227ec1210eee2272275c341067e25ea259d26b0e662e8c451446d91c222e204dcd6d0aa2026a209c44923722374462846a86f3184498443738c12190204dcd6d0aa6026a1add18302290cbe8408afc865b053c0d442678492091c160413996020ccc4f3409b84ce026c09c8a5f0d3e1a8c3508d6d0a1e207c93e84e70a8e115c4f28a0284c708ac20c910d196202ca09cc26701361a4409c8b0f16ba1a8c5a380df1ada2e2493e8b3b099e321209cc26701361f943488139046e35b42a3859f0b6e05741b9832d0d4649f4362877d12760cbc1e48262865f1fe44f689f113d216a4226872d0ef62482196c4cd161a2d4c7a989f509c62d14226844911fa237c8dc426397c20ccc1b68b0a8363173c2e986b0827306c41e48138835b23ec2264139813601343f586910fde098c34f86a3035a49f4273859d0a8e14a428c868d0daa18741968229065e1c041a7835f06b604e41bc8b1116922cf4267892486f3200420c8433116a22c445088a7254244ec589432f90021a8434f809b009a1fbc4408419086622d44a48afd123226248a4432d953e2a8c132c80119b906b613186a301361fac3f289d70a0e08a40d6859d0e4a1f2c400832f081610cc2a388b511f60994196833315da27b20d6c09b13ae24ec11487f9083210cc45a894911f622c419786dd0d46026c3488265065a0ccc4b8897513da279c2d480df0e5e221c94287510bbe06b2196c8a11602059c3ab92a109fa2c2a132c32f0e32175c02687ef07960d6c8548c9b23aa058c27591bb24d201ac4f8426384ce0134553841d0efa2d7c4cd820f82d21cb41178801083244348dd88b511f6252413241b1879206c41bc86a301360134348846d24fa15d42ca832d041e2a7c4c08a9d154a2a6440091490e5e098c54d83eb884222b2131c5a9237a1dfc209420f847a1a7c273864724fa16542ba86a30452083c0a18801066e102c2078263115a2c4c5818b271656059c06f85a90366209c426909a84c71fac6b182631316359c1f5420f84521a8c3488b09167e2c6459a8b4b041e037c2d481670366133c471432d86f206c4236809b009a1fbc4c484b3152e0cb48a487fb151d12ce34f86a109661fbc04d927d0aea)) (q (ReplayFast.packedGroup 6 0x1ad40158cbf00aa14bc29d8ce3190e207417c88e6990f320c287843e91cf16a443988e704aa137c14380f5010932160eb858a990716942d3812309e531e623d8909917e2422222c52d088911fe327847e98ab1e8c2f186769117090c4454c2988561cec3fa4bfd8d4a2c025a7c80f229e139c5a790d520c6097c9058ad90cf9011e056804689cb139407290871737017c5cd4beb884a1f3a5f4c6370c6217625f0c7390ee52f4e40786a30b6e08542644bb9809a418a00cc0110032033a5d2d04f05092e8e8c081f6973b391c71184652656342a5cdc61908b52dfe352908716fe0c725c9c5cd0b8e190a5c8c5c90e8d2e3e2f392929707004c0748283210d1bee83c8b8309111bde37d86f70fe92e360748b8b87f2488a5c3c5f308812e0e07487d0970314848d04b7f81d20b825bed1270c1a016402f908696f7183c14146f38de61bc43fa4b79856a452a5bbd1a1087a17b48ba4b738f0e10220adc15102b645925b8c80b21a9285651a8411142921fe396887e96df17a431f418b8286062c863853696db1cdc39a85d896d7202c8b587350e221dca5b4c47d212e188a5b3c4e10d462d9640786d896c708b4912490b91ca242a5a7c0e51d2d2d2e32c848c967f18543fa4b2fa54a18fa42ccb2f0c891abe09383210d5e216259ad283003a4594029832085370a2414d8f4e80c301dc0304b31a03e41142ad903e8baf05cc0d443618bae0d8400e4b2f8582183c31f4b2b90062004594ca39067e2d72593c5cf00b12c662e28bfc962700ec21f4b098cae1a1a583c6370c6243ba581c6330c7243ba580c63d029b202c36c4147829a00040a34aff98aa094257ec2b50dbd2bee14e8abe95f3179c6c04aed8bc6321a4dbc6c5136d28164048a0486231e141884aeb8e7e379a360c3c30d812ba634e91b8957f179464143b78e8a0eda44ec61925c11df624a8db6848b091444e435b957e0d6c3be91f495b300b40858ad895cb12dc8d54a098d86282256cd19b01a52b5e11e85b6959b00cc99449e993d22a72501cf4514063932564c0a907f604dc0e44ac580aa46aa06ac03101a92afe1ad8abb8be64a321f4c1d70296001c05f40d58bea03521adc35b07d22ae62738114956f35fc8128ff108ca364254dc23d09c64402537c0e502210a3654d8a6f05460a347b3488b8ca6222c44a4ab58a424aba556c51b08850fa6556877d047a0d6c1f4843c95672b9c1e08ad69563291c1e48ae694cf299c7b68f45051a36a2533ca671a860a3c6a64a678546299a557c79d08392ab61ad931508392a6e6a48d3f051e368a543cdd9051a379253fccfd051e3432539cdd90532371a537cf3f05323b4a2fcc5f918f234b2533ced705323d12532c39307420e42525c5e12091147e28f8130945b003c6454a278dc61c32509ca131aee34d41478d469427284c78882991d9d284e14682a31ea9282e07384e3047a04621adc35b0fd61f9493f8f9f238d0d6e4db86c50d060d6a504c6090bd21902502c59d0b6d280e1778f8e94030c543174923849a248a4ffc305232520c6418825093fb20fc04d49fb93f613642698ac493f72b242678acc93e3091c12d801c93db365c9518a608abf050c11483c30abd27a620784151649267e4cf8aa7081a2afa4f2c72d16352726008801901a526e61bd82c8936f19544d7c5f30d1126b6341928c934f17a4344485d91f621724d1c71d0ee5267e20a840f165915761e5883d0ab907c617781f0924b181c492499d809609b24cac47718a926462ce87ca874f0b2c1d382c4931740d42d5904691c716744714923924600724c4c2cb058601dc142405b8fe6016c8bb828492ff16543e3497b82aa44c2442c733089205b444249778e5e0f0434d49758b0e287a4b9c02d010525c64b883c9137125c64e183bf1425258e2cf91d292c308442db495180220064066493b9e3e1a6a494c6e518512496025887c92471fcc490c133072d0d8e0e18362923308f40738ed8920b200c2194903849a04dc82e48fd900210ca098c13102c1238e39287ca91c3039c262469b90021a6a46cc3c114dd2326400892880b7016c3a948b38e5a1cbc5cd48ad82f64982255c5ed0955216630884568ff7084c968479d8b8a1e723d6c21312451e762e386b08ea71fcc3f587e506591c8e32e84888e2f028404f822480b3016422d46a1809a460a323c7ad1a8518be32f82de8b0742f417282f91f1e3e042328d568a33044407281b689d702a4112432da2660a120f2d067065a00720b2cd5302c907460d18224836b0be47bd41ad83ca034a0b2c09b035a05940a28165036a06b4026843d09ce1a7c11e864724fa1a8c04d804d0b461a342758f77140e0dc412381d089d70c9c53384cf14c90fae10891f6866f0d5c06e82190769083e0b481671739078600b816082cb026c193816483a314a428c91d482cb22b40d6804d0fd61f940e881e1156e10743ce81ad03a222b45b681e1156e2e3c0da809b0fca2e443398235045e105c64488b5116623ec49f816516fe167c2a385b7170e138c2268b7683c322b40d681d1009a07845c8820f083a1df2107c1d1115a06b45c7809b16fe2db440083c909d5078645681ad03a22e3c04d8b6d03c22dfc1e4820f0a8e2e1a0f0c7f90e45074635181b5035a026c02681d1066e269c5bc914916de49f42d186290aea16545c08ab9171a) (q (ReplayFast.packedGroup 6 0xeac18b4e97a3ce08d41128117018e41a2257c6550cb64632236c46d095d1c6e90887230e350b6616c86a923191c6e83c831c8e231c4438d85d896532ca41a08f789cdf484483c4df58cb637d272cc0950181394e07380e109110a5614d8ecd052a3c0a718c6d502ca1a34710c8070db12b6e56d834513d50a6e14f829a9c07482c069411f839e047c0a54dfb8fc61fbc36c4df592720b7405383209bd703941904de7810600c4161486790ce10fa6f2c65b1dd937860b98d409b8f026c3694db79b6e275403789b49b6f01b40358a469b53043c0d190b09b4719842b1848a9b1712c45cd4d838c6e2db26c0c559008d2fbe84c84b10882002c0068bef08b535fe47584f69aef17b43c84d718ac2142a6b6c26f0641108e2bf84229ad30c2c8c74d638b9e17243214a899512270c19f8a609ab31bd41b34a8d8b5607da544c165169e2a241a08a6094872a342c38a429757179c5d54d57801a2e1a6a4c23503f134b648b8a8898bf048c17185bb18bd345610c840499170b6c643c0a709d531fe32c848a8c6b18d431d85d887370e6c1124c5b8baa172c3464beda4962d743398bd48d0b17542e5868497a3171422e4bcd8b9a171c31f4bc9885a203c35287f4872f10ac0bb8397178f1cec1da4bb386b20ec240ad1490da509ae40a826a970b179463d8abe949b293443a4a83877e297a540cb1507822cea53bc69d170928ce1218093102128be365868a9457171c8524a238bce34545134a15806a316a4dec1230a2a233637184f68fbb17cc63f47d7919a09523d4c1bd046e165c0fc4529a2921b62106c60d08ad07162ca86da838307140e04205805a322a004c20d040a002440688090a5614a238cc2b70c8914a62fb87268a3b1ea48e688fc841b00241c487190011081610280090a52288a102c009040a151c1c44205899a16dc11d8ad71506002438187dd0b4a081410687d70b4e14745178a81178e154403589bd1799147626685b70476084456b8a8300121c0c3ee8205041a1f5c2d3851d09b62e9c53b806b0aa22ecc4dec3c90401147600487030fba081410687d70b4e28ac4de85510a3a28cc36d9275079228545e442638782098a5e4c20108ce2322541c50f14470e2400449cf8bd61c9a0e0c1c1003925e61e1908e91cb473c21946e9a3de10ca2b9d28d0229071e10d8572810f071c8db400997da021c00488e51a5a16942d38baf0b4e16942d48bbd09b2136c5e586e9145d23965f685a50b4e23945d784d909b62f2c93e8a2e91cb021c26688e524123bc2472cbed14451e263c4878d0bb1237e35184c6810f00246c58086897f179c28887a5144d021e26680871aae12fc6b18c87001223943ee85a5040a169c26c84db150616dc56b8211047608dc6a48a31145e25e44de90e5139e15445e984830bb228cc30683c919ce237c0ec869a95071f742d282050b4e20344078809179e2f2c5e48bd10906154c3428a8307921a6c3d18d58990f169c5d385510aa62ecc53b83c9190e018c03591a91431358e00492949ab31e946754d57897e288e2d485a71742169c2d484d909b62efc93e8a2291bf1f74102820d0fae237a6a9c0e70991351e01d8442897f2fb42d485a50b4e12fc6a38baf177a136426d8bcb1ad228ba6a4c4db145512fe5f685a50b4e12fc6a38bae897f12fc6a3c0091a5b164c21e44bf97da16a42d285a7099a2ef425e85ad09b2136c5e58a2f097e196436b44bf8b4e16942d48bbd097e439c74b4cb78156122a643c7dd040a08343eb9090982f4a942ec41e1801a07825ffc60b0e7a17625f6c0091b152f660cb8716921700e405280cc8b1723b40eb88d1121e162a484c27f18d1194e60b84f0813b16a42d2809d0ca61202374c6a32221021e0048467010d10ee0188d58810f11048c1928d087a2f6c0248d4c801323942e285ed0bf617cc0048cf118e211842338cbb18061ba401980550a5e33848fa850f0a5a152c2788c4f010e23d4015828717b1002621d85ed0b92242466f80091a5a4ca467349098a3610fc8fa800f17fe1424231853b196d239e23c8909191110ee35a846708c217ec2ed85c51216321c6a48bed08763534473851b195d239e28780550a5e146c6128305093a00a499488e71a8e243c6444d4d8a362fda5f6c43f23ea002c5f6876b17ed35265f18c5d0dd231926a3c53b19b5321e2fd85db001210fc6438d469217119c23085fb0bb600e48e38d471216321e9948d489217471c28d850f00724ca42e28bf719b632bc24c80550a5e32244858c869a93143c37184f111ea23ac43b893d1a5a35242968c489a9300ac6fd4d47a652146c6348c651a5b126464d4161802a0582693d12f19c133f625f8058997b21dc85c48ed8b5216944764c898b4a3222278c5a50b4e1b8c2784c4398864282658c109213d326e2d285a70dc6144464d8f1709e1326e2d287a10a221622645c0a5003932263d08588990f00b4643854f0105321e2d480f50d76137a472c8e5190e17cc67b849d093230cc9568cec990f239421e91830a4e30cc24d8cec88f316a42d2864f08f1314e150922891db025423d48e5a302314c6438c0708ce118c67a8cbf0bda1834220800b00721174619853b01f6338c472917f190523962f685a911da239426f86b30c7e152486c4c87a302314c0198b8719ee11042e285db0bda17ec67a8c7308c2) (ReplayFast.packedGroup 6 0x12947095081904a18a283ec5e917eb2fd431f5065a2661762831cda92162417e0cb8224a0b30a3c31985e90d9247742ec4a57825e00723becee71e4e376479c877d1e7d293e5288a4f14ae29dc52d505793ce0f044fb505183ae030e06188749fe349146eb4d2d8f1215aa061c027109220d406149038152240a48bc1330301236648b88d91a593f467dd81d71c0939662f39228925f244449741e985ee07a2498d0c91261359e2f285e71d952dd63d08a2288ff22fc475847f000e13ca0f4c0fd005207a45ba4be9826608925bac0291cb1078e32781e28d0b1a14213477d804e1df248dc42917d21fd247ec12303ae009c7e888430295233604a8ff08b87178c32784370ab61b8c48d85c3119e207446648a59b963c040eb8e54910b045c6b3813d24e5070e0e190d68eab10a43f687c7084d1a6688b923a8d2f09743464245848a1b548be8573972e0452122c8250be615ca092c72d10022dd444291b5078205b434c8697120223dc45288bb128e0e7447e924d0eaa1b9409283e50c4a0912826c215237d249e2158926a093202c31e91748f1b053c0ab898e890708e40728224838f120c3c681c7099525ee1e6897aa00317cc76648858b5222127fbc21b21ea415435384c8862f183c7c386c9246a176439f87f480e7043c083817307aa458c1128073072e0c5c93880a9039122b61e588ac890f122424386610add3fd608690e2961317a44a58b088dd308ac20786e922b534c61f983571a610dd61ba88a89fe342e401483749fdb149c43342438126090c0218fec9fdf005c1704feda3f635a27e8c8bf11d60fba63dc2f9053a31ea7dbc60f0c81233623f8007119921962f3886499270c0c129887310e224cc495870d0b82442a54ac6270c562a52377c5d30b921a2229cc00b19250f8e21f843d001642fa1aac733241a2b8c29c86ef06aa0f8a7d2c22f110e25dc0b382610c3a29a43094817902e09bc575825b04ba05dc7d0d11f24252b8e3998ae29f2f1c7c38985d89ea308bc400883a9bcf379c0444ee1857644626f8c02d12e6007408487169bdb146c86c405d80ba465a6aed1e703ed3526056866505bd3366077801c99af19642f9860d0882002c006845b08ba122c25e8bff0f12428c3fa863f100a1f72526c2f701f200945268afa8b3743ac2e3904d21ee1e3405280391ac2033c87a859b1a9214948324b3f824613da0d6c03503592bfe40087d307821cbc95a41ad814206b2043d0eb010d1d8e3f787e50ee51d6611f8afe8493183c12485eb0ec61d6437986630bb118463088b3e99ab13b46ae496b92d60b946f8496b9dc20ba46e9496599aa41623e6c42d24161f3491549318f4216e241bc31513f920ce4b587a1106620dc49989310e1a17044b24cd585ee0be47284cd3849a09241e783b299a31fac36c4cc1843a1fd243fc7ff10fd0186076806099571a946b64bab80522eaa629c5e118a52ece295838882ef05dc5d94bd389c22f4a622c0a3171500260048c4497e700245f94ca38012335264ec00919a5323e0048c9c98c700246474c5b8012318a610c009184131660048cd694ff00246604a73801233424d4c00919b126960048caa931f0c2400c916487d3009c1f444138d3a104a3bec5130ef923261e488c8926f169c49b46138792415a02dc61300b525461e191e4910f0efc62c47d39002221a0cad10903291a160ae81f68af308ec2db41dd8af207722eac00919450a3e2e580110881091e7a88fc5051e3c120daca7314fe33ea00cc24b0492006418d9283042a1f9484492110fa6091c0da8951244217542ce868513f9175600885cb088506d63f284e90b9600442db859f088500664c780190682269200cc01900222e1a00cc98f0baa06d44e48019130b07cc93e45d5848e092c41f41b5930a263c12589a90baa316c17281b498b7091c125877f8efe3c4a4d4c247049618a44d0cdcd05d23b72314c2e505ee37b22eac5cb0baa18a43444985931e103420b89a11f2e26a2314cfa1130a316c31480189f43072c4e44f9f8f0a1f2a7cbc24d049610848a84f91846e167c0fb4f898892478a7c3c60f056e44d2200c4050802198c64047658eb61d943fa4f838d8a1b343794f81a3421b4a7bfc03301093b4614c8ed097d31e2c3c78be89efb40a43778f969ef3384c7eb81d71d15317e0ea8c5e9eef202c31e8772934720144d14f738fd61f2a7b8c72f07821d427b7c7e90f953d960b383c324064792471c80911c53d7e35186d29eb303946b64f57883e483a7aac80f09ce1b5a7a9c7870f95077611581b303b90ece39d83b29e9f08fc014809523b13d3611f85e50c9e499412c4f478052193c24b8b85069611f263dc0250bca31ec12a4f1786b6463268ac35707660ec43f48d14933b181c4ce47258e4a1f3a5a7c6a5169d3c5620f91c49df3107c1704a8787520a0a539ca7305462a1a77bce4b01f2369a77ac219042607e22e7c5c50b9e18c440a4ef3a38e2c4c0fb4d5d8e5a0f249348d5d0ea13616208877b1b090cf619e83929de3203c8ba4eeb868a271a169c12724220b4a76dd21123560c823dcc7b90f621fd276cc54f0a5d3b563d98844854f139c5b2429b8a9614ba14ac29b054e0a5232ac6550cae1fd2767cecf036d03ce38b80f29d9f0a440b28dea9c431a947104ecda23e176432d87d09d8f278419c89f6862f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236632a87b90d191f3683788d68eff06ec16d40a78642484c10f80a7234a0b8238cc0ab04f91a863b186f88d0f0a3c10d821502b607d230cc617150d13968568686894b0d0449a434391b20d0c4b843d584c2000c37a83ad072f19542ec42fd84c2000c112906917490bd638e88050f910b9e026805e85131b54043c34111b1017e0b28d55223d016602c877f0c320bac02c82e701ca1a8402c808705ce03943bf861901460a2421682f522fa042c69a810d051e3c442328f090072017a17ac059010e0b9c072877f0c32028c144842d051e0bf48be810b1a8604347a2846500723c7402fc0d3024e017c8f5408780b21dfc30c80a30f9a00b404380ce85a7005459a408785ce0b4c90887cd124601643bf861901460a240729161158e0c8402686ad158a0bd43208087214e3c42043c2890efe0b4c17380e5064201348b086ad00b218640518ac70f9a0bd432092ff24221fac0438ac512460bf42728f1d094a3ca2169c0590f9a00b43bf861901460b9c1478313062a014c1698b4b24550b4e3bf861905ce0c5402c87cd005a028c16986d516e2183c15b8d8d17260b82169c0590f9a0424173877f0c32028c0168315166a0c4c16982b71f0e1c6445583d5072d0b4e3e680530efe1864173831300b200b449180a3051210b4147895f05fa3c4423082d31e11257e029802d085a3d142308f1d05a70b4c5cd90f31ac241ea491c77f05123c3417e8f328f9b01648be877f05121f3417e90971e211f366a18f3308ce3d123bfc82500b11bfe20e831c8acf086c10a81f8891b1fa43f08772810f199424680870ace199489180870dfe101230cc28921361dfa272c33915ed021e05186652246021c24642fba416257a02cc28905ce461402c86190f9a1394365909505f6373c680846519f50bee1448619230a1f34365909505ce016427282fb12451f3614491851e26268230cc28900b2276c08a431780aa2e6c76d4059851246144d0865b062e17a460e831700b20bec144918505ce10b41478dd3172e33ec30c846316fa373a314c6f30dea0e4230cc289230a18a418bc289230a268432d83170be62e1c85f8bb3087a1a2400685270d9a3d4c49c43178512016417d8dd9230a0b9c6e9846108ce373c67d85f30066453402a87cd05a5016614491851342196c02c85e9183a0a248c280590bd2268432d8b971a6a35e4344405985ce0c5c9088289230a268432d842d1e2218646808d3508ca3c242f989b7217e0c846fa87870d12016436686108c330a2478882e7062e48448c28f0d212e118478485f30066453402a87cd08b10c5e14489a1230a0b9c216828f062a18646ab83171a6a1b2c6bcc289230a0b9c216828f1e1a118c7848b7d99ae41ec5be4d578bd2196c85a461985124614788861912473c242328abb1a6918661448f111246268417383150626461432d842d051e186409385f3217e400487786890d9a477a680c28913b72aec8c2492385124614786909708c2014c78485f30066453409387cd8a96020a17ac7eb051e00b4084807506c6248c202428993b60be417a82892105020601682b700a648ac3e6808093b70be417a828905ee386c1738d0113b60394350c6a10641340617a828905f23fa41728f7b05ee386c05182e7085a0c4c18a89db00723404085810d230635e406985c50b8e11947768fcb0dc248e2680c039051e3f6423084671f9635e402f86190a5e2e6c08490f31ac2131a5a5c9730f9b08cc3e649db85f20bd417282891ef60bdc1758e1a935b060411242cf910e2842144c82505ce42043528d570cb60bdc17a828f059e45845bf90872422377c16a821b051226b42f486c90d9641648ee85d90c16183486d8b4b1c220cfc4ed49ad85ea0bdc16782e72102421c07692111aae196c70c89ad1a02119470784590a8e46824d6c9ad217d0b3e17390810d4a355c32d82f705ea10b41478f830bd21b2430785d90de61bdc70e8e150d1a1e544a590a30f961cfc7c38d01004a0a745118515059e36d218bc6c90bd2196c30785d90dea1b2c7c382b7062e190c1709163247d3e0e8408d570cb60bdc17a82e71c323e0c7cd84e51c1e42fc3418465251a34027cdd081048a3e0e17a82f71c320a7c17390810d4a355c32d842d051e43243ca88070d0638847c18e1d1f3609cc8b590ef0dee1f2c70a928d230e412c85e8db49f374204341880705ce1a9417b82f5085a0a3c8628d0108ca383c09386191f3641968ef916a9f071a0c4038f830f5e4192864cd57218f196c85f50c580a63dfa85fc5f30d1942d685a8686a17b14545114d8d81ca04240298d8d226a2cd40df8926a16b10b418a860f0c7e42b65b69102a103355c789c65b135d3ba63db86f29aaf0bd484046298bd216f44d042eb80721c12173c6291aae461417582e705fa42347744edd88ce3cca175c6291aae461478982eb211a3b72853c4611e11427e1428ba5037648ea84dc2e705fa3ba284cc0231a2d37262a084589343268417382fb1b91355e412862921320b9c17d8d571b9142663148dcd05d2355c76e50979e1a119c69a50959e220bec6ec50918b8a0a12314c62905f20b9417a8825211a3dea314c2f505ee0be470d8d570c51423e1e58bd6a11b32042e39182a10b17a42de41178472045a6abcd57245d420e17b917d1c35384e85881d1832e0742708ce111c1e) (ReplayFast.packedGroup 6 0x3a45c185050d9a017c2168059046e089456a83af02fe16ac3b986850aad0b9e1b2805f0112016421383f90d161a9421685070d9a1fd432d868d0bea017c17384e50bf10b9e345850700b2109c1b2866700be102c17384e120f20cfc78f87fd138a276405d842313ba16ac8c845078d1614163528b6489cb30041d4876107bd0d965a7868a85cf0cfc4f141958fea44cc1f3828282b7373c1748ede80bf017c778805f09ca4224139911301d2087c10d86a506120064216819505ce01f459a815b100e45ac37b86f5033a04f2173c05f09ca422460e819580be1394844826f04e60984889805701d2087c10d914f22121a941848019085a01642058af70a0e056c40386810f661f143e0916b084a1bec28280d10ae21bdc8ef819505ce04f44c789f106ca20dc4df82f705d203e40248ee2937f09a41728da913634aec67d4837906e26fc2be89b113a63e944e549bf941e26fc7d28a3686cb277c5ce42e7870a0df4165415b8612006402f84e522260164173842702b60164173842700be1394889821504361a941b286d9104a2a321b2c80f00bd0d7607e80ff19f60b9467f42e780be139484482732226086c3528309003210b4173880716e645d437a916a85cf017c272911301d20d7436a836505ce2bca1b2c05f09ca444c10d835d22ea1f84204850700b10d7602f84e5211209bc139911301d21a941b282e71a0634c403e8b3504360c2400c878d06ba2fa2698c36500be13948448c1da29e444c02b932a97d310241c785f115592bde1eb8c1c86cb017c272908904e6444c02b80e904360c2400c805915ee17d41b8836513e12bde02c805f09ca444c10d82cb06d2102432b90be955b195c506c78b0bb11396184801900be283440391750d06196c352842d00b21ecc3fa83e71aae38842728aad16fe416c49c827304e23b348ef8af712720034041810f1c1d2ab602c842114190b4e00582d2943f477c3a085d8941b017c8638ef0937734c469b44e58dd61392045c41f011520de50f89bb110e2832282c6a50612006421686832159139602f8ef109ca016420f8de505960df46ab805f0d4a203c11b8a8d0db1139602f8ef105960b1402f86a509ca203c2da86d889cb09cc1848019062640042f9805909ca196c1eb827104de017c352842d0a0a0f64718805e8a0b1b3485f91df0842383a27fc5570b6a150c11244e58f660fe421340878612006421682d507f200743fa813d09fe14143a3405f810e20dc184801900b20e141b8825d04b6017c27242e78612006415782e706390d961b284090f1e1762536ce0b1c02124c70347bd8f7a1fd2524c13d13e1276e40487c6906f016404383090032097402f825b06e20e1441b82af0676484c190821f0e6204f241bc087106e154c957483780b2021c1bd83090032205c41b82c904c20b3c2a892ae906f0164043837b05920c4c6a289db010d1d5e1fb81e7084d116e308845a89cb1f4410d821f131e2ab409e43e78e861cfc2ec42fb8612006421682d507ee41d216cc1c10ae10ace3978a6c83471d5c1f34087810e139416c82b305f620fc5f482c304e609bc138883706260c2400c842d00b23c2403e819d032e068c11280a9171600743b28a489e1310b402c90b101062e2c007802f0eca3c741c78d3785c2174c1b34be987b20aca17dc2b305b2021c17d82c304e215544b946619932033c0c0871686df19843fa42fb810e0dbc16c42b385b2021c2728b2905f64944159877717c31d3c94b89648567021c0b282d905660c8407681a726550bee0b282d9010e0bea16cc2cb07b20b14165808704de0984784408797d2139469b807b00fe3dec161826f107e021c11e807501ca0c2400c842d00b20b648f6841f044a240c00b81810a9210fa481c89705c10b66161831504de09cc03a807f00f603941848019085a240c59a82d905aa02a47cb8427044a20145f0818092070394216812b12063c741c7871d084d021e3bb807f010d3d4e94b838e97d334dc03a80e50612006421681091ea6438c051905d12062fa47bdc2b31bd601349464be9a4fe0e3a481c90317d13d4e184801905ce463278ec30900320fcc16b8f97071d34de16583d91a6d3c4e8848b9b0b053c4601c925c9a6f0b14072805902ca35148c6827101ca10b4905803904be04347fa918301a6171c0f98f571dd921863888d368ecf21846d782ff1cc91d763ae87670fe9139655d84e49a033e5c32b8764859f2ca416784a489cb0b1413982cb1a0217cc20e8309003210b427286570ec1340616582c504de09846808f0996520b3c1eb84a49a0301640b2918d1a0234d276dcdf50639384632d85d89c1f10b41898d57127208946efc017030136a677382e91bb10b3e02c840b067e0d041674d8d8fea102437a87469af3150c3fa4d5787ee02a449c4d55844a150c0c04a1180b2102c19f83411f4a284269ac0e51a8934066808de48edf1ecc3dd87f48ec31d843b787f49a0310843454483885a419c2414c1d842a087c3c681a896fb034c11e87168ba3085c1118118843308641b18c8a8a83116496c85410ba208925a5c6550d192bde6d4905e958b1f9c3f986d28c0b18140a54a8790121f2a203c28f06c6101a4edc25d23052686876868c92bf203c369493584b62e1a0cdc80b1f2e2db43b941938326066c11240598dd60162491c15124e5)) (q (ReplayFast.packedGroup 6 0x7fc006800f137614ac1c74145972e017a06ac35924e5017e02f814513ae051402f888d032e056c06a810b101e15540b286d8832f051402f888d00b203540ad802d028a48fc866927c81ab051402f89d7028a017c44682a701aa016402f815b05fe08e441f8ac50daa041c0cb81d107ee322a17fc15b028a48fc02f80d5054e20fc44b82de854f051488c40d5854e08e40a2815b01aa017c02c8197064e48bc6ab92a922ad0a9e0a2805f02b6035491f922f064d05160ad8059028a0a9c17f832b158a0d02065c02d019642c490b4341805a034406781ed17b242c2195c82505fd0c96403873d0fe90bfe153814502b6017c02c82ff0daa2b14192883f12be1a7c1af862f15de0fdc8314325828a0bfc0ad805905720e1c350892685f30da420442f79fe20be417b8e48854f05141928165054d0c961ec8324864f0bfc41f4325828a073402f815b00ea202c19282c305fa0984001875b10161c7c389871d16962052192c14502b6016415c83870ec6139c5804145828a15448fa815a85fb45b43b9873b05090a2606391ea828b017c10482890dd6017c0a282ff02b61ddc928834117c2304a144c15b00f6051417f805906f60f2c1be836900b2017c41f821902ca056c14485b3251a47d42e285c70b92151c3a382dd08521fd2144c23d107e092c0ad805f0a024c4c4428aef0b8e1cc210cc6630ec1051602f815b028a01fc10441458dd60bf410c814502b6059402c82c304c2000c14442fd843205140ad802d05fe016417e87e70fda0dfc99487c685fb056c02c8219028a0594144c10b02122b644048a050e2e2b5c2ab854305d1086602f8208828b1bac17f814500be056c0e682c304320b9413080030206042c03a802d00b20a2474b842706ae0c9a10cc2610006040c084802d0432320405182fc828b017c0a2815b0776040c085810900ea00b417f806300b2102c1e58369064a1ab400c832b084e031c0f98ad70fee1f9c879874b23750cae0ad810b003200b4193c36308121f849948ad680330c9c00c432580be056c02c824b01460b6c82e841f14590bfe55d815a85cb0bfc7ba82e51e090bfe17c8af0837f07b433040d38e2e034a0cdc01906560c944c64133837e0894099840882b713940ad828f00b20bfc4a9880b0b9e1b4c026837b0d3e066a17fc4e502b61b5441b805f12a6202c369869f06f20bfc2c1881f15c90bfe02f84e502b61b54253862f05fe004c572437989ca056c40586d30d3e1fac14785cf0daa017c16283ed06f2004c16f858292a713940ad892782ca257a1f6c2c505960fb4142481f8016004c16f881e82b720dc02f815b13ad240e0098dde8e7b184422e873d22d51d861fc82dc8d7f1bdc284415b8dd6016441282cb0796056c21086be82b7017c16580590ec20f2c5eb882502b520de2728837193d218610b82230221056e863815a906f209455c84e48fdf109c4228aad08111f060058b868f7b0a143dac5c523051d864dc82c48df71f8466846bf80be0b145eb8b9502b51ab650392ff0d761afc1728f8e8d53017422e46478016032c82744e58dd6139402f888d07960b2a272c6eb00be1ae4272906f111a0b145eb815b00f23512283c23503ed1396375805f111a0b1416583cb00be2f5c412908d0b050bf62e682fc890744cc5d244238a364aba131c72f04c50fb6130800307520f4c0b287f4875f191c17c90b285d31ed43de4079980a085403c42d3821a0414112407995de17345d2405f80be0ba41698079229e1a940bf8f7e85a7017c174807906120064148918d1e961fbc3f287eb02ca1ab435482d312d90ba6174807900be0a448c68f4b009a1aa434483ae85d3017c88c807921120ebc8848b9b104a056e4df82f705d236a40ad84651a5d0ebe03c805f22323c4a18ac2150f1a41da17dc3e70fe90b4e1e78f970ee505fe00982d280f301e40bf8ef080f3017c02c829101ca0c5411c83af235e01e417d842307da249c05489028847017c14880e5085a016419d81d087db44d42e2928c875f017c148831500b2028c98783090032079c0648482862b017c14880e5085a016418a8235075e4b3c1f6805f0522039418a83af259e014c92443ed86761bea1d7c0a300be0a4418a80e500b23c54051805f05220c540648309003208d421680e500b2079c11290691a82173477c431580be0a44072817f00b20ebc78883ed0a0e108c402923f1716139418a8c2912d91396184801906421ab4354886088470fb402f817f1e220594272922d24910fb602f8f1107d90ebe02f83af0846141c02c842707ee10b4148810f0df742ec9244507a62e0a42272cecf07be254c8af877688470ebc02f83ed9a6a0a4217fd2510cfe0bfc23283ed05f2373a1d7c059084e0b5498743658e760f3c4d142ff85ee0bfc88c9251258619fa173c805185106563528309003210b44058b6d0fe905fe02c865b00be05fc21087bb0f6624e4009819505ce0a420cac309003210b43528683032a2dfa173c059084224e407480131aae1ecc3dd842d06b637d43fa913305060ebc11e822482ff211434580591aae017c0bf82e7083e08cc49c80e9124e2e0a173c17f0cb61a342e4868b0d4a01644228d57085a109c1f983f90a0e1b343fa823b0aaa153c3a383cd124e0c4c8a3417f8cb61a342f88059108a1a2c6ab805f05ce107c49c8de516fe) (ReplayFast.packedGroup 6 0x1646d585b703da0342040c0190116117c19580cb01160064147805f00b2275c21686a5010218c44058637033220fc3af867b064e05145c58de1062608cc27541998d4a10b49058d4f0ee20b3c17283792225020619581a5107e032c040808b0032275c216805f00b22e4c19c819901d22e2c2f686430c162f220d2c08101960694045801913ae10b402f805905ee191c1e68b7a85ef0064045805f1ac6032c04081a713ae10b402c908721123114407854f17924a9418a874681030cac02c805f0032022c06589d7010220fc17b8313085a2e4c19c819303a20bfa19cc0a925f10bfe02f808b0c1e032c6f0823b03510bde045801913ae421c02c805f019602043c6805900be022c5c98b7f08420cac41f83f31ac6032c1c785eb0aa61c9a040c6a5051e482c6a782e5210e183c0408de122620342172c0ed209a00b404241a385c22dfc3078b8281970bfc045801900be032c0d1808905ee19fc3b882e485ef068c17b801901160a44352842d00be01641bd90ff06e20034193867b22ba2e2c5e3821f2225068e02c833901160da41ef82ff0656006402f80890cfe0bdc14880cb0c3a102c0358ec711921ca40ad81a28673017c17f832b0116032c00c80890cfe0b9617287768657022c88c42f7811600644eb41a3a44e421a0adc5ed2295032e19f8019067226ca045c08b0aaa017c04587710656032c3bb805f02b6006425281a3056e19fc172c18914d61d9a0d1c05f06560bda065c2e50656016402f808b003210b406582c102b612941bc81a31a9e07bc2a881e086570a3c172805f011618ec02c82b1064e447c3f5875f0ed20dc42118700864f10b4190831d171a19ea167c42d064e0c72045c08b07ae056c02f82cf0c1e17b431f42cf80b2017c172816501160b3c17bcb9705810b3e6b582b1070a4134190408b859e022c0ad8019094a0bdc594408b81160b3c41f816505ca056c00c805f00b21ddc1a1826f05820c84858821f179a285c1d842cf80b20b940b2805f05620c7419080e901da087c19d838502b62f3417083f3255e146c524408b80b20b940b2805f059e0ad418e815b00322f34776803901150bde00c83cb14210b3e0ad801900b2017c172842d0196059417b82c104c209bc16742f7856200dc382831c85cb056c0cdc0190411056e02f8b9702b60f5c02f815b057618f40cd82b505fe19fc2168165101e0164844908701d22e2c3fa833b07760df41bf87290032017c30e8059081643647c8852705ee44fc172893b15110b9600c805f0c3a0164205806b1192274c4ba8a3c82b70b9402f819b0c7a059431c863300b21bac160883f04de09c4189815b21b10b9602f819b101e10b431e81650c66006402c920b1a9e033c01b82c104de0b942a7904d222631143fa874700ff1bcc03f42e583360064407805f0c7a059490580cf006e0b0413780d100b2002c0f381ed19320cac172833f12e10cae2168c45062635543fa419b80be2e5c02f863918ea066a17cc55321b1066e17f805f0c7a059431c819b0dd620fc40782370dae16ac535844103ee00343bf419b85fe0064375867f09a2017c31e8165101e1b5c2d582ff107e016410c86390c6629ac86c84410ece151c295800d03121d5416f87770fea174c1e58746822f067c16040738c7218cc3f48b030656109a026c2f9084d006602f8019068201341af888c809b0ebc072842d05fe017c1ee8d6b107e0e1c00c834103360134190860f226a0fb4039811687db0e1c00c83dd00be0ebc1a0804d085a0bfc6b5883f00b248fc5c5867a87bb0bfc69a83af86820064446438780be0d0400c864486e702a41704341969e0bfc02f8387068215541a0880b00be18dc17f801909ce0dca1c3c6cb0ae50dce08a86d7133248fc31789fc86bf12bc4d3404d809a0dca0a2c6311236440c213407f8dea0e3a00cc14506be067c0a282ff2362038400c80e306be01fc11c81e486bf051417f91b101ca0d7c02f91c105760f741d78bcd15de20fa1afc14500fe017c02c863d0c6605941af91b1022a218407280e10d961b3c1c382bb07a220fc10c82df0fea174c3a3854b21b10e1e03f8239236203840718267238207960ab81e486bf017c0a2805906be1b2c1eb823900fe1eb42e8871722e62854826414580be2e5c1f6886100be0e1c2f4814500b2129c3af876d0caa1a22253c5e916de2c643dd87b3165d0fde20e867a87db20941c343afa0fa017a1c3c05f172e0bfc69a805f172e016417f86eb107e08640a2805f10c20e1c31d867b214a18ba1c3c83f00be2f345778d4486f331140518a010cf50c9e622867a85ff45f402f41a3875e0b940c481a2854f1d1445641978f161e3c31a414580b205144c28197028a017c31e81650c7218cc02c89c906be1b2c36482a70aae49f42d18ce5084e0bfc1b183ea854f1b2491d8a2d139218e4153927d19ca23642a18df0854f1b24365923b139218e431985d107d60a9c6f582c124620da419387ee86bf017c31e834182ca3d52195c4290fea437c50643279606419217fcaad084219f43f783571b190a9e36486390c660a9c213894b20c90a9e55690a317fe1d1414282d7229d046e08d88eb05fe1b8c15384f5024639ca17fcebd25a63e620cbc14500be01646b5803709ce065a153c92911364a620cbc5d10f5a49f40f98b7c828b051455c415b8882))) (q (q (ReplayFast.packedGroup 6 0x187e014861e84d70254135491b81d6132247ec72f02ce0802472c1a707b2022246cc5e105c523361478c8d040921f60d380888d5f202456b413b97ae442409d40ed8d5e03b40788458827721f45cd85c5027522ce0ec81db1b751ede3d787b7165d22ae7378bdc913b41bc5d2489b9c6e03e46c948979a4a03e46df47138b5a1c4a446d2111bd613a2445d08f1139221607c8ddc90fb44245cd8561164e0c6a41ec26f058920de10d821503e920ce13080028d631ac43fa40eb81d63362413d2910b75207e26480eb18fd205e3f28f72902b24846ac47ef8fc63dba3dcc8b3173e1ccc5e746b1870a1ac23c7d0ef0f951e360ea8e468f171f844b041618016058209bc13707090f361e680888eff3c3c72b81d71b990ff633183fd1fde3562337c75500260054337475b8ce61c32387d1dd0e1d19d633a8870882b182c03340b9882a02e222bc45708b21734838420d841a117400980ef18fe131a1e2c3c50eb51da604d86d68ecf2c0c86541bf81a2033c00981be8ec328fc1df8a98882f31dc4da40b9882e291205ac0b9152202d44ec475f93ee0f244da47258b3a1c921e3c6f3139d0f161e283c713851d76005845c8c5717944988254875b0eb41c741eb83d609521dec3bd156502ee3158b5c817302ec05c89c48eb726cc1e489e08e1f476c2ec4405880a29e2384c92106cd19be0e4805c8b771c3c2dd8708880b19bc53d42d58806101416a90d68eab1d5422e44e78832139a3aac7930c211cc60158b748e03020438081b68cbb07b40f3822486f300ac1bc436f86de12122e9d2ab0ba635c21b7c65d06dd1c8e39187308e8b026c8c681b68cbf145c419420b8cc6197c3ae4089806622ac044820b1d9d1cf624e848f1c591cde7eb8e3703aa3ac2398d0e90fe91c9e04d918c8e3b0d6c3dc47139b461fd2380c09b1bd513963318b8b09ca0b821bac09506e919062f486410b9a269a37fca9515a618b454946fd80324ac459c408981020222368c01915b51246147900083d312440f446b990023352356c3c91ea11a9e1e588168cc31fe433043f3851e3b320c5c22903150c4e32c83f280f30c4c03c46a590023dc2350d28324251a7e00c8dc68ac30a3c4b7434d80320d320e3c6a7038d05c60b9897a80c305c403041378dfa04da285c5610a42171c24580170b92142a33fc6830d020a3c2ec438584c20e12135c24104d519de21b8f4e8cc30f0c413418b82d2062a323c01910f918be0158c5e8c370c145c245d1886e222a04dc0190135173e56f834513dd0ec61d88ab0876b0ed441e90688b4732b433b451d8ff2147202cd17d00b111f623e91e1216d160e405877289d7125c7d544e784561ff447244e587fa0e42268c49711990bde5dc82f6895f1a0c403916b21de477a252c63d039a0e1c0e68807158a49e42e786a112aa1c42250c30b1249117e087810704490ee650f87f485f72c845878b4716760bec5aa40d581aa0ee2207c1d91abd103606380c90039025e207809688132a8c20c8b5687ff20043fe8b6087ef298c20c8a3e87db05a41f643f38be61a342208785001a31fa1f6c18f1f1221321eec157029e00721edc52d0a5629921dec3c7077a2c821bac02906e90f3e1f3861a87630f1c1e28a608493479c12443af9c1a127c7e1438796d61cdc4d14385800644ca1bec51b23a90de621b8f4c86bf1f843f586d086bb42b48aa4113847a044a1a1c1c10ad90d067878d7505463f8a19fc51311f90cee2068415157904de1ff813706cd0cae6e68f0d09363c3a193c1c1196d0bfe85d89ac85f7133c53b42f78de61c9a048c02501210bce213835708110b962478e2e85b70bc41828df2859f41a483383de8493070c21342458cc60b720a2c415028906962fb8440834737641798ee6833701746e4822483330b7451582da832b0dc41bd83b48303182c3a34145881a105c56141178d021a0c87782fa814f1ecc32b868c81171ce40c0408189ce0912039c26100060a1476a832c80bf17840908d7c80b31bac1654019803201cc22f805f010201cc02c80a7056e17a404586fe80b3022c039805f010217a400c86b900b20ad437f405980be0164039808100321ae421684a7022e17a41608b0907ed045e045808100be0ac403985e90dfe029e039819a8117020402f8073210901fe0b3929f24b101ce02f8a6b011601cc040805f0d861b242f4828f00b201fc08b91132112087c076860f22962dec1ea83db178d01fe045807300be01fc8899089042a087c15a91ca811701cc040805f0d861b242f4828f00b2022c08b91132112087c076860f22962dec1ea8771178d022e039801900be2e5c04580810d9618f403f908905620ad4137896b12fa0d744b8407f80be01cc04086c90d961f7c03f82b5210e021e10a85b680ff016402f828f010201cc04386330bd2196c2ec86c9085a1b0c03f40878d921b0c21685e90c66196c2ec86f51aae18f41bd82b1007a4abc76d9087014e087c0768086822f10b436186c90bd2196c08b8b8b07f2003476d81a321fe183c8a5824907aa0f3c1c74117885a1b242f48195254a4552039c07300be020436486cb0fbe15e2039c05f01021b243658073042e1f7c2db40738032275c02f84d10c7a128404086c30d921b2c147861d00b2102c3ef91d300e6428c39488c88197067408b408b8032017c04086cb0d92) (ReplayFast.packedGroup 6 0x342a09dc30900d62a24159869b08ca189431085d11c3d017e07c80491ab63674691805f1a79034e06980f90092366a088c3910c520d9c3879125108904361c886c50d9a29941d283cf217d04164bd861712a502ae7758a8e80af0b14884813b050a2e9402b80aa8193043408887cd051e043411a803501920414063815320d20b4c91c91e702be02040db415f84f22b1a0a9c035033e0f7a088c10d006a08d40cf83df022241bc546411181920414063865d051e41a2071c0e501c60442086c035047a020404d8519036e038e01c8e0281a7342c72384651c45016e11e8a04809b1fd41d4832c806b013401a8b13051e054c0af92731a8900d6026805b051e08f401a87ad0232248c069405b809a0e041e5917d035a0414086812b051e00d40cf82c5209e0074206839b0a8e0782026c05b0ee2016c040907d00b6013424182bb07760f2c11e8a6f15361f3486c8725010208e40ba80190c3a43642a382fb080a063420487ff19ba13f45a4404d80b60aec24182b507960f64026835b1bd6108404084a7033220fc08a90d9099a102c30e819f1536151c17d83fb149d013602d8483022a138c15a809b1bd604543fd906f01020f645e683cb08160aec30e8d45080a038c577912709ae1fa42d5804c89af37b42a24483a2fa016a20fc82b099e2d12202c01902ea0bec1fdc8c91f4a27921c4cbd108810c4671c8f310e8a40c2039c9251251016e03986eb00b61eb41f581150d32045416283cb0f7901ce12f805b8102016c27186eb00e60c44557868b10122fe411e83cb07220e2444e82c487130414162897510290c46375805b010201cc072823d107a1a2c404819f07b20e441ad8921231a459c1fd8953130a13fa039c05b0102138c34587bb0f662fe411e86eb00e629bc04082c520de1ac41d48ba480e7016c040868b0dd60b1418887bb0796109491d80728623016c040868b08420d6c6f2918c85d30f8c2a384d680f3067c0409241033e0204202404d8a0e013202dc3cb00b61bac03c839101360b14174810d020a248404d85b31ab21ed44ba42e9821a04141c882c5033e09c4905918d09ca0fec16989170b6635e203cc3d90796016c37582c500f204348c180390b8a4c1c5d24079833e0b1404d810504e6463403c85ab0b661f1c3fa875709fe151c5c8918285033cfc2328f1880f31fac622918c80b71bac16283bb20de016c1e583d9047a138c0888a6f209e2e9407085cd091201e206bcb11066a2d7a03cc23d058a138c537801920de235c13084cd033e02042d587cf0502151c17d8a4f00f210240c68627057e1ffc66e8b1680f308f4537906f11ae01e202dcd3507b20f2c205906f0dd60b1411e904f174a016c20f8421047a04442e68e5300f302044e2823902ea0b1411e811100f220fc271826101ea16ac140854705f627844e48587110e2c8a02dd06f058a08f45d2805b0a0e165c21285b10f26120a02dc23d022241bc1628ba50b9a394c30b805b209e138c20584cd084e0c4417482c5047a044403c883f01ae098404080f502ea08e44e282290502151c28d82fb13c227241c4857d08722d4458e8125168527863138887163d08e600c823893bf00f45c349dd8102026c6f589c482eb00640cf808102e9271600c9179167111ce00c84728efb17944ff8abe8c231df473144c18c221172055c4cb01561304660474589a2402a1c4d0371c82127c81e4281a1b210f484882c484cf02043a2419f9a6606a40cf4239a50e2a9a0f2d2af059506a62a991c6833f155411c87fb033e46040d4419f8472044407380e30a9e04542d9808103ca191407288610aa6060c0cf911908b2468421f8389087a003c2e285c70f3a1afc1408aef0bf220fc4e241e58472044407180e10ff60f5c0d4826703c911ce2398b4c93b34acc84e44c18ad2122a1fdc0a912420fec69b40bb8982354405d49d38bf64a324e7c52d0351272e2f085df0bba3d224e4ce471e7e410c2689016938b13041a989c48f1f1a2c5fc878e8a33020428c465f8bc6197a16dc49f1595068e50181a305b6280a2c8c1d70b2127168018ff91d3a251478d42b38e5a0aca4e1c01917110f3e3418681079e045a4dfc09b1ada08224ddc09b041210b43fa49b997f21bbc20e87470edd26ce7d28a5e934749ac90d919c93333b4469e43978c521d1c1cb49919c8e342c1518dd68d6319543584955870a0a1244dc9551135263668d8e910546395a08bc42b022d1a6634c85388b87124c2e149718f4625c2466c7c311991cf624c873c930b20244c844d1860a1342353c28f0d4d01e610d8078879b0f2c1e6497d849a295a4bdc24b1c210d560b683548a8301542a0435d94120d724bac429213d045e40381168b8714442e143d5849a0f52121c021048525c62f18c9292df0c147a344a1803212824b6c96103b607646d9496b9b7e392c28a8e3e91670c8476d821b225907ee8f381fa86474b2c10f83228e6f22cc39b49619cea3e740eb8dfc92ab03fc07e8d0a86770cec4f4482390462ce24a9c3fd0fe9252e04d831d0411165640485951f3d24ee13783b68abb0f9c2ae44c58ab6286a261cd0700923642043c4c3098a1f9404343a588560e9432a46ab898e1314355845c924b249428b85111d5d24c640490ef132122ce4598f789253249481185151d61249675b90290a2640ba45ec00f1179)) (q (ReplayFast.packedGroup 6 0xedc32a41258d961b242db82170c6617a4361828f024a1bcc4988cb8824b1b2c2a386c90b6e085c31e86330bd20a3c2ec86eb0caa1d1c295820c81ef14ac147863d0d961b242db8217063e1fa409280f71972151c18f81250c7a18cc3a386eb041b29ac45740f781ee2612092c633024a151c36586c90b6e08442f486c3051e19642ec90e50419049618f85470d961b242db821123a618f431985e9076e0c7c36586c90b6e1fa4108857108161ca4109822723a615e431e861d051e0c8c00c812513da1a6c59d857d16b50ede3f48cb90cfa0bcc3a3431f851e1b2436585b7042e1b0c3fa85e9063d0e0685483d5076d04de1e583d7026d0c7e319839a850b444c18f838105090bf640582fc88132e5c22f88330475101629691f487f725cc1fac053047503de2f880f70f6d0dce072811883eb3bb41b981f487db03b491943d1806a0b2a17bc9210e120bdc1d58716879f19644d743c194662f921d9c903190d0ea627d859324e90e960cf89d6861f1b8c385420d841a207c187439b8cae26821cbc6c90bd20a3c85192a51b06190a1c0c63305950dee1588fb686d7067c11d4367804606761518a22805f00bc0ce851e86af0c2444543518ee2455219cc3c11b290ae615c8034866b1c044eb42fb900e0a4217bc01d04ea0d9a140c2810b422ecc5f541eb8bca07aa169c43d087e17143ae42bb9dda0aea167c5a70b4a2eba15dc33903ed0a068c085a1084a20940fe427981021c9c4e2423b85860222086c02906a204320abc28701123002080c10b006a0b3c16940f7900e17ac3d786810d863ba460b408b89c2422a036cc290115015e02b8a3f02ae2a7402b8a3f04762a7c13c806d01ee040423540f780ae28fc11d8a9f01ee040622482ba81ef231c4a688cb1082230c49f88c111b6015c51f819f138e08ec54f80db01ee2a9c13c806d095212b457484710faa1f6c3ec8a97154a08c41a28101151e125c24a8281085e0bec3d58aaa8503015c51f819f138e08c4463894d119622ec0928aa108661d44059840b0e061654555423b824a03dc553880f09c22ee421e414f84c24842036c06d024b015c2a98a3e80db01b455380f780ae28fc0cf834b138d01b61408057147e018c0cf89c700da2a3c0a78aab066a03dc2528aa881ef0bdc07b8a9900c6015c51f819f138e01b4547823b066a46042eb40f79546015c51f819f138e08c41408983066603dc54b812501da2a7c2709232866b015c1eb8a3e85ef015c2a78a3e829f015c51f854f00ae28fc0a781578aaa2aa20a7caa100ae28fc5518795033e271c11889830e0e0f5c0a78a9f01b6049454c832d0d79053e3a48057147e203c11d809b130213842bc814f15320f047dc8ca105ed053e21585d7029e055c075891b0326237c0938565228e0d5c337432d87a209bc6558177062a01f44c743238d021a0c2ae42fb8776129455482fb0c3a0f043538a9885f7015c51f8807013626043e98a9907a209bc9628cab0e7e1d0c33f86d30c7205dc18a807d1f410b9e1308dea858f1cec8ff41218dca0484302426985ce1e043c1863506c908e60b48b62831f2034614842b09c6444456b8d530ac6049c3aa8d1507ea0eca02bc057152e08e4199826880af015c0c7842d0306026c4c082fb07760f243b08aa904de1cec4068aeb07661fd419183570cc60b8431a90b10ee60ddc16342fb85f62a8c02b818f138e05a404d8b63109a23dc1a58aa701da0cb458092331552113454f432d831e271c17d8aa306962a9c035822f099a138454f80db07d9015e02b818f81022a9c0c78347151d063e11782fb154605a40c1809b1bd609bc1308a990ec21ccc93588a311fe2154973818f153e018c50542fb85f6153455442fb81360bec55387ff0c4e08e41a58347138e2a3c6f5826104de256c54c42fb8a8e203c86c91a10d3d0a061408081138e136c54e42bb8a9e2a8a140caa709b22a7213cc4d509a62a9c134c081138d06b604481148233067c04481188333067c044415f82be0cd4635415f833e02045418b1e8277209c72c4111805220c405e40858112067c042410d80520952069c6fb06d502ae06986cb01561902082cbf91831034e069800304c210ac55d85f30dd610f4162819881a7017c365864100be02ae36583d920f9017e55d805e814f254490d86c080bf2ecc026c8250099015e00c80aa809b46040af8057021a0f5c1e583d9055a04141b4840b20960a1c2708b9b0d8a16ac36686b3077617cc5c3843d0a36029c005800d0a1e151c1c287f5009a09f43a386dd1972108449c801901a609443088111026e017c4d8413793ce27dc7d289b482230a040a940d380320c2443688711106224c1a680d30462017c134889502763412082c6c50d9a0a3c1c886290be62e1c21e8105001e151c0888137072d04360af805723020a3c08641998aa2154c1ef410d8d8a1b342f98b87001618643fa80a70219015e0af918103320f2c1ec82ad00ae1a2c2f9843d0a8e26e202bc5b30b5616d41c8828f0d162fe4274878f102e1f2c3f785c707fa015a0ccc15f0b6626bc5c38655001618620afc15f126a0b120afc15f0d8a1b340cc85f3087a029c2a885530fea0f7c3a1873f12f60c744eb419982be4604147810d89c217cc375843d05d215442a9810d07bd057e148828f0b5616cc162837b0bea1e3a0a9cd9b0092) (q (ReplayFast.packedGroup 6 0xfc5f78e25049e0b948fa8d0d008a2ecc433843f087a393c720800d001e171c2e4850b0912142472384a30a660dc417c8e5886e321b44398813126611542df896885cb0b942958e4f122a0dac28d8e4086d721cc49986e312d2149c72342e5849e495a01fc091007e0b921aed1811b8100fe2d5803e8633028c8664091a55a00fe1b585e5047e0d7424b84930c9e10dc72380390032471c8c0850f0a3614ac18c8ec1206e41140158915063e1b8c436847710d623ac40884f5007e14cc22983891ff5001694e800501210dae1ae849306d61bac79f436b86ba125c956906b0f210d761b58e2f093e405c1ae85ab20150dae1b591811d510dae1b586eb1e4d0dae8e3803924fe407c994851b202e40443d0831f0afa2be21aec4cd05ca471c24c8527202d0c7e2f186e30a2a26f447a88eb10ee24f43ad891480f301e40cf8081248d0b9618f849d05c90c7e18f8e3886af0dcc390432f99a60cba069c5e501a504ce214813286a31f841a8433190120cc2045c80f011509d6040827486ab0d549354289846a0a220fdc28f03f501fe1e1807e86a31fac1fe42d5851e0b5205cc0b907ed0cc63c2897e865f1cec45643278db203dc36b42fd8db202ac36940b5816a015c19889d485f3343414e8dd885bf25ac16f804d0a26391216fc5110a2e36f2156cb9706d50aa619786c08533028c56c427584ea2fe407286ef092109d634591d1084209d414c91d10f0e2a1a152c96d12c2381c0ea8e7e85330a6432d82df01521bb48e84299833e196c95482df053208f41d94299a552196c16f871d0a8608f464342758be216f2122c65b049617a407b86c325520d741cb860f0f0e3b6c122426d8be632d20f1c0190b9d06b60cf81ac832b00940158d2082e7193c247862316d222fc26e90aa82e3200c3fe8bba820b379c16440fd80322c12060c5ef06f5013602682f90181013606085ed0882002c21e8b971a56013407e8ecb02e23a842318eb70aa2041207ec0c10bda1104005843d01fa3a840b8c60d21b903f63758e670bca03042f68441001e0034005917d1b8a10f45cb8d2b009a31442318eb70f22151c2d985b50aa23b1459786450c7e2f34143860f157e034c735886d1d5a21e424585690912267425a8395135903060608d2b01fa37140b8810b238e154c858898682e33adc07e8dc5104a3b2c0b88ead091e3b2435a80c11a5600cc02691f5051e11847508055255a146c1a18ec51d7e156c5db41719d9203f46e280c11a5600cc628918323ea17142e385cb21d61184750805507121b8410283270a9632c445e40fd818234ac4e98e6715763b2c18280fd1d8a127c7658ec9009a1adc59c40fd81822b3469540d3892e025455f81e30c9e125c182810d0afe1df2060cec9018237142328ea1104a3b2c35b846705323adc6c58ead255a1bac3278ec51cce124c63d40c19d92006401080f901fa3b2c0b880d31d5a0254060883510ea25744ef8e6682e33b2407e8ecb0be6034c2268eac81a73b24069857681fb119475080fd093a125c2128eb681fb119475086b70bba03e401080af0032018c026847d1d5a2fbc08a8a1c809b1acc2068d2b009a3b2c00c80fd1b8a008407c81711d921b542ee84651d422fbc756849708f905c62068d2b01fa371407c80210032013476586b30dd6399c14e8d6715f621d4438883511260d341848d771d8a127c63d81f101821924738808d05bd03f607e8d131ccd03f60b88ead22fa013420680fd1a5505c601c840d1a560a7400c804d1ace009412a887112563b2c35990b7092611c207ecec90daa034e2328bef1d4101360268287081a34ac14982a9054a39ac7648e850c1e0d42026c04d104a3712026c40d1a56020407e826d1cce006407c89d5009a020415680d30d9a05cc742809b003217d4206825b06e205c4137827320ae105c7bb8735209a0fca0b8ce851d921034695817117ae13ba0b8c081051e09d413b8381022e0bf4124875f02e20edc8d641739d0a10bc74a40d3855a3a1404d8019010237ec0a690570ebe05cc21781951d290136040801913aa3b242068d2b0d66314473582c90086180c3238309061639c491791d101520134069426d881a34ac07e8ec904da093c04086b3003203e461f846513aa21c475082cb11260d5c1a640fd810203dc3658eb7003203f44ea440d95761032238d3291d89113624a87911d8910965f78eac881b026c5cb895e87ab00c404d8089074a05fc04242af80a60abc042437d805a4cc2191c6cb0c810a6613686eb1ccd09b673582990086180c01285e10aee133400c89570fae21b443c88bf04da13bc1918dc500722fbc21f88251d5a143c76593290a363b1475f84931096156c53b847e864739ac00c84ef004a0a644ab8871125621d441a886d117e15dc2f083231d962fbc2d78eac864739ac00c85e1170e0034012829912ae21b443c860300861f5c184922f089e39c218fc4972015089e29d8e3e84271bac341928d01ee020416580ab0dd64a3416282cb0882002c403828f0db214a471087150ea60e841be420d85860e144c4412581020a0406840f78fbe436436586c90b6e085c2bc863d0d86187404080f7024a102c106876f104a1ca45cb889b0032084a106c6cb0d9216dc10b91d30422151c0928cb90419084e4fb88c91369083631e86330bd21b2414785d90cfe) (ReplayFast.packedGroup 6 0x1a9c58a40a7803201dc52a816716761cbc1e48801065a02044f5822d05e203f45b38927166616a406d806b014e0bac3098201069e06ac20583e50e062c9489689590d2e0e32196c01900ee295404089eb045a1874035801900ee295417880fd10020f243569093162a24ec59b42f587b20bc216bc6c10d4a0d3c38180d284630f2c178422385e20f5c03b421f84460bc4183843107b2087a111c40b00320c1c0b880f506762ce402b82231006106459e878705ea087a0b8c30704620b5c17880fd01ea01dc00c828102e22ce452a89dd04462c54130827104e60efc196825f172e3ed2196c281167a138c9478b330d2615342d58b37089224dc7d3879b1f450b5e17880fd04de2772118c30700ee0a040b8821f85e203f400c8b3914aa2cec4ee862704c209bc4ad8b1480ef0bc407e86eb00ee0b041378261066a0b2c31e80f700322c54540854f01162cdc2598b3280ef2aec178833501fa412403b82b7124d01de07e86eb05e20b0c19a86390c66187484380e9043e086c844904900fa01dc0cf828f003227ac59d870504620cb41ee8361162a17644bb82d708161a1c19d4335833e0c1e00c882285e31bf404086d085d708b47b240fd81fa0ccc00c89eb01022712172c003254a0e1416442a98962115a14ac03305c909e614382790112069c14a828707aa09e214dc28710f909e637585f8843b0c1c88540d38dd60e42037c06f1d2245f40378e911b6a034c5cb8d1a81a71bac72b82211d262bec3758e57053a01bc74885ed01a61e4474740d380de3a44438892b10ea24441108e930dd6395c24f80d31d1243642878bb3009a1e8439585891b0239b20f8cbb3009901be3758e5704423a4c30e81f1131a0aa474782eb1d1601bc6da80d304f23a22037c2eb1d160aa474786eb1cae07c468d80250c3a26341108e930bca01bc4ab8871125649fc02687a120fe0874744406f8dd6395c037822105363a4a175c1f108ce346a154c1f11a360aa42338e8a8553088474986b70dd618740f8898d1cae088474982791d12193c9568db5092e186a14dc2f105d639b213cc1f11a3608765f7821c83e34a342fb804d00661bac72b82211d264ca474787cf0f4207c46da849f060a2cf20f8c0030dd6395c11f82211d2607c494685f7009a09e4743860100664ca474791f50a363a342e18e890b8e068213cd28d23ea01bc99685c5053507c6019806f1d1611042e284611d0e3b64996406f80de07c468d406f80de067c1108e93011201ec13c8e8b093a123c24c8db51d123a3c8fa859f1ac109e61108e93021636d424f93291d1d07c6037806303e2000c03782211d263a2c08a87ad07d6123c7448d6111e2166a0f8c2211d2607c474384651d2245f46bb8db5093e3a3a0f8c2211d262fbc7448497092636d49568e8e80df020400c8b390032088474986b71d222e5c8be8db51a36067c07a8a550dd601bc72b85e5149a07c47448e6d141641e2110c8251b6a088455d8d1b01f2088e00c89eb04ea09e2110c8251b6a17cc21e852b0a4e3a3c24d84951d163a2418983cf04da1b343e5421d88ca3a1a10bcef70926127c719420d98a621cc499874f0a2e1e842dd41399a8e1724897400384460e5c11086eb0006098409c8abb01560b0209cc2210dd6000c130837505820f641dd8397058a45f430e8223099a10b419a820d00321fb421487e7042e087421587f1137604e44e185270a5614b43e3868507220d3c2708547149e0ffc154437584461fb43f987e70fe22e5c1c4422384464a3411183350b8e304429383971576042c3758b9701ea00642718485076e33bc6168ccb19d212541ba43b7866a088c60885c7072e088427184850dd6146c296852b0a4e042c07a82870a1e0edc1e18c31181230343988c2287870e5c111810b066a149c60886eb01ea171c2718485076e000c130849f13b90ede6628c6709a2309a111c2210dd6000c1308223042e0b142f684f8872f0cd43f38217186d08862168220866b08342168335072e0ca404491c710c10e5e86c86eb000609848fa82c4866b43643f987e71f010836216820d0443000c1308334841b0f5c0cf8221042e08344e78b970dd6000c13087f30fce10b4161832915761b4a106c19f0fe61f9c216820d06524a2c7c0420d8dd61fb43f3842b085a4a2c1064139803210ac216813886eb30b4637837519950e2636989ba82a3075402b401b972e067c0708089039a417200ac01b002a05446ae41db9d3e075c71341d583aa3a4c6e181db1d850e060eb8da4817b03e405e4037806e4972149c0450c0e0a4c22740cd9416033207fc0ff13e907561c081d903aa39221c0ce1b03ae3f921bdc37b03b2075c70c437b8f1a3f8a1b9c12313b10dc6372910486d707640ea8e4a86bb178c2d1870c85cb015404242d1832a39740118d3a834343ac019810b096a242c82a81d10342020a0d1c1a3093a127c01f82e505a20d745f7902b204a142c21e435d9ff60be47fc42e5893a127c01f886705a30b945f782d085cb149c81541a383461bac6ec41a3807e0b9471c84991c8e068c72082f98a161484221800d001e174a0d1c1a31766393a0d1c2f91b8200ac1728e390932391c2f2824f007e199c18f85150ab2011c0d1891510ea21cc1b58849126642843358a2685f30b9471c84990f7e391a172c2e506b90006000825885cb))))) (q (q (q (ReplayFast.packedGroup 6 0xec296881d088613c42e48d26862704ec1898cf103720c946759181189e009c0eb82f519c2146c8fa8322864b2b34191c465180507fe04a85a90b4a07fa189c13b14d617b46278791004e33ac0eb831283ff125463c81fe862704ec5358c4f037237b467082f5988613c2177c5ab19d50bb624f8c8884fb32a417c8cb284db0c144ae41ff8b4a1254642413b84da20940dc85f305ea07fc09d82ed14fe328c13e8d7719390bb60dc882505ea09b40ff813b136e1bac1778c6d0d960bb461d42ef85de006448a42ef8be616a42d2886d117e0bbc3658cc9064a0254324848085df21cc499886d117e468428785f3135e1a2c2de87950b761d245e68cc9013a325209dcc2118561bac3658c3b21b228bc1918c0f179a143c3ca82870e9204ea0ffc1ff088a302a0ffc5f30b52169437581ff001231346208c350d9630ec19180950bce16f4324828718721204177861f11a90bd62f9826d104a111417a8c411816017c24a879118910bd60dc882504da0c4c8d0850f170e0044006800b0dd617cc94689b70b4a1f7c17a838d06be31841c48c68871b16945f88bfb071312542c5435f8b4a09fc43688eb137a0d7c2d2886d11d626f445f88ed092a146c66d42f5983e303c5ed827f10da22fc232809d1836305432d85bd05c21a343c382f4862717cc6108a7f04fa1f7c64e427d8b4a125447688d1103a243c13e80090a2e321213ecd470a4a143c2788a7284db17cc1e7826d06264684220800b001a004463f827d0b321a8c17a8bd2864b026c00c85a90b4e1a2434686cd051e0e243c2832509c22d021c4c5a90b4a13845a1437d8a3630921afc51b19850c9e28d8a7285db195c0538bcc855f21dc48941b9837233dc157882518650abe15781b919ee0c9c667837d180e26a41af8c9705da32fc2328c4b19e90d7e049823f064e333c1be8c07004206e467b89a9088a46845f7804d0a1e32fc21a804506be320c091881a864f06e467b85a5088a17cc8d086eb009a143c639805f092a33b45c08ce3190618bc4778ca5119e26ac193437d83722aec67b4327813a325a0dcc1b9055f1bac639403180620aba183c019053a09520dcc1b9004a17941838c3322fa33d4151832710da095a193c9a922fa33d42d485a50b4e22fc4758465197e2fbc66791c70c9e11e4240850f0926001c67684f30a42338a183c30719ea4364535850f009a0c9c43688eb19060d7e28d8ce2864f2bec0dc4307860a06e44d485a912ba21b445f84650c4632fc5f78cce8373301c0dc8c3300be127c5668cec837306e466792ad19da0aa6249805e837326a4085837c833700fc818416f86be432a02ec2330aa601740b785ab033606e421f843d1de600342e3821b0916026c26541b9833e05bc0dc85530b662ddc27441b983720f5c1d241b982aa05bc2d581a9046607dc2a991f52279066e0b785ab0aa608cc0cd416f9a66154c86c8553046605bc2cb819b837a3bca0b7c05d0a9e154c0b78819087d05be4338ab680bb154c119854f00ba0c1c2e2843c80bb01742d6854f0502165c0dd838d00164ca202ec54f046606e402e821b09720c9a02ec54f03720aa42d981550aa60a0411983eb0356066c02e816f096e0e242b68f5707190fae0dc85b30a9e0a040dd81bd071a154c98141b98a9e154c11982e91de610fc21e821b037206f400585c709161aaa193c05d08b105960b2832687bb0f747cb43e5a38e29ba1eec66304610d1e0d88785068d0e060408b97006a19120edc1db1ff90cfe7e08fbd1c163ebc19f8e828543026c3e88208852f3cdc0eb8e5e851734a41c08d0e8343068414582a11ed906867a282971dad000e00181a08767000c1d943d58006384a142c00305090bde00182f687a3000c1e84101800604021e3c003190d0ae600182b8806b000c01a43c380061302064c003019106fe00181be8773000c4a943b780061c4a1cbc00310290e4600183c686a3000c1a8438d80061d521c4c0030d7d0dd600189208513000c144420b8006082a1b7c0030cb90d860018722868f000c1b7433b800612ba19ac0030edd0cb6001845e864b000c1dc42ff80060bfa0cdc00303350c1e00186a88327000c0c941d18006074217ac00306490bc6001845a85d7000c82742e78006150202ec00300b90b1e0018cd68463000c3b240f3800603ca112c0030ca9088e0018d58843f000c952420180061bd209ac003026904ae001812a8363000c3fa41ab800608920b8c00303621bda0a2ca610c4e297a04bc145012d03f693588a311fe21548d984652339036e1a2834713f202045af4097812e015a053c0030cf501de114844a80bf088c00c80771676017c0538b15013603f452a821f060e0b9c443407785ea01da02fc07705e20f64001808100ee03f406d892700be141206dc019010227ac0538b1500ee0bc430e863d167620044bc83d714a9029e118807680cf0c7440380671bea45d203bc09b05e203f405382c7014e006403b8a5501360bc407e828f162a036c31e84a517fa412442284cd02e21ce459b8019010227ac1168b6716660efc90a4171800634042c140db803201dc52a8b15014e026c07e8171060e2ce410f80571bd608a413083bf120a22d4450926b0a9a2cda053c01900ee295404d82f101fa2cec0538307167237ac130826f057e2c52053c01916760bc407e832d014e) (ReplayFast.packedGroup 6 0x394472280cf0bca017c05e8e29116e085c1d7886d056a21e46f482931bee011c93a88aa81b30a1c06c812102461b8c07c8ddb00be1e842f1889912d215f46bf893c824303e46ea40d980e203e4045ce5910e624cc72187a112d2170400c81ea80e3396443a884910da23ac51189bd0afe4282032d0d90a1e45f45358b970dd6412c5d98d771bda234c143861d0032054c0388ef7112e0b3c17685e71cb210e409186e3128a288c6af8b8f10da08b40c48065030a1fe4475875909ea06bc06c8d4b129207da038d0d9055e03dc04586eb1bda35dc5d988d30016143c067917d172e054c00c86cf099a02041478767001a29ac82586390c7a18cc143861d00be04840268e611d863a6c6df8abf04fa011424b88751d4e20b41b080710e5223244fb412181ee022c3758019172e412c14381211316392c81d8f431ffe125c21c81230bca22dc022901b10da41e45198f8c824303dc375828f0ece2e5c82586390c7a18cc09b8dd71e823cdc24b84391e4a0d842439079043604845bc83ad050904de00c82870102179c002818905de40e47dd827d026d0bbe72c8873126621d4424886d11d6179c09186e3144613d485084fd061d0bb607c8e3e859f03e46eb42af8c7a203c0b2427d8f4627e2027c04f06dd080610085d88143022c83c402d805a0282121c495093e404a10ec303158107fe16182cb00a62552001c003123d07de001882883e7000c43141c7800624720dec97d076906e65fc85e916de05ae1cd80a68277026c14882fb05f904e671c86b71c75048669f8ee51e6e3b4c7308dd70246090a067c8d30016138489340bd8312048c289929c80ab042c04f810b00aa0174915405580aa25ca050c0cf013f027c05083d4816f125402f409d8032008405e402f8b2e06f411b81f68013127c02f4003976616940dc802f000646046058009255e43648fa8c0f18562f6c13f886d11d6119460d843f087a002c2e2845d137a14ec6124009805e000c1be802f0006460460581b9027630bc2d286eb181e0c7c02f4003813a00248be813b03724ab48e386eb0a36000c09c812119be338466d80b706bd04860dc84f111ea21dc0b581211212339a0b5c13b18e209fc67841218372002409080b718da31842328bef18b904e60018009255a46048be813b0372313c6268c49016e11946208bef1879000e00491c70a364ab48c0813b037216940018bdf189e311c624810b09e21e8405b88ef02d63102001c009238e1bac95681390216000c8e3851b0dd64ab409d81b90b4a31946388c6909e21e8405b88ef18c205ae486890b03961632001c0090216471c28d92ad027606e40b58ce10006336a0b5c02b0b4a0bd41b981cb030629d2001c009238e146c8c185c7037202dc0908003198504862d28120827304ec0dc85a51a9a300c5f18bfb02430c7c64d40b78926239a004c02f1842002404ec50f238d002605b802f184204ec62c81b90072048453984f111de23ac467893d238e14c40048aed0baa0c640f98c63013a358453f4121816e00bc61080390a4210fa05bcc9d027631640dc802f184200e405b8009087e16948c185fb18b6048418f83268243326c19340b78a5a219c13e8a72805f02dc0dc813b18b2071c53982af193a04840048525005e316c2fd8d468243145c0ff8a7f0f42127c2c8890f125a1cac63180ad0cca24444a081d7004e178c4b481210b82323c10e8a170ba900be24f8305005e002428b80c383ae030c0b5402f838e29cc292802f02722692017c1c714e61e84535802f194611945f942af816e06e409d8c59055e316c0e38a7305f20e9453f42af816e06e409d8c59038e2ad453941c7838e3fb464e41c7893e326a05bc0b707d60c4c17781b90dd6071c13e82af186a312419282ec855f06e4177831307d61bac05b81c704fa0abc167851b07110b3e18982ef027606e42d387a1093e0bb4489890f10ee24b40b5872b07e6315a157cc61198e310417682af02d509f62928b12838f15d417c852121b210f48fa843f199217245f8800f0a12119429d827c816f0fac18982ef037202dc66184f111ea23bc43b890d05da331c3df86eb188205ac63040b786260bbc0dc8bef059e071c2a380b6838f43648fa886719be0c8c5fb40b782760cc418982ef037216a42d380b717422f043398b40816f1bac5f780af0b4e071c27084e307ee02dc50c8a350cda28c205bc5a7016e2ed45d38bb10f42164c1a48cdb18d2194c55f40b7816e2b443368ace87ef165c82a823717450b3e2d485a50b4e0fdc1678bbd09c22f2c3388b5087ef011c1fe8c9107ee1cac49782ec87fb151c43343f78b56336a1f9c04706622eb427d8bb487d70c4c0dc82ef092e16a431188d1121e322440e84f10b56336c1d2842318d10e962d4838d8c4632f446a43138626143c17792af0b560e262d48c69217221b445f8623198e2fbc86c91f51966339c2328bfa86bf330c5f7832388ca32ba189c50f0372145c17781b90f42178c2d48323255e460461e8c3517de0c4a017c49f0b4a00bc0e5858f064b0abc85c4323a30243648fa8c4d08ca2f7a189cc41060a41b2177c13b03720bbc287831319d6145c8c08c4e862704ec3c890d926522b3443385c919e2003c6018ce10a1214ec2328cba85df04ec1898cbb17de33341778095027606e42d485a5092a07fc23d8c4f11a2)) (q (ReplayFast.packedGroup 6 0x1274315408f976640d4816808f0a1e146c296902700923ad2047c43d087e219c2e2800b0ed6409a046cd9f1a5236b40248da48107190c017863e804717b4011803d17e9008e011803d805e019a011c08322fa17b425586450c7e0234469808f0c1e182c5cb803b007a0c8418e80d3115e006441b83b900ae16b439b914300460752047c083005e0822046c5ed005e18fc30784ab0106223410440838bda02045cb86450c7e183c37580f680ab17b425591990c7d013e0cb80a68047006435d80fe802f0acc5388733150900260049297004500265668703009e2aec01180210dd647d43bb851b00aa005c0c189451e02372c0048f0480ab38147de80091f75005e0198b970dd608ec0298083021e055c04491f50a364a342e585c70bb61714287804f1576008c010928f09c6023408e801709120cfc02a805f1abe29b40eb84ea811b08ec0298d5d0106055c3bb905d011a008402b88a5047e00ac129886d11d63f4421c804902461b8c7d1881108a213d202acf011b9602dc77d404f8216274c8be81a907f5008e0118d6f009e274c1c9404f804635bc55d8fc9011e3f0c4e9803305523ec45cb91f5251a017c2e385cb075e43ac873810b07f60294466804f040a12d40e0906704660dd4281402380461bac78340238042008c0478fc300aa3f1c8be8e0d0032075c0488fb1092a148c41788bf11d643646f6850f1f7e048c1f740919f8645f4706805f093e312c7e44055811e3f0c01085e1054601545f78fb1012220941548fc88123383400c81d7092a0432047c08f159a35ba047cd771f8e149c994879110ce003c2e48fbf0a1214ec02ac4651f51008602a80210d1d015602a8db31cfe024402a8db3013e3a0473f805f092a023c73c409f80aa36cc73f80211cf6027c74186cb00be12541e78e78813f01546d980091cfd02460048e82811f2aec68c80211cf62fbc2328e7680ab008473d917d1d02471c93f8825009a146c02a4021804217cc0474021804236cc741805f09324ab473f408f8042460c6d940218042346455d808e804300843758e54811f3a0c24e805e804300842f381f080430a740488e81051e006407d8021060e118c0f4887510e239dc73c883511d224ac1638e830d76127486080c50cf216e4047864b04561064886846d09bd0246266809080ab39f4381861d1d0602d468c928d0216274c2e38e55047e015473b8601013e4ab49158e7f0b8639e487584b520aa07441fd40b5809a119473b8d131caa02d4436827e816b344c72a823f17de39e432791c71cfa1b8c21c85dd117e21ac3018e691736128c42585271cfd02462338e7a80cf0244033819f0112154411e91c70a31024600c8067033e0ec40448081036e085c1338701051e026c11e8a0b04be191405d851920f2017c048920b1f8a44648e3803924fe0f7c1ed93070201019e033814d01b60a444eb809b1726056c2f68b7f082a190a033c0db05f60a444eb828f01361b4c3408683016a045c13d83e700cd02d60a680db027600641de829105f6026c36981250502275c1478151067602d43e08282816b03b400c921104f202d20a8c2fb01361b4c09280190502015c0a8921100ce09e43a08615016b0d4c05a8dfe82a30e143d987b1088a0a920a6c0db05f60a44147809b02a21b4c17e838681b705340f1855101b5053614880db1016275c2878b7681b7036c287829113ae203c5bb40db81b6154c0f140db80320ec40f1814d0522036c4ea8ae7148e13842a38add06da2b8206dc0191b6e0ec40f1816b01b61fe43168019068a26d4117909325d9036e00c80da82d70d14763414d852208b40a6829113ae05ac1008e2082d721140a6829103fe275a0a6c29113ae0a3c04d814d0c6e18c40b58b70845b203c3b4421784ea099a100c683048a452c6b1856083ff455428241af8dd607fa0b7c02f042605ba0a8cb07014d04de13a918c8243274451d89c109fa28c2000c5e70dc612fc2ad893d128623ac43b800109ed03de01a82c080a311241f08468809f1f0c028804e81b315448e340bd8bca39643d08674814300640fe815080e30bbc4a240659fae3f6c7ea8f0d009300ac03840459bb6370c728904b00e2390a017ca6b172e18e407b8633050e020414786eb11a645f486c8ded1aee2ecc825850f0ece0abc032804901b202f401780a1008a090c02f404581020a3c01780a11a5a011409080cf093e1e845104121892a1312067cf2900e23aaa017c83f13d627e42c3857b00ae00bc4f94045887201344b2812303ae002402f849520422fbc802804501423e4c04983c0817b0a1c07b8b9714d61bac469917d1bda2ecc86c850f00ca012406c82af0d8e1b3c1478d770ece412c31c86330d66022c0908e51019e02f2090c121026e376a045cdbd1baa022c72240bd81ee0a3c3b388d3001a45f437582870d6604dc0268ddd1c52017c2f28493017a38cc1d782b51bd21c6c2508d491bed04de04087a1003227e2090c07100320482024d04b0092343c6848d1116ea33ea024c0490012367a06cc065055e1b1c36790d90a1e45f45358b970dd6412c5d9863901ee18cc14380d9009a006409b80f91b5d04de07c81218bce09544398933051e1acc6e187a103d6219432482011b61036603282af01ee2ecc6bb90d90a1e45f45358b970dd6412c6f682870d6603644b2888501f2) (ReplayFast.packedGroup 6 0x1146cf8295050e396443a8849106a01948fa80c501ea0fa2032c49b092a409c5f79012808b1bac79d82a30089011e04f90d8808b1bac79d85e71c8600a475e851703ae39646af8875000e20d4022902717de02dc809404581f6126c05f4043804a000c00086eb1766219c287852d013e0ff409380db14ce412c02280471e8a39946a18f491dae1b8c120804300ca3ca45f78edc80cb048c21c80951036329a023c8670a5a1bac2878001176600941fe80db0006027c0938a67008a412c046805f10ce027c296850f00021bac5d9849b092a023c5f7901d20420a8c0674025800600043758bb31c923d04823903910ce1b8c287852d013e3b0c8218123004a14cc27a88f510ee09fc6298e591b4a0a6c7e04025824610e43758f41005208fc09380db1ed20a346d280431cb221b44758a33102226f47c580950ab2011c80c40038a76146c1694001800247d42a380da80031bac0488001238e219c21e85c5087e002c22e853b000637547968bef1e46125c02f400397661bac0488001238e219c1f184a3087a171421f800b08ba14ec29f800d1626000c71a838d200e12f41db8e3501ee01cc05a902280072ecc37580910002471c43390d907c6128c21e85c5087e002c22e853b00062c4c5f785ab01ee0094182838d2022361c752900f04da145c828402581ee390411382df01fd000e79e903f205239146d0826d17de21b45d49014800302443758bb30a4e00040018f351e862fbc1548f2a80071bac048852700020094073864f013e3cfc28d80650dc6143c00c86b700063c3c3d1835c8007149c375800101223cbc17484b90162460c2e280390005009628d85270162000403291830b8a1b842e385db0a5a0244375802517de33f4875809906de282c485402580020244375802505523c82012c0b10072460c2e2802505d212e400140258a36149c058800100ca460c2ed852d0a1e1bac17484a3004a34e472d90991e1502661688e5d1a2e3c32032c0910dd63cdc7968bef05523c8a000c0b12306171401c809f0a4e14b428d850f01222ecc03282e909720004001d30700050096249810c80071b842da81aa80032ecc29680030002034a001cbb30a5a1bac1c9400197660244287851b0a5a149c04f80b1230601945f785db0dd600940018099017a01bc18184bf0002250c68f887721a502f60158d1700920a1c87d8a1281332fbc8c185db009a048c154901f1b1e3f4c151840e800710e41dd834f047e143c2238003009a369c80d90451fce048c015864f05460c0c94e8d5f04b2061c0c281cf10da21e405e86e7008207dc450839d23e23dac2a381268083010404c8758817b23ac21c886b09ea180c29981271ed5000e21c823f0dc602f40378d751f9e0d047f1812304fe193c1b3886d10e621ac3cf879711d624cc2fe85ff09ea000c47d929d24ee0c3a05ec30312ce250c43b90d3122a3492012c50f004a40dc75c903b1b36403c7ee82a30056193c18187a30d6e07aa012c025009a40547f0802b06061e9a012c7a1004a361c6918d7300560872012c7a1004a02f4808821d1fbd02f613f887112560a8c01287a104ae21cc499870d0b7617040898e8d1f9a124c31380bc82270c0c3138c5480cb1bac0898eaf2052364481190250f4209fc151820d10e621c47d98933125625a443285c11f2a0da403283030d6e3152089c1952306171c2ed80af088e044c08b804d2066366409182a317323ee412b8d5f10da07644758fdb06d23df46538b3f201a15648734117888e1bac05791830bb6044c0ca87a1022e34840ce8eb2822f19340244113832a40ac6c9902f1d620a8c12b83670dc6048c6af886d10e61e8c94e822911d624cc4de84f5061e06cc93b885d03bd04363d0855b1096234448785888203090490040b59d5e3cb405a9028816302c402f40ff8dd637547228dbd1a121e8410682a304fe38144b888731c2a24cc43283691bf102c6293851b012202c407bc0f70926127c7158bef1c6903de71f9023092e2fbc80740b18cce2ecc3758447013e068c4e5852d2096149c2878091087203dc2a38127051a03fc24b80e7047e2afc436887510ee21240808603021a2fbc6c9902f1d62428402181230161043611f84391d4e362480d83670dc619a443441019ec22fbc7ae40ff8872412c71b8d0b1b7e392c6eb8de317de09fc091823f063e010c4ca8e2c81ef111c0d18493093e03fc08080f71ba22fbc6e940f781ee0122080ce3d17de38ca07fcdbb17de36e207bc1b505462e6c68384b11a09039e7978bef1e490316996854b01b502ee11a8d5c8123031404884cd0a8e0ba405d80e70226036e94685c50a5d02ee0488547024e027c2a986eb265a0b1404885470cce027c05d82e9099a0fb419440c58122027c26686670dd6460c2e286d50a8e0ba4093852f07da0b145058328817702ec17440c38fca131a05dc80f1ebd02d618280c2813f17b430688d30106002c2a4929a812310fc005843d0b8a117429d86eb162647d48e3904b21b2219c5d9809f017602d404840bb853e111c05d40b58dd6219c86c91f5087e002c21e85c508ba14ec04f853f07c600342ed8b13238e412c22380b50177068c02f40b58946119c684830502e6361c25e83b6813f34f42338f38812302447208ebb206e367481f830501f6197a048c4670d6a34246cd8da1060a))) (q (q (ReplayFast.packedGroup 6 0x251c352407386962c7a038c02f124d01be0cf808900ea10ea034c8e5079a1d1a000c4cd00010126024928d0bee1bac8fa81a702b10126003801900d22b340448287251a17dc3758abb23ea4604287806f03fa015c28d805f01421adc3bf802b00e2385c04580491c3901c6015849f1fce01c47ee4069959a2e5c94685f71fd62aec7f487cf1fc61e848c0800700de3f8c70c81fd06f60b6a032c2c313a60b2202ac59d2341011e82e810306e901163078082807b17342e38082805b00f40164043843e020a016c5ed087a1544016404189762c3a01cc8010ffa2f52016c02d0bda1dc401e80830c122de44468bb307020822016c6eb0bda4a3442c40018a4e14b40038001005a00e47c88ff7010e011201cc963005b00e401e803911a600340038b9700be149c296852b0002151c2a98551179a269c016848b00aa1cf44fd81db08c60a2a01cc5270a3614ac0038001007201042a385530aa2010c01687dd0db60844502402d866200b49198919041100b6016805e808715b43c5856a80831b5437d856b0ade086c85787188073149c29580010a8e154c2a88039140a085402080431d321324022c05f0032107a021c05f0032149c00085f30882003463f8087083d01060b780668073017c01c80810daa2d9c4078667008205942678a29139a0f1451285870ef2139a01cc05f000e136c26c802d1232048451c402d808e27ea003c005005a042c8fa800100722b3428d91830b8e172c021800711c245f40d284051576274c0cc8287008a016c2a380d9010227ec0cf805f008f13642678bbf178629f427e8bc4808b011402390231fe640248168f2f205e3ac4371860100320de2023c50f00be011c79082a91e65011e0238493200e3a8c024900c808f3ad481a8049204d01160cd805e800f233487381990216001c03a81c0808700148c185cb13a6101401c81a5005a06640848103018e41741ba838f000a34741dd802d020604248c185cb033247b40d58163159a10140fc840b0216018c56b87f70fca0c848dd8174805b00b4002c00522fa009637580138596019a003c56f0ada1fac0528d53090d001601c81a5000a00d40cf80d9000e1eb41ef823d023200e4956918315ae17142e587e306ae0352003c005007206948c080c8800b00e499480d1000a471c8be80670dd60b140f681e705d601740f7828f0072146c2a381bf074e20f41d0836f027a03ac079400581a208dc033828f007206948be86eb2302460c1628ef50ace172491c82f701a5000e01f9042800300048c185c5238e151c174845d0006138c29c400385d200048c185c5238e151c22e80ef0026036c37085c7255a00e48c080cd06de08dc3d485b721ce030a000c047000600040028527159a219c8d0903d1b3e16ac2339026800b00942f984410016001400387bb0f660f0c178853f066a1a8c20e404189b6017a003c0250be6110400591a1108a4372002c005004a17cc220800d0dd6460455d904b2342143c023800300022ecc0038041008601142f384bf0f4a345c4a18a2310ee2eac67c82a31b810116026836b0246052c4238873008a01943178c7d0ab231fc59840659a220a8c7274045a502241c1808e4e80872ecc3759181008e009455d80050002000c00380412342143c1108123008638747f58d7b03ae17841518d5e8087143c02386eb00920a1c50983db20c1010602180411b9a017c24a832b17de3c2a021cddd00be126c24a8f3517de3caa020d04b0082398c6d785df00be126c24a809917de396a020cd170bbe017c6ec849b092a3cc45f78f26800f10e42f98441001a1bac82591a10a1e054c0038dd71e1e39847a18f3f1042048c37185df1086017c47589bd09ea15642998c7f024e3c94769809508ea0402003d04b088e001c11083411fce3f8c0918e5914461b8c2f3886d10e64a744758933137a13d4187877924ee1d3486188f8800f001c02690451c96048c46c4007a096111c2f380410246001c17188471c8e21cc13f404183fa412c6df8ec106020a8c02b84191445001e371843902464284410811f02920dec0e98991030a09fc1b3886d083623ac5c789bd09ea156493b8c7f120238b402081f2800b000c0038bb3004a2aec2f9844102a6011c81b800508ce408a002c003000e38fc8c08eb9176640ec3758f37004a46842878abb0be611040a98047206e09fc43a88350546177c5f7900f05da02540028019013a05040348676800f009455d80470006001c7208d090086119c71a40438006001c3758dd5004a2aec68480471c8246046de827f10ea21248d0850f05d212e402181cb028e062496780ab1c09010e0038003176639143758dd5004a2aec68480471c82460413f887312664684287804300be01142c388650b7637e43a783691c09011600c8056808739146ea8d091c8236f413f88731266143c70a87a503b216ec3a4874f1c0a02ac04080350dfd001e01286eb23022aec82591a10a1e011c001805f09361254022800717de3a940eb8042800f3cb46c88eaf0bc20a8c0eb827f1abe21d400388350139010e8d0850f1576460400186eb17662fbc6c38f231d4a010c2f0801901f2357c0038110808b40945f7901080870a1c15182ab1e7a397c14b89991dfe418487d839506e23bba012c0472302000c00086eb176600940218e4320823cec75e8517207a) (ReplayFast.packedGroup 6 0x824074831504de01f40bb8b3480432d3401580670796010c5ae828f14be0f2402880571326050c5af802103c2058401d8131037a00741538729025a011c5a9405180862d7401583c9045e0a045af870700a2215c59680a50ef614742c08b3880a3010c5ae828116be1c1c015806707960f24117809b0fd21dd43f08b390b0214740528af521b62d4c35c8b58808700ac033809b051e15541e9880d0e76297c61491ff02f62c34104854d16a605a41348551031e2d345a280df0d3a112459c841f08262ba4028806311ba187447d848d059214d438f827709da1e245ac402b80ce010c1ec80550502015c02e822b1012010c1dd8b1f00ce2d74400805b0f0e0f5c52f816711c62d342af81430ca201fc381884d10aa09843e4889f129e1b0416b834f0056022c201405b80aa0a044cf805a80bb102c02dc043163e019c1ec83d70dd626cc5ae405580b608dc033804307ae297c1ec8b5d0dd6015458f805d014a3e9202ed1811ead0156021805514be08bc5af87fd00b6167c5a683bb163e019c04d83d90dd62d7439786610e0e02cc7d2813f11fa251c20580a500c6227c92c86c104c20d3c16280d320a60e4202dcb1f0086015452f8067031a0f643758fa516b901561eb806680872c7c02d8a5f0672016c04f89f50666082452f804300ae2c7c04e80670aa6153c2aa8b4d16a603b45ae87b9165601841318b5f1012017410480670816267c3c389bb00aa1bc40c0874705ca09cc03e82c306ee0b5202ec16d045610cc67988b511f6228429b80ad0a221454374405b8086015c58f828f03060efc02d8b4d0286008403b899303c2058401d813112fa213c5af801d10b604b40e280dd16b2267c0ee405b80ae266c115855116ba13f45af805d0012016c5868b3909c6025202ec801077e27d4104897906da03f40a78b44808f062c0e28be680872c7c035804716ba1cbc0048b0d00ba297c0b383bf045e0a045af87fd046e019c0578547169a198438380b3027e33cc47e8083128e02940318261061a3d5c92782c9038e16b43ba8042815f0a045af805d14be1ff411b8b530aae02242cf815d1eae0292023c009161a017452f8167077e0a045af87fd167215345a987330112102c05281bb012a246450580c7008e100204acb45083e29da044c22f086646ec45a806311f6282c9738b4480d708244fa8b1f00ba297c1df822f05022d7c3fe8237013602245ae806b169a167c0ae8f57165a0294219888711620984453894b1b0a0b3404a9123234e198c2b88b5880d7017452f83bf045e0a045af87fd0e0e01ac47e408993ea2c7c02e8a5f077e0a3c057808904c215345a9926b1146215411c40898412019c04d82c912960c840748088815f082458f805d14be0efc117806701360a3c0bf80af12960c840748089020a019a057c06314be2c7c130854d13462d4a056d20d15c604a41aa40a5933e2cb4140841116bd01563e480550f95028e30086031eb502865d98034806f027c01b4015801e0052023c047033100e64018038813f00240ba409d850e019a04cc28f0f1d025615d81f480db01b40d840918012057a047c1a1048d011e084824d008d022e32d899705b900ae04d803b0d4204bc45940298032035a013c027005600a46df40279bae009c730408787ea4caa039c107021e0ab41ba8ac908120eac17f400580322d7459480051111016600c807313cd00de00c92e514bd0026002809b00ce00242a891f5050237ac139918d051e00dc02c8034806f463411e8a6f006e482c147808905950026002823d0502026c071800501364634033819f1eb200644f6823d1bd623cc14c910f2302002202cc20b0e210016033800500b200d411e927f14dd0166002805900cd00160cf809b1bd623cc033807b010e00640458f591b2e463411e8005078e028c280907300110016147806720ba0c2404d813701ca37ac1308005010e022c00c8f591b2e067c01888f3011e2e5c04080f5050e08f48c08375026a00247da8b5f16ba0d3411788870106223c20887070f4603f408d408f972e020407a8067050e00647e28f030bca094c4388893069a0afc046cbed00bd022e043809b1bd6019c7ac8137033e020400c808b172e23cc0a289ed1f8a01e603c805e8117021c00c819f1a6a02bc0028a610e5e020452f809b231a0b340338deb04e209840728f59051e27b4045828914b649ac44f894710fd022e5318057017208ac1cc88b5117222c4450885f114e49ac1cf83f114b6081c52981df0b0a15fc52c83a914b9021e2a880868113013c91180a6810f08f48fa83e4800b019c04383bb000a016611e805914dd001600c809b00ce3d640cf8deb00620014590808707764634072828f047a15341d9905d06ea04ac1c7838b171608c2043c0190136019c7ac8081163e0014590819f231a03946f58137051e021c5cb88f31f6a043c2a683b320ba04ac0044087851e026c0338f591bd646341398019000a2c841ee80190136019c7ac80e5000a2c84043863b10a1021e03383d104ba3592002c0190136019c7ac8081163e1ffc0cf8a51231a03946f58137051e0a1c1e4822f000a018c0188b9700f623cc0438fb50d6e042c08790931e06382458d8abf10ea20d44b78fad224602b41b181790355001611e800514dd021e00c8081163e067c5cb88f30c4e3f12041d259113e)) (q (ReplayFast.packedGroup 6 0x88c1378002804b019c1ec80218012007c00382bf000900064e980008013002401040058012001200fc009003d006e00480c0802f00247db40078012001a00ac00915f9004e00486de80032e5c0004005806e019c1eb8067000a00362a980128017002c004c06701360054021400580ce00bc30e809b0016001400d800d0642007c13082b104e22ecc004838f06a2029c1c9800708162bfa004c03b02aa064c054812d0012005c0e4400580ce00bc0058af70aaa019c017800b01360adc18e80e9057a00f4170800500ce0adc15e80ca80030004043401f8002016200ec28f009d006e00082a0802f0a3c0e1400d800226fa005c0010411002614781c0800f0004594400382fa00060048019010200840018007035a04542b9819f01ea002c000803500de23cc09c92ff07b2003400b886d0c4e220c8188f63062235a46a48f84802f006444440018006001c08a93130036038400c8081004206b403d8573033e274c94b918100023ed41c7835900a227b2005c0190102008426989190015004e95791f50595000e0018013005a009200acbb30001004e00180a100cd00462f68044801b42e44549030800b2ecc19e4003820e000c94b8b97000a06641ec87630fa212340068365100a06ba006d297000a2e5c0cc83d9091a0734001807500f6041c087819f001a0924008842705e615340194011833201ec5cb800507b2073403a800d04920cb494b848d0ec6042c087819f0b56203400a806c801b066403a807b0216043c00685ab03f500360cc8b97000a0f6494b8003091a101c04b80488017006443d4005a52e06645cb802b001a002c0408019004200242668b9700c6067c00288010c4e3f1402086951071001600c808100220012005c0090032000c94b8199172e018c0cf8081077600d415c88f3079a027c005828100ae08ac0088019004220043138f8f1eda20ec97e400b813e4a5c005808100320084004800303320a1c0858b9701ea0014014804d0c4e11cc7268f451f1e3db42a3809306162c2c27e81108023020401080031e2e2222006c00d06b6199c94b8b970102004440485ab227e0d1c02f8047007d00460858918801b199c00181990216041c2668063033e0204046807913a620fc010800d0ffe11bc463894d0322004402f866d164647f4014401191e60f3418d8852801b189c0464003801a4604001400d821e041c0cc807b09c641e42d985ab049601d40cf8081026a41741e3853d110200342868aeb02e10036125919105b21fac3318f5905b9000e2d5810b0496066403a807b0176138c83c8107021e067c1a1843f0a8e274c0018375159201cc17f83a30659000e94b85ab033201ec2719079087e110412580750686007c001911507f2034a001c4e3033201ec2d99297033e02042a885470882274c2e285c91ea60eec47983cb01a601a420581b10d221e741848019001a017c0cf82030496066403d8075021e0ecc00e811d0b56042c05d810709c6004483c801f04ea0a1c2668b9700c6020407a8003007210cc45a88c508d611bc00986270e964cd2009c20f14850036125819900f601d4087819f0766007408e85ab021602ec08384e3002241e400f8275050e2e5c031808101ea003402f8003007246ec521400d80be092c0cc807b00ea043c0cf83b3003a04742d5810b0176041c271801120f2007c13a8287099a2e5c03180f50006184c00b800d0c4e00fc1c1400d833e020452085871515000e0138003001a0d34448886f04a23c947a084971bad003605180130d6e3ff480c8e490096003200fc5ab04ea4a5c3e7801f0432276a00fd29704ea1f3c210835b0332041c0878b97033e020444686a711e600c4404839723020e3a009cf690d6e3d9a008c31705cd003621b826a80032aec02a80010dd600b4009400180022aec00385f32342110428d84c280031bac02d8011088a017c003803521b237b46bb88d30dd600b42878001001a007c79a8f2d1dfa374c72e8f2f031212541b98f210ab231fa008c24f157600d403382cb00ce234c017801100a5016e55d8013802600d601a806700b6084c8d0405b806a0204055803500ce00bc6fd880f044a42fa01ac5f317661a2c01a88090fbe026201ac68b0b7a20243e280350d5e16dc10a82a0806b0dfc03380ab157600d202ac5f3000210f2029c5e9083a06e2028c019065e024404f404d80521c1c00240478d6e006401040438df201c2005c00b13a63d22019c36302660bfa005cb97000e010c728800b006602141439329208e460402691f503ae0142005c00700a6093c005829b172e023a005c405009a394402381d7080a013400588d323ea010c028c50f0a361e648204047959a411a021c5e5149500ae3758abb07a10086015806700aa00844df80e90411008601580670796011c010804316ba297c1e4854716a61cb40b4880100a202bc04487e9031a0cdc4cf40558056011c010899b00ce00ac1e5805504b60a3c007805b04124174165861d14162d140218b5d008e297c1e4826480b7010c5ae802b00ce0f2c0238a5f079208bc40086a7127609bc30e8b531bde0b0202ac04316ba00ac033804714be0f2414788ad054e1ca43f48b5300a227d44df820906da03c45a240518056011c010804316ba297c1e48b5302d2200404480af0816238c0c6404780ce0f2c04d819f137e) (q (ReplayFast.packedGroup 2 0x641e583d9004a098453480048003000c003806504c2000400c80208003154400081e4800f1a9c005400580120014003801f0c4e1ab2001cbb300063b8400987710796008c2058007000a3e9400f40038dd6000c5cb82c100cd000e2f680170022006c00a801914d62ecc3b6838f0012026c00e8441001e) (ReplayFast.packedGroup 0 0xce000c00083d70019000600180010dd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33100 : (runProg 6 (evenMask 217) (s33100,get4 s33100 0) p33100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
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
  intro h24 h32 h36 h86 h88 h90 h98 h100 h102 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33100 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 (R u32 Z3271 32) 63),Z7794,(R u1 Z5 1)⟩,⟨(R u15 Z726 15),Z4806,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1494,Z6022,Z1494,Z1494⟩,⟨(R u49 Z2597 49),Z6974,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z188,Z3505,Z188,Z188⟩,⟨Z966,Z5042,Z966,Z966⟩,⟨Z1897,Z6270,Z1897,Z1897⟩,⟨Z2781,Z7115,Z2781,Z2781⟩⟩,⟨⟨Z375,Z3724,Z375,Z375⟩,⟨Z1093,(R Z5314 u86 86),Z1093,Z1093⟩,⟨Z2115,Z6720,Z2115,Z2115⟩,⟨Z2961,Z7234,Z2961,Z2961⟩⟩,⟨⟨Z562,(R Z4126 u86 86),Z562,Z562⟩,⟨(R u90 Z1328 90),Z5492,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2365,Z6852,Z2365,Z2365⟩,⟨(R u127 Z3151 127),Z7459,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,Z7817,(R u1 Z36 1)⟩,⟨(R u79 Z752 79),(R Z4875 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u90 Z1533 90),Z6075,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u36 Z2655 36),Z7002,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3575,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z985,(R Z5081 u86 86),Z985,Z985⟩,⟨(R Z1950 u34 34),Z6466,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u127 Z2837 127),Z7144,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3773,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),(R Z5350 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u98 Z2167 98),Z6741,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3008,Z7265,Z3008,Z3008⟩⟩,⟨⟨Z608,Z4322,Z608,Z608⟩,⟨Z1369,(R Z5790 u102 102),Z1369,Z1369⟩,⟨(R u112 Z2390 112),Z6873,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3194,Z7641,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,Z7842,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4918,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6139,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2696 u100 100),Z7024,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z270,Z3652,Z270,Z270⟩,⟨(R Z1017 u88 88),Z5136,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2019,Z6603,Z2019,Z2019⟩,⟨Z2880,Z7167,Z2880,Z2880⟩⟩,⟨⟨Z460,Z3848,Z460,Z460⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5391 u86 86),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 Z2224 108),Z6761,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),Z7288,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4748,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1401 32),Z5827,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2518 49),Z6898,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3221,Z7683,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z139,Z3458,Z139,Z139⟩,⟨Z917,(R Z4950 u86 86),Z917,Z917⟩,⟨(R u36 Z1824 36),Z6203,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2743 113),Z7049,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3686,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1074 u86 86),(R Z5202 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u112 Z2064 112),Z6667,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2917 49),Z7195,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z507,Z3879,Z507,Z507⟩,⟨(R u90 Z1271 90),(R Z5417 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2326,Z6818,Z2326,Z2326⟩,⟨(R u108 Z3107 108),Z7379,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z696,Z4782,Z696,Z696⟩,⟨Z1447,Z5962,Z1447,Z1447⟩,⟨(R u49 Z2545 49),Z6925,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3248 127),Z7722,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u112 Z3293 112) 127),Z7799,(R u1 Z18 1)⟩,⟨(R u15 Z732 15),Z4811,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1499,Z6030,Z1499,Z1499⟩,⟨(R u113 Z2621 113),Z6979,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3524,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 Z971 24),Z5054,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6290,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7120,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z390,Z3742,Z390,Z390⟩,⟨Z1129,(R Z5320 u86 86),Z1129,Z1129⟩,⟨(R Z2133 u97 97),Z6725,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2988 u26 26),Z7239,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z579,(R Z4190 u86 86),Z579,Z579⟩,⟨(R u90 Z1334 90),Z5497,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2369 u48 48),Z6859,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3162 127),Z7483,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3345,Z7822,(R u1 Z41 1)⟩,⟨(R u15 Z759 15),Z4882,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6090,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2665,Z7008,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3591,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z989 24),(R Z5086 u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1999,Z6571,Z1999,Z1999⟩,⟨(R u127 Z2847 127),Z7149,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3810,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1185 24),(R Z5356 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2174 108),Z6746,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3018,Z7270,Z3018,Z3018⟩⟩,⟨⟨Z612,Z4366,Z612,Z612⟩,⟨Z1376,(R Z5799 u102 102),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6881,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,Z7659,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3418,Z7852,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4924,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1770 36),Z6155,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2700,Z7032,Z2700,Z2700⟩⟩,⟨⟨Z284,Z3658,Z284,Z284⟩,⟨(R Z1021 u88 88),(R Z5162 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2028 u111 111),Z6619,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2896,Z7171,Z2896,Z2896⟩⟩,⟨⟨(R Z483 u26 26),Z3860,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u24 Z1201 24),(R Z5396 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2271 108),Z6775,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3071,Z7292,Z3071,Z3071⟩⟩,⟨⟨Z669,Z4753,Z669,Z669⟩,⟨(R u32 Z1413 32),Z5840,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2527 113),Z6902,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3225,Z7687,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3465,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z939,Z4963,Z939,Z939⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),Z6219,(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,⟨Z2761,Z7056,Z2761,Z2761⟩⟩,⟨⟨(R u79 Z340 79),Z3694,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1079 24),(R Z5207 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6694,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2927 49),Z7200,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3883,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1315 90),(R Z5474 u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2341,Z6825,Z2341,Z2341⟩,⟨(R u108 Z3111 108),Z7393,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z706,(R Z4787 u86 86),Z706,Z706⟩,⟨Z1456,Z5978,Z1456,Z1456⟩,⟨(R u113 Z2568 113),Z6931,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3253 127),Z7730,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z7805,(R u65 Z22 65)⟩,⟨(R u79 Z742 79),Z4835,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1504 32),Z6038,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2632 113),Z6984,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3546,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z975 24),(R Z5064 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1928,Z6327,Z1928,Z1928⟩,⟨Z2806,Z7125,Z2806,Z2806⟩⟩,⟨⟨(R Z400 u88 88),Z3747,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1155 u31 31),(R Z5326 u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2142,Z6730,Z2142,Z2142⟩,⟨Z2992,Z7245,Z2992,Z2992⟩⟩,⟨⟨(R Z591 u44 44),(R Z4262 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u90 Z1339 90),Z5507,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2374 u48 48),Z6863,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3166 127),Z7487,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,Z7830,(R u65 Z64 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4891,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R u24 Z1621 24) 32),Z6098,(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨Z2678,Z7014,Z2678,Z2678⟩⟩,⟨⟨Z256,Z3614,Z256,Z256⟩,⟨Z1000,Z5094,Z1000,Z1000⟩,⟨Z2004,Z6586,Z2004,Z2004⟩,⟨Z2855,Z7154,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),Z3817,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1189 24),(R Z5362 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u98 Z2180 98),Z6751,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u63 Z3035 63),Z7275,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4733,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1388,(R Z5804 u102 102),Z1388,Z1388⟩,⟨(R u112 Z2494 112),Z6888,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3211,Z7666,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z885 u26 26),(R Z4939 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1774 36),Z6166,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2707 49),Z7036,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3666,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1046,Z5182,Z1046,Z1046⟩,⟨Z2033,Z6631,Z2033,Z2033⟩,⟨Z2906,Z7182,Z2906,Z2906⟩⟩,⟨⟨(R u90 Z491 90),Z3864,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1256 u26 26),(R Z5403 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6786,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R Z3094 u44 44),Z7341,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z682,Z4765,Z682,Z682⟩,⟨Z1428,Z5861,Z1428,Z1428⟩,⟨(R u113 Z2533 113),Z6909,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3229,Z7710,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z162,Z3491,Z162,Z162⟩,⟨Z949,Z4989,Z949,Z949⟩,⟨Z1873,Z6227,Z1873,Z1873⟩,⟨Z2769,Z7081,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z346 79),Z3703,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1083,Z5244,Z1083,Z1083⟩,⟨Z2104,Z6703,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z7223,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3985 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1319 90),(R Z5480 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2345 u111 111),Z6831,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u108 Z3117 108),Z7427,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z715,(R Z4793 u86 86),Z715,Z715⟩,⟨(R Z1471 u31 31),Z5999,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2572 113),Z6939,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),Z7776,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3321,Z7813,(R u65 Z29 65)⟩,⟨(R u79 Z747 79),(R Z4870 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1516 32),Z6066,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2636 113),Z6989,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3557,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z980,(R Z5075 u86 86),Z980,Z980⟩,⟨Z1938,Z6414,Z1938,Z1938⟩,⟨(R u63 Z2823 63),Z7138,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z404 u88 88),Z3765,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1174,(R Z5345 u86 86),Z1174,Z1174⟩,⟨(R u108 Z2163 108),Z6736,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z3001 90),Z7261,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4302 u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1362 u31 31),Z5636,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2380,Z6868,Z2380,Z2380⟩,⟨Z3184,Z7621,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3392,Z7838,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u79 Z789 79),Z4901,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6111,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2686,Z7019,Z2686,Z2686⟩⟩,⟨⟨Z263,Z3618,Z263,Z263⟩,⟨Z1010,Z5100,Z1010,Z1010⟩,⟨Z2010,Z6594,Z2010,Z2010⟩,⟨(R u24 Z2874 24),Z7159,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R (R Z5387 u86 86) u102 102),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R Z2214 u44 44),Z6756,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),Z7280,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4738,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1393,(R Z5814 u102 102),Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z6893,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3217,Z7672,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z889 u26 26),(R Z4945 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6187,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2732 113),Z7044,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3677,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1065,(R Z5196 u86 86),Z1065,Z1065⟩,⟨(R u36 Z2042 36),Z6651,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2910 u88 88),Z7187,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u90 Z501 90),Z3874,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1264 90),(R Z5409 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,Z6792,Z2295,Z2295⟩,⟨Z3099,Z7363,Z3099,Z3099⟩⟩,⟨⟨Z690,(R Z4775 u102 102),Z690,Z690⟩,⟨(R u90 Z1435 90),Z5954,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6914,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3238 63),Z7716,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z178,Z3498,Z178,Z178⟩,⟨Z960,(R Z5026 u102 102),Z960,Z960⟩,⟨Z1892,Z6246,Z1892,Z1892⟩,⟨Z2776,Z7110,Z2776,Z2776⟩⟩,⟨⟨(R u24 Z365 24),Z3718,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1089 24),Z5300,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2109,Z6713,Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z7229,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4026,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1324 90),Z5486,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2355,Z6837,Z2355,Z2355⟩,⟨(R u63 Z3127 63),Z7441,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z720,(R Z4798 u86 86),Z720,Z720⟩,⟨Z1482,Z6014,Z1482,Z1482⟩,⟨(R u113 Z2576 113),Z6965,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3265 63),Z7784,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 (R u32 Z3273 32) 63),Z7795,(R u1 Z6 1)⟩,⟨(R u15 Z727 15),Z4807,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1495,Z6023,Z1495,Z1495⟩,⟨(R u49 Z2598 49),Z6975,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3517,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z967,Z5044,Z967,Z967⟩,⟨Z1911,Z6278,Z1911,Z1911⟩,⟨Z2790,Z7116,Z2790,Z2790⟩⟩,⟨⟨Z380,Z3733,Z380,Z380⟩,⟨Z1094,(R Z5315 u86 86),Z1094,Z1094⟩,⟨Z2116,Z6722,Z2116,Z2116⟩,⟨Z2965,Z7235,Z2965,Z2965⟩⟩,⟨⟨Z565,(R Z4127 u86 86),Z565,Z565⟩,⟨(R u90 Z1329 90),Z5493,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2366,Z6854,Z2366,Z2366⟩,⟨(R u127 Z3152 127),Z7465,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z7819,(R u1 Z37 1)⟩,⟨(R u79 Z754 79),Z4877,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1536,Z6078,Z1536,Z1536⟩,⟨Z2656,Z7005,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z226 65),Z3578,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z986,(R Z5082 u86 86),Z986,Z986⟩,⟨Z1977,Z6507,Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z7145,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3774,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1181,(R Z5351 u86 86),Z1181,Z1181⟩,⟨Z2168,Z6742,Z2168,Z2168⟩,⟨(R u90 Z3009 90),Z7266,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u108 Z609 108),Z4342,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1370,(R Z5791 u102 102),Z1370,Z1370⟩,⟨(R Z2399 u102 102),Z6878,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3195,Z7656,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,Z7849,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4919,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6142,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R Z2697 u100 100),Z7025,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z272,Z3653,Z272,Z272⟩,⟨(R Z1018 u88 88),Z5137,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2024 u111 111),Z6607,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2886,Z7168,Z2886,Z2886⟩⟩,⟨⟨Z472,Z3849,Z472,Z472⟩,⟨(R u24 Z1198 24),(R Z5392 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2225 108),Z6762,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3062 127),Z7289,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4749,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1404,Z5835,Z1404,Z1404⟩,⟨(R u49 Z2524 49),Z6899,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3222,Z7684,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z141,Z141⟩,⟨Z935,(R Z4951 u86 86),Z935,Z935⟩,⟨(R u36 Z1825 36),Z6207,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2744 113),Z7050,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3688,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1075,(R Z5203 u86 86),Z1075,Z1075⟩,⟨(R u112 Z2065 112),Z6671,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2920 49),Z7196,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1273,Z5436,Z1273,Z1273⟩,⟨Z2329,Z6821,Z2329,Z2329⟩,⟨Z3108,Z7380,Z3108,Z3108⟩⟩,⟨⟨Z697,Z4783,Z697,Z697⟩,⟨Z1452,Z5963,Z1452,Z1452⟩,⟨(R u49 Z2546 49),Z6928,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3249 127),Z7727,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3295 127),Z7800,(R u65 Z19 65)⟩,⟨(R u15 Z735 15),Z4812,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1500,Z6031,Z1500,Z1500⟩,⟨(R u113 Z2622 113),Z6980,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3525,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z972,Z5055,Z972,Z972⟩,⟨(R (R Z1922 u97 97) u102 102),Z6314,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7121,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z392,Z3743,Z392,Z392⟩,⟨(R u24 Z1130 24),(R Z5321 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2134 u97 97),Z6727,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2989 u26 26),Z7240,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4191 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1335 90),Z5498,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2370 u48 48),Z6860,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3163 127),Z7484,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,Z7827,(R u1 Z43 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4883,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6091,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2666 36),Z7010,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3595,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z990,(R Z5087 u86 86),Z990,Z990⟩,⟨Z2001,Z6575,Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z7150,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1186 24),(R Z5358 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6747,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R u63 Z3023 63),Z7271,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z618,(R Z4593 u102 102),Z618,Z618⟩,⟨Z1381,(R Z5800 u102 102),Z1381,Z1381⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6882,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3201,Z7663,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4934,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1771 36),Z6158,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2701 49),Z7033,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3660,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1022 u88 88),(R Z5164 u102 102),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2029 u111 111),Z6622,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2897,Z7172,Z2897,Z2897⟩⟩,⟨⟨(R Z484 u26 26),Z3861,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5398 u86 86),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u108 Z2272 108),Z6776,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3073,Z7332,Z3073,Z3073⟩⟩,⟨⟨Z671,Z4755,Z671,Z671⟩,⟨(R u90 Z1422 90),Z5854,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2529 113),Z6905,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3226,Z7703,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3467,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z940,Z4964,Z940,Z940⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),Z6222,(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨Z2762,Z7067,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z341 79),Z3697,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1080 24),Z5215,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2083,Z6695,Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z7201,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z530 15),Z3884,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1316 90),(R Z5475 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2342 u111 111),Z6826,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u108 Z3113 108),Z7394,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z708,(R (R Z4790 u86 86) u102 102),Z708,Z708⟩,⟨Z1457,Z5994,Z1457,Z1457⟩,⟨(R u113 Z2569 113),Z6934,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3254 127),Z7731,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z7806,(R u65 Z24 65)⟩,⟨(R u79 Z743 79),Z4836,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1510,Z6042,Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z6985,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3547,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z976 24),Z5070,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1932,Z6338,Z1932,Z1932⟩,⟨(R u63 Z2814 63),Z7126,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z401,Z3749,Z401,Z401⟩,⟨Z1167,(R Z5340 u86 86),Z1167,Z1167⟩,⟨Z2143,Z6731,Z2143,Z2143⟩,⟨(R u90 Z2995 90),Z7246,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4266 u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u90 Z1340 90),Z5508,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u112 Z2375 112),Z6865,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3175,Z7488,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3376,Z7831,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u79 Z785 79),Z4892,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6099,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2680,Z7015,Z2680,Z2680⟩⟩,⟨⟨Z258,Z3615,Z258,Z258⟩,⟨Z1004,Z5095,Z1004,Z1004⟩,⟨Z2006,Z6587,Z2006,Z2006⟩,⟨Z2859,Z7155,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R (R Z5382 u86 86) u102 102),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2189,Z6752,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z7276,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4734,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1389,(R Z5805 u102 102),Z1389,Z1389⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6889,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3212,Z7667,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z886 u26 26),(R Z4940 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1785,Z6167,Z1785,Z1785⟩,⟨(R u49 Z2719 49),Z7038,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3668,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1048,Z5190,Z1048,Z1048⟩,⟨(R u36 Z2036 36),Z6639,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2907 u88 88),Z7184,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u90 Z495 90),Z3866,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1259 u26 26),(R Z5405 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6789,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R Z3095 u44 44),Z7342,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z683,Z4766,Z683,Z683⟩,⟨Z1429,Z5866,Z1429,Z1429⟩,⟨(R u113 Z2534 113),Z6910,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),Z7711,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z172,Z3493,Z172,Z172⟩,⟨Z950,Z4999,Z950,Z950⟩,⟨Z1874,Z6231,Z1874,Z1874⟩,⟨Z2773,Z7105,Z2773,Z2773⟩⟩,⟨⟨Z349,Z3704,Z349,Z349⟩,⟨Z1086,Z5245,Z1086,Z1086⟩,⟨Z2105,Z6706,Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z7224,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z544 79),(R Z3986 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1321 90),Z5481,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2347 u111 111),Z6833,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3119,Z7431,Z3119,Z3119⟩⟩,⟨⟨Z717,(R Z4794 u86 86),Z717,Z717⟩,⟨Z1478,Z6003,Z1478,Z1478⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6943,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨(R u127 Z3261 127),Z7778,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3323,Z7814,(R u65 Z31 65)⟩,⟨(R u79 Z748 79),(R Z4871 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1520,Z6067,Z1520,Z1520⟩,⟨Z2645,Z6990,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z212 1),Z3560,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z981 24),(R Z5076 u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1939,Z6418,Z1939,Z1939⟩,⟨(R u63 Z2824 63),Z7141,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3767,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1176 u88 88),(R Z5346 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6737,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨Z3002,Z7262,Z3002,Z3002⟩⟩,⟨⟨(R u108 Z604 108),(R Z4303 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1363 u31 31),Z5640,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2381,Z6870,Z2381,Z2381⟩,⟨Z3185,Z7631,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3394,Z7839,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4902,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u98 Z1758 98),Z6134,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2688,Z7020,Z2688,Z2688⟩⟩,⟨⟨Z267,Z3619,Z267,Z267⟩,⟨Z1011,Z5101,Z1011,Z1011⟩,⟨Z2013,Z6595,Z2013,Z2013⟩,⟨(R u24 Z2875 24),Z7160,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3831,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1194 24),(R (R Z5388 u86 86) u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 Z2217 108),Z6757,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3051 127),Z7281,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4742 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1394,(R Z5815 u102 102),Z1394,Z1394⟩,⟨(R u49 Z2511 49),Z6894,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3218,Z7674,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z904 90),(R Z4946 u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6198,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2733 113),Z7045,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3680,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1070 u86 86),(R (R Z5199 u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z2043 36),Z6659,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z2911 u88 88),Z7190,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u90 Z502 90),Z3875,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1265 90),(R Z5410 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,Z6812,Z2300,Z2300⟩,⟨(R u108 Z3100 108),Z7366,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z691,Z4776,Z691,Z691⟩,⟨(R u90 Z1436 90),Z5955,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2541,Z6915,Z2541,Z2541⟩,⟨(R u63 Z3241 63),Z7717,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z179,Z3500,Z179,Z179⟩,⟨Z961,(R Z5028 u102 102),Z961,Z961⟩,⟨Z1893,Z6250,Z1893,Z1893⟩,⟨Z2777,Z7111,Z2777,Z2777⟩⟩,⟨⟨Z366,Z3719,Z366,Z366⟩,⟨(R u24 Z1090 24),Z5304,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2110,Z6714,Z2110,Z2110⟩,⟨(R u113 Z2955 113),Z7230,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4038,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1325 90),Z5487,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2356,Z6838,Z2356,Z2356⟩,⟨(R u63 Z3128 63),Z7442,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z721,Z4801,Z721,Z721⟩,⟨Z1490,Z6015,Z1490,Z1490⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6970,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨(R u63 Z3266 63),Z7791,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3291 127),Z7796,(R u1 Z9 1)⟩,⟨(R u15 Z730 15),Z4808,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1496,Z6026,Z1496,Z1496⟩,⟨(R u49 Z2607 49),Z6976,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3521,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z969,Z5045,Z969,Z969⟩,⟨(R (R Z1918 u97 97) u102 102),Z6282,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2800 u102 102),Z7117,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z383,Z3735,Z383,Z383⟩,⟨Z1095,(R (R Z5318 u86 86) u102 102),Z1095,Z1095⟩,⟨Z2119,Z6723,Z2119,Z2119⟩,⟨Z2966,Z7236,Z2966,Z2966⟩⟩,⟨⟨Z567,Z4130,Z567,Z567⟩,⟨(R u90 Z1331 90),Z5494,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2367,Z6855,Z2367,Z2367⟩,⟨(R u127 Z3153 127),Z7471,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3340,Z7820,(R u1 Z38 1)⟩,⟨(R (R u79 Z757 79) u111 111),Z4878,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u90 Z1545 90),Z6079,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u36 Z2661 36),Z7006,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3579,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z987 24),(R Z5083 u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1978,Z6531,Z1978,Z1978⟩,⟨(R u127 Z2841 127),Z7146,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3793,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u24 Z1183 24),(R (R Z5354 u86 86) u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u98 Z2171 98),Z6744,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u90 Z3010 90),Z7268,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u108 Z610 108),Z4358,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1371,(R Z5793 u102 102),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6879,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3196,Z7657,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3415,Z7850,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4920,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6143,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2698 u100 100),Z7026,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z273,Z3654,Z273,Z273⟩,⟨(R Z1019 u88 88),(R Z5157 u102 102),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2025 u111 111),Z6614,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2888,Z7169,Z2888,Z2888⟩⟩,⟨⟨(R Z480 u26 26),Z3854,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5394 u86 86),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R Z2241 u111 111),Z6763,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3063 127),Z7290,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4751,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1411 32),Z5836,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2525 113),Z6900,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3223,Z7685,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z146,Z3463,Z146,Z146⟩,⟨Z936,(R Z4957 u102 102),Z936,Z936⟩,⟨(R u36 Z1828 36),Z6211,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),Z7051,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3690,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1077 24),(R Z5205 u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2066,Z6690,Z2066,Z2066⟩,⟨(R u49 Z2921 49),Z7198,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3881,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1280,Z5447,Z1280,Z1280⟩,⟨Z2330,Z6822,Z2330,Z2330⟩,⟨(R u108 Z3109 108),Z7381,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z702,(R Z4784 u86 86),Z702,Z702⟩,⟨Z1453,Z5966,Z1453,Z1453⟩,⟨(R u49 Z2548 49),Z6929,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3250 127),Z7728,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u112 Z3296 112) 127),Z7802,(R u65 Z20 65)⟩,⟨(R u15 Z737 15),(R Z4829 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u32 Z1502 32),Z6034,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2623 113),Z6981,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z194,Z3536,Z194,Z194⟩,⟨Z973,Z5056,Z973,Z973⟩,⟨(R Z1923 u97 97),Z6318,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7122,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z394,Z3745,Z394,Z394⟩,⟨(R u24 Z1136 24),(R Z5324 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R Z2135 u97 97),Z6728,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2990 u26 26),Z7241,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z589 u44 44),Z4242,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u90 Z1336 90),Z5501,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2371 u48 48),Z6861,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3164 127),Z7485,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,Z7828,(R u65 Z62 65)⟩,⟨(R u15 Z763 15),Z4886,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6094,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2667 36),Z7012,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3602,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z998,Z5090,Z998,Z998⟩,⟨Z2002,Z6578,Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z7151,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5360 u86 86),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6748,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u63 Z3024 63),Z7272,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4681,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1382,(R Z5801 u102 102),Z1382,Z1382⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6883,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3203,Z7664,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z113,Z3432,Z113,Z113⟩,⟨(R u113 (R u65 Z857 65) 113),Z4935,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1772 36),Z6159,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2705 49),Z7034,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3661,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1023,Z5169,Z1023,Z1023⟩,⟨Z2030,Z6623,Z2030,Z2030⟩,⟨Z2899,Z7176,Z2899,Z2899⟩⟩,⟨⟨(R Z485 u26 26),Z3862,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u24 Z1205 24),(R Z5400 u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6777,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3082,Z7336,Z3082,Z3082⟩⟩,⟨⟨Z676,Z4760,Z676,Z676⟩,⟨(R u90 Z1423 90),Z5855,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2530 113),Z6906,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3227,Z7706,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3488,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z941,Z4985,Z941,Z941⟩,⟨(R (R u36 Z1843 36) u44 44),Z6223,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2767,Z7071,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z343 79),Z3699,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1081,Z5219,Z1081,Z1081⟩,⟨Z2084,Z6699,Z2084,Z2084⟩,⟨(R u49 Z2930 49),Z7220,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3885,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1317 90),(R Z5478 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2343 u111 111),Z6827,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u108 Z3114 108),Z7395,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z711,(R Z4791 u86 86),Z711,Z711⟩,⟨Z1464,Z5995,Z1464,Z1464⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6935,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u127 Z3256 127),Z7769,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,Z7807,(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z4843,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1514 32),Z6043,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2634 113),Z6986,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3553,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z977 24),Z5071,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1933,Z6339,Z1933,Z1933⟩,⟨(R u63 Z2815 63),Z7127,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z402 u88 88),Z3756,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1168,(R (R Z5343 u86 86) u102 102),Z1168,Z1168⟩,⟨Z2146,Z6733,Z2146,Z2146⟩,⟨Z2997,Z7247,Z2997,Z2997⟩⟩,⟨⟨Z599,(R Z4286 u86 86),Z599,Z599⟩,⟨Z1341,Z5591,Z1341,Z1341⟩,⟨(R u112 Z2377 112),Z6866,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3177,Z7612,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,Z7832,(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4893,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6103,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2682,Z7016,Z2682,Z2682⟩⟩,⟨⟨Z261,Z3616,Z261,Z261⟩,⟨Z1005,Z5097,Z1005,Z1005⟩,⟨Z2007,Z6590,Z2007,Z2007⟩,⟨Z2871,Z7156,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z447 65),Z3828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5383 u86 86) u102 102),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2211 u44 44),Z6753,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3045 127),Z7277,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4735 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1390,(R Z5806 u102 102),Z1390,Z1390⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6890,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3213,Z7670,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z887,(R (R Z4943 u86 86) u102 102),Z887,Z887⟩,⟨Z1791,Z6170,Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z7041,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3670,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1063,(R Z5193 u86 86),Z1063,Z1063⟩,⟨(R u36 Z2037 36),Z6643,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2908 u88 88),Z7185,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u90 Z497 90),Z3868,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1260 u26 26),(R Z5406 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6790,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R Z3096 u44 44),Z7350,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z688,(R Z4768 u86 86),Z688,Z688⟩,⟨Z1430,Z5872,Z1430,Z1430⟩,⟨(R u113 Z2536 113),Z6911,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3234 63),Z7712,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z173,Z3495,Z173,Z173⟩,⟨Z951,Z5000,Z951,Z951⟩,⟨Z1879,Z6234,Z1879,Z1879⟩,⟨Z2774,Z7107,Z2774,Z2774⟩⟩,⟨⟨Z353,Z3706,Z353,Z353⟩,⟨(R u24 Z1087 24),(R Z5282 u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2107,Z6707,Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z7225,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3987 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1322 90),Z5483,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2348,Z6835,Z2348,Z2348⟩,⟨Z3124,Z7432,Z3124,Z3124⟩⟩,⟨⟨Z718,(R Z4796 u86 86),Z718,Z718⟩,⟨Z1480,Z6006,Z1480,Z1480⟩,⟨(R u113 Z2574 113),Z6944,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7779,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3324,Z7815,(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z749 79),(R Z4873 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1525 u26 26),Z6070,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2647,Z6991,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z213 1),Z3561,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z982 24),(R (R Z5079 u86 86) u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1940,Z6423,Z1940,Z1940⟩,⟨(R u63 Z2826 63),Z7142,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3769,Z406,Z406⟩,⟨(R Z1177 u88 88),(R Z5347 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2165 108),Z6739,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z3004 90),Z7263,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4306 u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1364 u31 31),Z5641,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 Z2386 112),Z6871,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3186,Z7639,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3395,Z7840,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4903,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6135,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2691,Z7021,Z2691,Z2691⟩⟩,⟨⟨Z268,Z3620,Z268,Z268⟩,⟨Z1012,(R Z5129 u102 102),Z1012,Z1012⟩,⟨Z2015,Z6598,Z2015,Z2015⟩,⟨(R u24 Z2877 24),Z7161,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z455,Z3842,Z455,Z455⟩,⟨(R u24 Z1195 24),(R (R Z5389 u86 86) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u108 Z2219 108),Z6758,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),Z7282,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4745,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1399 32),Z5823,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2514 49),Z6895,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3219,Z7676,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z905 90),(R Z4947 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6199,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2738 113),Z7046,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3683,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1071 u86 86),(R Z5200 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z2049 36),Z6662,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2912,Z7191,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z504 90),Z3876,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1267 90),(R Z5415 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,Z6814,Z2319,Z2319⟩,⟨Z3101,Z7373,Z3101,Z3101⟩⟩,⟨⟨Z694,Z4779,Z694,Z694⟩,⟨Z1440,Z5958,Z1440,Z1440⟩,⟨(R u49 Z2542 49),Z6916,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3242 63),Z7719,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z181,Z3501,Z181,Z181⟩,⟨Z964,Z5033,Z964,Z964⟩,⟨Z1894,Z6258,Z1894,Z1894⟩,⟨Z2778,Z7112,Z2778,Z2778⟩⟩,⟨⟨(R u24 Z369 24),Z3721,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1091 24),Z5310,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2112,Z6715,Z2112,Z2112⟩,⟨(R u113 Z2956 113),Z7231,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4059 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1326 90),Z5489,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2357,Z6848,Z2357,Z2357⟩,⟨(R u63 Z3136 63),Z7443,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z722,(R Z4804 u102 102),Z722,Z722⟩,⟨Z1491,Z6018,Z1491,Z1491⟩,⟨(R u49 Z2595 49),Z6971,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7792,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3292 127),Z7797,(R u1 Z12 1)⟩,⟨(R u15 Z731 15),Z4810,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1497,Z6027,Z1497,Z1497⟩,⟨(R u49 Z2610 49),Z6978,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3522,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z970,Z5048,Z970,Z970⟩,⟨(R (R Z1919 u97 97) u102 102),Z6286,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2801 u86 86),Z7119,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z386,Z3739,Z386,Z386⟩,⟨Z1096,(R Z5319 u86 86),Z1096,Z1096⟩,⟨(R Z2131 u97 97),Z6724,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2977,Z7237,Z2977,Z2977⟩⟩,⟨⟨Z576,(R Z4189 u86 86),Z576,Z576⟩,⟨(R u90 Z1332 90),Z5496,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2368,Z6857,Z2368,Z2368⟩,⟨(R u127 Z3154 127),Z7472,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3342,Z7821,(R u1 Z40 1)⟩,⟨Z758,Z4880,Z758,Z758⟩,⟨(R (R Z1550 u86 86) u96 96),Z6086,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u36 Z2664 36),Z7007,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z988 24),(R Z5085 u86 86),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1998,Z6570,Z1998,Z1998⟩,⟨(R u127 Z2846 127),Z7148,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3794,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5355 u86 86),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6745,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨Z3012,Z7269,Z3012,Z3012⟩⟩,⟨⟨(R u108 Z611 108),Z4362,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1375,(R Z5796 u102 102),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6880,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3197,Z7658,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,Z7851,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4921 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,Z6147,Z1765,Z1765⟩,⟨(R Z2699 u100 100),Z7031,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z275,Z3656,Z275,Z275⟩,⟨Z1020,(R Z5160 u102 102),Z1020,Z1020⟩,⟨(R Z2027 u111 111),Z6615,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2891,Z7170,Z2891,Z2891⟩⟩,⟨⟨(R Z482 u26 26),Z3858,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5395 u86 86),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6768,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3068,Z7291,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z660 79),(R Z4752 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1412 32),Z5838,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2526 113),Z6901,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3224,Z7686,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3464,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z938,Z4958,Z938,Z938⟩,⟨(R u36 Z1837 36),Z6218,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2753,Z7052,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3692,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1078 24),(R Z5206 u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u112 Z2076 112),Z6691,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u49 Z2926 49),Z7199,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3882,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1287,Z5452,Z1287,Z1287⟩,⟨Z2339,Z6823,Z2339,Z2339⟩,⟨Z3110,Z7392,Z3110,Z3110⟩⟩,⟨⟨Z705,(R Z4786 u86 86),Z705,Z705⟩,⟨Z1454,Z5970,Z1454,Z1454⟩,⟨(R u49 Z2550 49),Z6930,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3252 127),Z7729,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u112 Z3298 112) 127),Z7804,(R u65 Z21 65)⟩,⟨(R (R u15 Z741 15) u31 31),Z4833,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 Z1503 32),Z6035,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2624 113),Z6983,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3545,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z974,(R Z5057 u86 86),Z974,Z974⟩,⟨Z1927,Z6323,Z1927,Z1927⟩,⟨(R (R Z2805 u86 86) u102 102),Z7124,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z397,Z3746,Z397,Z397⟩,⟨Z1141,(R Z5325 u86 86),Z1141,Z1141⟩,⟨Z2136,Z6729,Z2136,Z2136⟩,⟨(R Z2991 u26 26),Z7244,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4254 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 Z1338 90),Z5506,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2372 u48 48),Z6862,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3165 127),Z7486,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,Z7829,(R u65 Z63 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4889,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6095,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2669,Z7013,Z2669,Z2669⟩⟩,⟨⟨Z247,Z3613,Z247,Z247⟩,⟨Z999,(R Z5093 u102 102),Z999,Z999⟩,⟨Z2003,Z6579,Z2003,Z2003⟩,⟨(R u127 Z2852 127),Z7152,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1188 24),(R Z5361 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u98 Z2179 98),Z6749,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u63 Z3025 63),Z7274,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4683,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1387,(R Z5802 u102 102),Z1387,Z1387⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6884,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3208,Z7665,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z864,(R Z4937 u86 86),Z864,Z864⟩,⟨(R u36 Z1773 36),Z6163,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2706 49),Z7035,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3665,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1025,Z5180,Z1025,Z1025⟩,⟨(R u36 Z2031 36),Z6627,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2902,Z7177,Z2902,Z2902⟩⟩,⟨⟨(R u90 Z488 90),Z3863,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1235,(R Z5402 u86 86),Z1235,Z1235⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6778,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3086,Z7340,Z3086,Z3086⟩⟩,⟨⟨Z677,Z4762,Z677,Z677⟩,⟨(R u90 Z1424 90),Z5860,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2531 113),Z6908,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3228,Z7708,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3489,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z948,Z4988,Z948,Z948⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),Z6226,(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,⟨Z2768,Z7080,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z344 79),Z3701,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1082,Z5221,Z1082,Z1082⟩,⟨Z2102,Z6702,Z2102,Z2102⟩,⟨(R u49 Z2932 49),Z7221,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3886,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1318 90),(R Z5479 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2344 u111 111),Z6828,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u108 Z3116 108),Z7423,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z714,(R Z4792 u86 86),Z714,Z714⟩,⟨(R Z1470 u31 31),Z5998,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2571 113),Z6937,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3257 127),Z7774,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,Z7812,(R u65 Z28 65)⟩,⟨(R u79 Z745 79),(R Z4869 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1515 32),Z6050,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2635 113),Z6988,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3555,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z979,(R Z5073 u86 86),Z979,Z979⟩,⟨Z1934,Z6347,Z1934,Z1934⟩,⟨(R u63 Z2820 63),Z7137,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3763,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1171,(R Z5344 u86 86),Z1171,Z1171⟩,⟨Z2155,Z6735,Z2155,Z2155⟩,⟨(R u90 Z2998 90),Z7258,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4301 u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1355,Z5596,Z1355,Z1355⟩,⟨(R u112 Z2378 112),Z6867,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3182,Z7617,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3380,Z7837,(R u65 Z67 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4896,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z7018,Z2684,Z2684⟩⟩,⟨⟨Z262,Z3617,Z262,Z262⟩,⟨Z1006,Z5099,Z1006,Z1006⟩,⟨Z2009,Z6591,Z2009,Z2009⟩,⟨(R u24 Z2872 24),Z7157,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3829,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u24 Z1192 24),(R (R Z5384 u86 86) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2212 u44 44),Z6755,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),Z7279,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4736,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1392,(R Z5808 u102 102),Z1392,Z1392⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6892,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3214,Z7671,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z888 u26 26),(R Z4944 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6175,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2731 113),Z7042,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z300,Z3671,Z300,Z300⟩,⟨Z1064,(R Z5195 u86 86),Z1064,Z1064⟩,⟨Z2040,Z6647,Z2040,Z2040⟩,⟨(R Z2909 u88 88),Z7186,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u90 Z499 90),Z3873,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1262 90),(R Z5407 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6791,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R Z3097 u44 44),Z7351,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z689,Z4769,Z689,Z689⟩,⟨(R u90 Z1434 90),Z5891,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2538 113),Z6913,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3235 63),Z7714,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z175,Z3496,Z175,Z175⟩,⟨Z952,(R Z5023 u102 102),Z952,Z952⟩,⟨Z1880,Z6242,Z1880,Z1880⟩,⟨Z2775,Z7109,Z2775,Z2775⟩⟩,⟨⟨(R u24 Z359 24),Z3716,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1088 24),Z5289,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2108,Z6711,Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z7227,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3990,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1323 90),Z5485,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2354,Z6836,Z2354,Z2354⟩,⟨(R u63 Z3126 63),Z7437,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z719,(R Z4797 u86 86),Z719,Z719⟩,⟨Z1481,Z6007,Z1481,Z1481⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6945,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3264,Z7780,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3325,Z7816,Z35⟩,⟨(R u79 Z751 79),(R Z4874 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u90 Z1532 90),Z6071,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u36 Z2653 36),Z7001,(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z983 24),(R Z5080 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1944,Z6438,Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z7143,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3771,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1179 u88 88),(R Z5349 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2166 108),Z6740,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3006 90),Z7264,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4310 u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1366 u31 31),Z5650,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u112 Z2387 112),Z6872,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3188,Z7640,Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z88,Z3397,Z7841,Z88⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6138,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2694 u100 100),Z7023,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z269,Z3642,Z269,Z269⟩,⟨Z1016,Z5135,Z1016,Z1016⟩,⟨Z2016,Z6599,Z2016,Z2016⟩,⟨(R u24 Z2878 24),Z7162,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5390 u86 86),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 Z2223 108),Z6760,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),Z7287,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4746,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1400 32),Z5825,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2515 49),Z6897,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,Z7677,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3456,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z913 u86 86),(R Z4949 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1817 u97 97),Z6202,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2739 113),Z7047,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3684,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1072 u86 86),(R Z5201 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2054 u48 48),Z6663,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u49 Z2914 49),Z7193,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3878,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1268 90),(R Z5416 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2321,Z6817,Z2321,Z2321⟩,⟨(R u108 Z3105 108),Z7374,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z695,Z4781,Z695,Z695⟩,⟨(R Z1445 u96 96),Z5959,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2543 49),Z6921,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7720,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨Z184,Z3503,Z184,Z184⟩,⟨Z965,Z5039,Z965,Z965⟩,⟨Z1896,Z6262,Z1896,Z1896⟩,⟨Z2779,Z7114,Z2779,Z2779⟩⟩,⟨⟨(R u24 Z372 24),Z3722,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1092 24),Z5311,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2113,Z6716,Z2113,Z2113⟩,⟨(R u113 Z2958 113),Z7232,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4110,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1327 90),Z5491,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2358,Z6850,Z2358,Z2358⟩,⟨(R u63 Z3140 63),Z7454,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z723,Z4805,Z723,Z723⟩,⟨Z1492,Z6019,Z1492,Z1492⟩,⟨(R u49 Z2596 49),Z6973,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3269 63),Z7793,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33100 ok33100)
