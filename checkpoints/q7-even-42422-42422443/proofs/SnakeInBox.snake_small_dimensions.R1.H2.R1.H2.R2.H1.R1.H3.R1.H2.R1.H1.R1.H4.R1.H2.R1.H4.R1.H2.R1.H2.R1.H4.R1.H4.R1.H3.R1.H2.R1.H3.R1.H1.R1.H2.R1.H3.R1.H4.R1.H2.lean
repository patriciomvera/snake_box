import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s25367 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 95667175669800) (lf 155655) (lf 155655)) (node (lf 102816082649227) (lf 16107143252) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758931085) (lf 6936804508817045258248) (lf 13758931085) (lf 13758931085)) (node (lf 136905775554745) (lf 7969939303522319876164) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624369291) (lf 85770228826140) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864357) (lf 108864469516308) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 882795691481792532) (lf 1794139) (lf 1794139)) (lf 3227907)) (node (node (lf 14563860617) (lf 105558753935400) (lf 14563860617) (lf 14563860617)) (node (lf 103916399648939) (lf 972882534281707562) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 7231925407792333471780) (lf 7047258149) (lf 7047258149)) (lf 3424633)) (node (node (lf 532513) (lf 810743596075876398) (lf 532513) (lf 532513)) (node (lf 9445602264933595545760) (lf 1004423676739420234) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943791) (lf 6936804527508742930474) (lf 16040943791) (lf 16040943791)) (lf 13691543596))) (node (node (node (lf 7158066364012550996100) (lf 16107307052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 1004403881100640264) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 8560172030501967134728) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445854497302812229816) (lf 9003002015344788996178) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 918820095555379338) (lf 864776898684125212) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 846777897163571364) (lf 860285396368900132) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9224371956933029675162) (lf 972875381952888852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260709)) (node (node (lf 10537361555) (lf 1117010363385823272) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 1004423675128807474) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047274535) (lf 8560136017098110894116) (lf 7047274535) (lf 7047274535)) (lf 95668451541038)) (node (node (lf 24741763391493) (lf 113261777944628) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630279) (lf 1098999268176199772) (lf 1630279) (lf 1630279)) (node (lf 16846332147) (lf 8560118010396182773810) (lf 16846332147) (lf 16846332147)) (lf 981880387217866798))) (node (node (node (lf 13221798021) (lf 13826097296) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 860277698176778252) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 7969732107153134878732) (lf 48933972254741) (lf 48933972254741)) (lf 114852675792889672658288700)) (node (node (lf 88520417976457) (lf 102258474057768) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968418983) (lf 1004423674189283364) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832844956) (lf 990899676335603732) (lf 14832844956) (lf 14832844956)) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 837769590141796396) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 882810542942093372) (lf 33538661785629) (lf 33538661785629)) (node (lf 136905372803303) (lf 6789167522324991524902) (lf 136905372803303) (lf 136905372803303)) (lf 113260637683740)) (node (node (lf 56628540203047) (lf 1116992771199762486) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973270537) (lf 846751500763037704) (lf 5973270537) (lf 5973270537)) (node (lf 136905641205941) (lf 7748515317645549535288) (lf 136905641205941) (lf 136905641205941)) (lf 981886984287633466))) (node (node (node (lf 1122313) (lf 837755296490520604) (lf 1122313) (lf 1122313)) (node (lf 8929061901273685835922) (lf 1044940126306500620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 8560117989505461846028) (lf 135804116066455) (lf 135804116066455)) (lf 2023647)) (node (node (lf 10182836931262867980292) (lf 864790088797028392) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023593) (lf 945860936248999974) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 6936723459416915230756) (lf 1990885) (lf 1990885)) (lf 3391835)) (node (node (lf 1319063) (lf 1116998268757737516) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 972885284470063172) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 7969840207837843128358) (lf 16846250187) (lf 16846250187)) (lf 16107462696)) (node (node (lf 31338833158153) (lf 13826097236) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813212455051) (lf 6272640657369000624136) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880247) (lf 7969876248729490063420) (lf 16577880247) (lf 16577880247)) (lf 117660831105108)))) (node (node (node (node (lf 1138821) (lf 105562780467240) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 1117010363654537302) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 8117396129536604045320) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303956283625) (lf 8117540277710028996676) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1206980094170578948) (lf 6862999529118679597084) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64325524299797) (lf 122609640030228) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 1044925280483049492) (lf 121510733439179) (lf 121510733439179)) (lf 3260685)) (node (node (lf 14564139169) (lf 13690896424) (lf 14564139169) (lf 14564139169)) (node (lf 138001394393259) (lf 1098983323848310826) (lf 138001394393259) (lf 138001394393259)) (node (lf 1908965) (lf 9002812838871671652388) (lf 1908965) (lf 1908965)) (lf 3187075)) (node (node (lf 1319057) (lf 864786794288775214) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 1004423677276291154) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 7969840210036866383914) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 117658683621420))) (node (node (node (lf 2483101701) (lf 131953476108340) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 1004410478170505224) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610195) (lf 8560181037701221892104) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056315) (lf 9003056064037875679324) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 131955221037084) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675319574692) (lf 860290893927120932) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241869909) (lf 882806686598234132) (lf 6241869909) (lf 6241869909)) (lf 3424553)) (node (node (lf 12550627475) (lf 819750793317302316) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 860290895269298232) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257863) (lf 7969876235535350530084) (lf 15638257863) (lf 15638257863)) (lf 102265521307706)) (node (node (lf 88255274414894044026257412) (lf 1116991671688134708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575865442498) (lf 630578715964833800) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577880243) (lf 9002857882564526833714) (lf 16577880243) (lf 16577880243)) (lf 837768497676632116))) (node (node (node (lf 4764803079) (lf 16107815056) (lf 4764803079) (lf 4764803079)) (node (lf 92484965266054652776169490) (lf 860285394758287372) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045589) (lf 6567788564747913576460) (lf 64327672045589) (lf 64327672045589)) (lf 1007735)) (node (node (lf 720655664502898824) (lf 5637505064) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 1099000915631702052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 972892974139195412) (lf 1827023) (lf 1827023)) (lf 3522881)) (node (node (lf 103914654638221) (lf 1116992771199516716) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187765) (lf 945860937725395004) (lf 106115557187765) (lf 106115557187765)) (node (lf 131957033582820) (lf 9002776811174164250662) (lf 131957033582820) (lf 131957033582820)) (lf 89620667662364)) (node (node (lf 127005875364007) (lf 112162669297722) (lf 127005875364007) (lf 127005875364007)) (node (lf 565257) (lf 1044909887320129544) (lf 565257) (lf 565257)) (node (lf 1117027414004498612) (lf 7748524324844804292664) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 113262785462336))) (node (node (node (lf 79174032212100) (lf 131951864643612) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339638579221) (lf 122606552645652) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 8560136003903971360780) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445859000902036996286)) (node (node (lf 10182981059645553156100) (lf 963869282075574312) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953526455) (lf 990896932522786854) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 7969741127546529169444) (lf 1990887) (lf 1990887)) (lf 3440993)) (node (node (lf 1269911) (lf 16107814956) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 1044942878508122180) (lf 1564847) (lf 1564847)) (node (lf 16175112397) (lf 7305793449980110340134) (lf 16175112397) (lf 16175112397)) (lf 95668450738220)) (node (node (lf 10920724715757726105608) (lf 119860458651738) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8634058124478226456770) (lf 7305658325498614562824) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9150697582724241866934) (lf 7969885255928744820796) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 131956026663002)))) (node (node (node (node (lf 1138823) (lf 16107307048) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 860277697908342792) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998018190) (lf 7969840191345168711688) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641238713) (lf 9003002007648207601732) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 112709673787531) (lf 810733703155580956) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025331) (lf 122610311200788) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733373595) (lf 882796790993436692) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 118759605141654) (lf 13825114152) (lf 118759605141654) (lf 118759605141654)) (node (lf 138001260109979) (lf 1004406082942500914) (lf 138001260109979) (lf 138001260109979)) (node (lf 2007269) (lf 7969822192339821985828) (lf 2007269) (lf 2007269)) (lf 3539325)) (node (node (lf 352291) (lf 7084387492795500675124) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 990910678095855704) (lf 1728707) (lf 1728707)) (node (lf 17248952553) (lf 7969876238833885413418) (lf 17248952553) (lf 17248952553)) (lf 10939760684))) (node (node (node (lf 2483200005) (lf 1116992772810670134) (lf 2483200005) (lf 2483200005)) (node (lf 16174669969) (lf 1004418174752014344) (lf 16174669969) (lf 16174669969)) (node (lf 51132995624981) (lf 9003056017858387312648) (lf 51132995624981) (lf 51132995624981)) (lf 16846315739)) (node (node (lf 13892706443) (lf 85770229153820) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 891817740586237988) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 1044936275599491092) (lf 51133398294557) (lf 51133398294557)) (lf 3162419)) (node (node (lf 14698373275) (lf 819754091852234796) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 1004411580903374904) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 8560235096289913225252) (lf 16577781959) (lf 16577781959)) (lf 119859854835802)) (node (node (lf 1026919682161262724) (lf 7084387493895012302902) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 6789032397843495747592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007157) (lf 9002983983354093436978) (lf 2007157) (lf 2007157)) (lf 864791194952532022))) (node (node (node (lf 11208302727) (lf 16107307092) (lf 11208302727) (lf 11208302727)) (node (lf 100617462112403) (lf 882810539720867852) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104419557713788950) (lf 8560036924712169029644) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2105583)) (node (node (lf 5570453523) (lf 136347495268392) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813353) (lf 860288695038050342) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 990910671452045332) (lf 843877) (lf 843877)) (lf 3293509)) (node (node (lf 846764701413228684) (lf 102260219002924) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 864795044787683484) (lf 1044940129527726140) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925227) (lf 6936804525309719674918) (lf 1925227) (lf 1925227)) (lf 95668450738216)) (node (node (lf 1035927981061849222) (lf 131955221332032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 729097) (lf 6789140484234552836104) (lf 729097) (lf 729097)) (node (lf 8121147479) (lf 9002956965054864048184) (lf 8121147479) (lf 8121147479)) (lf 131954483134528))) (node (node (node (lf 5033517067) (lf 819740897712635932) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299827) (lf 105015306240020) (lf 64325524299827) (lf 64325524299827)) (node (lf 729175) (lf 7969885229540465754124) (lf 729175) (lf 729175)) (lf 1056889)) (node (node (lf 1499287) (lf 864791188308672552) (lf 1499287) (lf 1499287)) (node (lf 136902151184565) (lf 1098983323579875366) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925315) (lf 6789167521225479897124) (lf 1925315) (lf 1925315)) (lf 3309923)) (node (node (lf 1237135) (lf 1117010363385823276) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 1004413780866187334) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16108044492) (lf 8560172046994641551398) (lf 16108044492) (lf 16108044492)) (lf 107214463729708)) (node (node (lf 32438747504683) (lf 13825441876) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 9002758780282980319240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528305946681) (lf 9002983988851651575868) (lf 66528305946681) (lf 66528305946681)) (lf 85771571003420)))) (node (node (node (node (lf 1204363) (lf 100065222246444) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1004396184519131144) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 7305793433487435923464) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303956054201) (lf 9003056051943247773766) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 112710479126669) (lf 837755300919853084) (lf 112710479126669) (lf 112710479126669)) (node (lf 103916265447589) (lf 134155384815636) (lf 103916265447589) (lf 103916265447589)) (node (lf 138003407855771) (lf 828755793682972692) (lf 138003407855771) (lf 138003407855771)) (lf 3490077)) (node (node (lf 1269787) (lf 117653516222504) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 945860937054306354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443547813) (lf 7231970443788607258660) (lf 16443547813) (lf 16443547813)) (lf 107212853870620)) (node (node (lf 1400995) (lf 9150449850652492824628) (lf 1400995) (lf 1400995)) (node (lf 112163408068740) (lf 1098997069152944216) (lf 112163408068740) (lf 112163408068740)) (node (lf 7852679251) (lf 8560262121186212380714) (lf 7852679251) (lf 7852679251)) (lf 113261375938606))) (node (node (node (lf 11074084997) (lf 105562780631104) (lf 11074084997) (lf 11074084997)) (node (lf 16107552912) (lf 1044940126038065160) (lf 16107552912) (lf 16107552912)) (node (lf 51133264076869) (lf 972854491231715340) (lf 51133264076869) (lf 51133264076869)) (lf 16846119099)) (node (node (lf 7600842263877932630150) (lf 1116978477817331740) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 1004418176631062564) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 1044938474622779412) (lf 8389369885) (lf 8389369885)) (lf 3359035)) (node (node (lf 51129237020685) (lf 98961684070444) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311925) (lf 1044940129259290680) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908841) (lf 8560280132286187012132) (lf 1908841) (lf 1908841)) (lf 783715955829489692)) (node (node (lf 25841275035655) (lf 864791189650931766) (lf 25841275035655) (lf 25841275035655)) (node (lf 729159) (lf 8117197971152999383048) (lf 729159) (lf 729159)) (node (lf 68727329169461) (lf 7969840217733447778360) (lf 68727329169461) (lf 68727329169461)) (lf 100066497888310))) (node (node (node (lf 11208417415) (lf 16107307132) (lf 11208417415) (lf 11208417415)) (node (lf 6863008549520194945170) (lf 945860934504169484) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 7969759128750899150860) (lf 119311441748119) (lf 119311441748119)) (lf 2056431)) (node (node (lf 14161240211) (lf 837765192095219752) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 1004410480183771174) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 1099005860212703252) (lf 942187) (lf 942187)) (lf 3162451)) (node (node (lf 990895282651873420) (lf 113262583087148) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105565801316508) (lf 891820491177246788) (lf 105565801316508) (lf 105565801316508)) (node (lf 1925323) (lf 8117396146029278461990) (lf 1925323) (lf 1925323)) (lf 13825761320)) (node (node (lf 57727112241189) (lf 1116998268757901376) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246156182241290) (lf 7969732104954111623176) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16712130791) (lf 8560280143281303289912) (lf 16712130791) (lf 16712130791)) (lf 13826023508))) (node (node (node (lf 13624254603) (lf 963856087935975452) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286629) (lf 105015977410580) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901717) (lf 747687700647411732) (lf 8120901717) (lf 8120901717)) (lf 17249018049)) (node (node (lf 12282159239) (lf 100063880069160) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 882810541734133802) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 8117333094534983532580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277173)) (node (node (lf 1826959) (lf 136347764326444) (lf 1826959) (lf 1826959)) (node (lf 12953559201) (lf 1044943978019749958) (lf 12953559201) (lf 12953559201)) (node (lf 16175194343) (lf 9002956955159259398182) (lf 16175194343) (lf 16175194343)) (lf 102265520603180)) (node (node (lf 58827831894059) (lf 1117010363385823316) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832738507) (lf 8560054936911655288840) (lf 14832738507) (lf 14832738507)) (node (lf 113643491687329514818043960) (lf 7969885260326791331908) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 981870490338148380))))) (node (node (node (node (node (lf 286739) (lf 98965710602280) (lf 286739) (lf 286739)) (node (lf 129205167055019) (lf 136347764326484) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832738445) (lf 7231952413996934955016) (lf 14832738445) (lf 14832738445)) (node (lf 136905775456473) (lf 8117513256112264724548) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13624500363) (lf 6641611578635998052380) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 122608834625556) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 945846087204503572) (lf 51133398278219) (lf 51133398278219)) (lf 3293443)) (node (node (lf 14564139159) (lf 131954280759336) (lf 14564139159) (lf 14564139159)) (node (lf 103916399648923) (lf 990896932791222314) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 7969795170742057713700) (lf 7852564549) (lf 7852564549)) (lf 3449251)) (node (node (lf 1319069) (lf 819750795330633774) (lf 1319069) (lf 1319069)) (node (lf 565315) (lf 1044957722653294666) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 7231952432688632627242) (lf 16040911055) (lf 16040911055)) (lf 13825761324))) (node (node (node (lf 1089541) (lf 136349106503724) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 860290892048072712) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 9002893888271801679880) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9187586568371679461560) (lf 9003056058540317540434) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 918820095354028164) (lf 112160655704092) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 1004400584444756004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029609626) (lf 1044932977064558612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309861)) (node (node (lf 10537361547) (lf 119855089664040) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 1044957721042681906) (lf 35738222026797) (lf 35738222026797)) (node (lf 6912794663) (lf 9002857874867945439268) (lf 6912794663) (lf 6912794663)) (lf 107214061830190)) (node (node (lf 88253503491431971867082756) (lf 131955221233716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 1099000919389798492) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443662547) (lf 9002839868166017318962) (lf 16443662547) (lf 16443662547)) (lf 131953073610798))) (node (node (node (lf 882795696314450053) (lf 13691387988) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 32439284441139) (lf 860278797688422412) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 8117306059743079727116) (lf 64327403610133) (lf 64327403610133)) (lf 14020102025499227422780)) (node (node (lf 9731940489) (lf 105557411594280) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 1044940127917113380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832730268) (lf 1044942872669356052) (lf 14832730268) (lf 14832730268)) (lf 3408193)) (node (node (lf 103914386186381) (lf 864791188308672556) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 1004410481660166204) (lf 68723570810925) (lf 68723570810925)) (node (lf 136905372803301) (lf 6936741474914936373286) (lf 136905372803301) (lf 136905372803301)) (lf 89620667334684)) (node (node (lf 56628540137479) (lf 918839889582620730) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047012361) (lf 882780298318872584) (lf 7047012361) (lf 7047012361)) (node (lf 136355885498596) (lf 7969876246530466807864) (lf 136355885498596) (lf 136355885498596)) (lf 131954483085370))) (node (node (node (lf 1188972292462395396) (lf 864776894657396764) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1482805) (lf 1044957718492545036) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 7231970430594467725324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023615)) (node (node (lf 10182981046450943836164) (lf 112162266054696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 1004418176765280294) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876163) (lf 7231871364596804927524) (lf 1876163) (lf 1876163)) (lf 3490139)) (node (node (lf 1319055) (lf 105561438289964) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 1004421477313478724) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 8117414160427787976742) (lf 16846250155) (lf 16846250155)) (lf 16107724840)) (node (node (lf 57728185999397) (lf 16107815116) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410282221707) (lf 6789149491433807593480) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781975) (lf 8117450201319434911804) (lf 16577781975) (lf 16577781975)) (lf 119857706909780)))) (node (node (node (node (lf 1204357) (lf 13691387944) (lf 1204357) (lf 1204357)) (node (lf 1053944578863022218) (lf 1004379691844468744) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 8560117987306438590472) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956283609) (lf 8560262135479863541828) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1206988890263601156) (lf 7084360458003596869660) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 64324987297813) (lf 118760074313748) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 1098968476816801812) (lf 138003542139091) (lf 138003542139091)) (lf 3293453)) (node (node (lf 14564139145) (lf 117661435084840) (lf 14564139145) (lf 14564139145)) (node (lf 138001394393243) (lf 860288695843356722) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443580645) (lf 6936804524210208047140) (lf 16443580645) (lf 16443580645)) (lf 3375485)) (node (node (lf 1581217) (lf 6863008549512073887796) (lf 1581217) (lf 1581217)) (node (lf 1614019) (lf 1044957723190165586) (lf 1614019) (lf 1614019)) (node (lf 16175194345) (lf 8117414162626811232298) (lf 16175194345) (lf 16175194345)) (lf 119857706909740))) (node (node (node (lf 1409392645) (lf 1116991673299042356) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 891817738707189768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 9002956938666584981512) (lf 48933972369429) (lf 48933972369429)) (lf 8389615707)) (node (node (lf 11745239183) (lf 981870486714220572) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675520925860) (lf 1004406082002976804) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8389369947) (lf 891813885987192852) (lf 8389369947) (lf 8389369947)) (lf 3162411)) (node (node (lf 14698111123) (lf 837765192095219756) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 1004406083345154104) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 8560172045895129923620) (lf 15638257831) (lf 15638257831)) (lf 105564056191040)) (node (node (lf 98967120789636) (lf 9150566944242804670516) (lf 98967120789636) (lf 98967120789636)) (node (lf 963883583311200390) (lf 6051162634893771505672) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846315731) (lf 8560172053591711318066) (lf 16846315731) (lf 16846315731)) (lf 113261778591796))) (node (node (node (lf 4765048839) (lf 136353267449976) (lf 4765048839) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 860288693293219852) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 6789149493632830849036) (lf 64327135043605) (lf 64327135043605)) (lf 14093889000144529899582)) (node (node (lf 1204243) (lf 117653515894824) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 860280998456541222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761945) (lf 990907372917112852) (lf 761945) (lf 761945)) (lf 3547567)) (node (node (lf 121506840682637) (lf 100063880069164) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187741) (lf 1004418178241675324) (lf 106115557187741) (lf 106115557187741)) (node (lf 136355080093924) (lf 6789203551122010554406) (lf 136355080093924) (lf 136355080093924)) (lf 10939105320)) (node (node (lf 819750800901554310) (lf 1117004870659801152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047159877) (lf 1098953083653881864) (lf 7047159877) (lf 7047159877)) (node (lf 134706416615604) (lf 7969885253729721565240) (lf 134706416615604) (lf 134706416615604)) (lf 105564055699520))) (node (node (node (lf 1138699) (lf 1116978477548240924) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 105014500835348) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 7305793435686459179020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067577)) (node (node (lf 5838921751) (lf 131953475354664) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 1004423674323501094) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 8117315080136474017828) (lf 1892547) (lf 1892547)) (lf 3490145)) (node (node (lf 1269903) (lf 16106815532) (lf 1269903) (lf 1269903)) (node (lf 1581121) (lf 1044957722250641476) (lf 1581121) (lf 1581121)) (node (lf 131957100675276) (lf 7748515307749944885286) (lf 131957100675276) (lf 131957100675276)) (lf 95662008287276)) (node (node (lf 10920940896786378440712) (lf 117661569302612) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8043708269824413548682) (lf 7969741112153366380552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 8560181066288524214332) (lf 2039929) (lf 2039929)) (lf 136355549569144)))) (node (node (node (node (lf 1204359) (lf 136349106503720) (lf 1204359) (lf 1204359)) (node (lf 33538124898317) (lf 1004392885984198664) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 8117414143935113560072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641107641) (lf 9003056050843736145988) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 112710479093899) (lf 6863008536317934354460) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915996995749) (lf 127556167467028) (lf 103915996995749) (lf 103915996995749)) (node (lf 138003542139035) (lf 945847186716147732) (lf 138003542139035) (lf 138003542139035)) (lf 3277077)) (node (node (lf 118759605059720) (lf 119860592590888) (lf 118759605059720) (lf 118759605059720)) (node (lf 138001260044443) (lf 882810542271004722) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876165) (lf 8117396144929766834212) (lf 1876165) (lf 1876165)) (lf 3383707)) (node (node (lf 417827) (lf 837768492375031860) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1004423677678944344) (lf 1613893) (lf 1613893)) (node (lf 1974505) (lf 8560172049193664806954) (lf 1974505) (lf 1974505)) (lf 13087244332))) (node (node (node (lf 4630683653) (lf 864793392700719162) (lf 4630683653) (lf 4630683653)) (node (lf 16174817425) (lf 972882532000006152) (lf 16174817425) (lf 16174817425)) (node (lf 64327135158341) (lf 738667307118788620) (lf 64327135158341) (lf 64327135158341)) (lf 16846315707)) (node (node (lf 11745222791) (lf 9150566931048665137180) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 1004411579561197604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1098979471933243412) (lf 68725718605853) (lf 68725718605853)) (lf 3309875)) (node (node (lf 8043618171440365453450) (lf 837768490630152236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 945860937456959544) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 9002956954059747770404) (lf 16577781927) (lf 16577781927)) (lf 10939924604)) (node (node (lf 1026919682161262724) (lf 837769591886659638) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581701) (lf 6936606350433440595976) (lf 581701) (lf 581701)) (node (lf 68727597867093) (lf 9003056040948131495986) (lf 68727597867093) (lf 68727597867093)) (lf 113262785380406))) (node (node (node (lf 13355786375) (lf 9664692308) (lf 13355786375) (lf 13355786375)) (node (lf 133602945179827) (lf 891817738975625228) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104419557713690646) (lf 9002758782482003574796) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 2105567)) (node (node (lf 12013723795) (lf 8321859624) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 1004403883113906214) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 1098997064119549972) (lf 942181) (lf 942181)) (lf 3342661)) (node (node (lf 990879889489084556) (lf 1116994970222805036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105565801365684) (lf 1044957721713770556) (lf 105565801365684) (lf 105565801365684)) (node (lf 7181262891) (lf 7231952430489609371686) (lf 7181262891) (lf 7181262891)) (lf 100066497314856)) (node (node (lf 8486322024707295297670) (lf 113262583578688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 860169) (lf 6936714436824497684488) (lf 860169) (lf 860169)) (node (lf 8121147447) (lf 8117540271112959230008) (lf 8121147447) (lf 8121147447)) (lf 1116998271643877440))) (node (node (node (lf 9597722763) (lf 837755296490553372) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 122607492284436) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901719) (lf 8560181039900245147660) (lf 8120901719) (lf 8120901719)) (lf 8658034753)) (node (node (lf 1761431) (lf 112162400288808) (lf 1761431) (lf 1761431)) (node (lf 16711622837) (lf 1099000915765919782) (lf 16711622837) (lf 16711622837)) (node (lf 1925283) (lf 6936741473815424745508) (lf 1925283) (lf 1925283)) (lf 3342691)) (node (node (lf 1564823) (lf 117656066375724) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601568) (lf 1004418178912763974) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15705342156) (lf 9002893904764476096550) (lf 15705342156) (lf 15705342156)) (lf 100066497314860)) (node (node (lf 32438613270539) (lf 119860592869466) (lf 32438613270539) (lf 32438613270539)) (node (lf 121509793849541) (lf 6789167505832317108232) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500640313) (lf 8560280145480326545468) (lf 66527500640313) (lf 66527500640313)) (lf 837755302262030364)))) (node (node (node (node (lf 1335435) (lf 102264245534764) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 860285394489851912) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 7748515291257270468616) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136904835801273) (lf 8117540285406610391122) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112710479093893) (lf 927847086824095772) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859493557) (lf 860278799299035172) (lf 134702859493557) (lf 134702859493557)) (node (lf 138003407790235) (lf 828760191729549332) (lf 138003407790235) (lf 138003407790235)) (lf 3522845)) (node (node (lf 3959660571) (lf 16106815528) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 972882534818578482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15369543845) (lf 7305757420083579682852) (lf 15369543845) (lf 15369543845)) (lf 10939924520)) (node (node (lf 1466531) (lf 864790092823658548) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 1099000919121363032) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852679219) (lf 6936804531906789441586) (lf 7852679219) (lf 7852679219)) (lf 113262785314862))) (node (node (node (lf 13221568645) (lf 131954281414720) (lf 13221568645) (lf 13221568645)) (node (lf 131954281660560) (lf 1098983321566609416) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672078421) (lf 6125057699778824273932) (lf 64327672078421) (lf 64327672078421)) (lf 1130536563082215610)) (node (node (lf 79724190736521) (lf 95660598984744) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 972882533879054372) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 1098981670956531732) (lf 68725718556701) (lf 68725718556701)) (lf 3391803)) (node (node (lf 51131384569877) (lf 131953475354668) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 1044957721445335096) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274537) (lf 9003001990056021557284) (lf 7047274537) (lf 7047274537)) (lf 819744752848519196)) (node (node (lf 30239321546759) (lf 9150449851752004452406) (lf 30239321546759) (lf 30239321546759)) (node (lf 860231) (lf 8559919828922833928200) (lf 860231) (lf 860231)) (node (lf 112434528969722038816768052) (lf 8560136028093227171896) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 864793393975787578))) (node (node (node (lf 13355901063) (lf 85764860084252) (lf 13355901063) (lf 13355901063)) (node (lf 8929061901273753084066) (lf 972882532268441612) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415303) (lf 8117333081340843999244) (lf 135804250415303) (lf 135804250415303)) (lf 2056415)) (node (node (lf 14161436819) (lf 864786790262095912) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 891817740720455718) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 6272640672762163413028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227987)) (node (node (lf 990895282853224588) (lf 105558753935404) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 532543) (lf 1004411581708681284) (lf 532543) (lf 532543)) (node (lf 1925291) (lf 8560118003799113007142) (lf 1925291) (lf 1925291)) (lf 13826023464)) (node (node (lf 31338833174537) (lf 105561438453824) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519691862294538) (lf 8117306057544056471560) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130775) (lf 9003002001051137835064) (lf 16712130775) (lf 16712130775)) (lf 16107815107))) (node (node (node (lf 11476787339) (lf 981870486713892892) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 122608163454996) (lf 33538930286613) (lf 33538930286613)) (node (lf 991321) (lf 801730896981164052) (lf 991321) (lf 991321)) (lf 17248952513)) (node (node (lf 14429642887) (lf 112162668757032) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 891817740988891178) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 8560054952304818077732) (lf 1876069) (lf 1876069)) (lf 3309941)) (node (node (lf 8191210140627507527822) (lf 6715425586424339398702) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 17248559293) (lf 1044957722384859206) (lf 17248559293) (lf 17248559293)) (node (lf 16175194319) (lf 8560262118987189125158) (lf 16175194319) (lf 16175194319)) (lf 102259078152236)) (node (node (lf 90068884532267570048622626) (lf 117656066375764) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13758980237) (lf 7231925392399170682888) (lf 13758980237) (lf 13758980237)) (node (lf 113643749955258445145505848) (lf 8117459212916736180292) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 131951865495580))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100065222246440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 9150566962934502342742) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990904631520952460) (lf 7305739390291907379208) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905775456441) (lf 8560235113882099269700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7453250302387237781643) (lf 6862972507520915324956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 111063492804628) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388745191374874) (lf 972867685371379732) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3293449)) (node (node (lf 12416458889) (lf 1116998268757737512) (lf 12416458889) (lf 12416458889)) (node (lf 138001394393267) (lf 1004423674591936554) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 8117369123332002562084) (lf 7852564517) (lf 7852564517)) (lf 3506553)) (node (node (lf 10805813393) (lf 837765193840148526) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 972892981051457618) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 8560118005998136262698) (lf 16040911023) (lf 16040911023)) (lf 10939433004))) (node (node (node (lf 872488965) (lf 113261778436148) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 1004406080123928584) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 7969885227341442498568) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302006923448) (lf 8560280160873489334360) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 918820095555379332) (lf 981896879422521372) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1098981675520925874) (lf 860288694903832612) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956382669815962) (lf 1098976173398310932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326245)) (node (node (lf 12550643867) (lf 136347764326440) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 1098983324385181746) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 7305793448880598712356) (lf 16040927463) (lf 16040927463)) (lf 100066498052150)) (node (node (lf 88255274378863047984037892) (lf 1117005969366122548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151111) (lf 1099005865245966440) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443662515) (lf 7969840214434912895026) (lf 16443662515) (lf 16443662515)) (lf 95668451377198))) (node (node (node (lf 1105927) (lf 16107798672) (lf 1105927) (lf 1105927)) (node (lf 32439284424723) (lf 1004393985764278284) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045637) (lf 8560027917512914272268) (lf 64327672045637) (lf 64327672045637)) (lf 14020102025498824769596)) (node (node (lf 10805715085) (lf 13690568744) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 1044957720103157796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 1098986069003108372) (lf 1827035) (lf 1827035)) (lf 3440961)) (node (node (lf 121506572230797) (lf 112162400288812) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 1004411581171810364) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117024664621465828) (lf 7969759143044550311974) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 981874339434151964)) (node (node (lf 88859811120685952419553314) (lf 9150449853951027707962) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 729157) (lf 945830694041583624) (lf 729157) (lf 729157)) (node (lf 1117027414004498612) (lf 8560172056890246201400) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 102265521143866))) (node (node (node (lf 9731907719) (lf 112160655343644) (lf 9731907719) (lf 9731907719)) (node (lf 33538930286643) (lf 1098983321835044876) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191327264458147414166) (lf 7969840193544191967244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1958111)) (node (node (lf 10182981059645083369476) (lf 113261777682472) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 972882534013272102) (lf 12416639157) (lf 12416639157)) (node (lf 1876131) (lf 7305658340891777351716) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 1564833) (lf 13826097196) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 990899682979577924) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 8560136018197622521894) (lf 15772246187) (lf 15772246187)) (lf 136350381572136)) (node (node (lf 57727112224777) (lf 119860458373204) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 6936723444023752441864) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781943) (lf 8560172059089269456956) (lf 16577781943) (lf 16577781943)) (lf 16107724884)))) (node (node (node (node (lf 1335429) (lf 13825605672) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 105012487421960) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 7231970428395444469768) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303956283577) (lf 9002983993249698086980) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887652997285959254020) (lf 810733700471226396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103916265447603) (lf 122610042732564) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510733439131) (lf 765703198936973332) (lf 121510733439131) (lf 121510733439131)) (lf 3326221)) (node (node (lf 101165808402568) (lf 136353133035560) (lf 101165808402568) (lf 101165808402568)) (node (lf 102816351084699) (lf 1004403883919212594) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638241477) (lf 7231952429390097743908) (lf 15638241477) (lf 15638241477)) (lf 3391869)) (node (node (lf 303139) (lf 7084369478396991160372) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1098993770618060882) (lf 1630403) (lf 1630403)) (node (lf 1974511) (lf 8560136020396645777450) (lf 1974511) (lf 1974511)) (lf 136350381572140))) (node (node (node (lf 2483134469) (lf 864791193677463606) (lf 2483134469) (lf 2483134469)) (node (lf 12953444497) (lf 1004411577682149384) (lf 12953444497) (lf 12953444497)) (node (lf 51132995625029) (lf 8560262102494514708488) (lf 51132995625029) (lf 51132995625029)) (lf 8389615675)) (node (node (lf 13892722831) (lf 131951865004060) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 882810541331480612) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 945857082320945172) (lf 6241869853) (lf 6241869853)) (lf 3309867)) (node (node (lf 12550627467) (lf 864786790262095916) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 882810542673657912) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 9002893903664964468772) (lf 16040911047) (lf 16040911047)) (lf 107215269789760)) (node (node (lf 125356406513826) (lf 1117024661063794740) (lf 125356406513826) (lf 125356406513826)) (node (lf 1035941177349128326) (lf 6124949611188743929864) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846315699) (lf 9002893911361545863218) (lf 16846315699) (lf 16846315699)) (lf 98966986260532))) (node (node (node (lf 9597689991) (lf 13825605756) (lf 9597689991) (lf 9597689991)) (node (lf 92487031319405306755432466) (lf 860290892316508172) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 6936723446222775697420) (lf 1761367) (lf 1761367)) (lf 2105595)) (node (node (lf 3422724115) (lf 119852807585832) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 860285396503117862) (lf 1515577) (lf 1515577)) (node (lf 761889) (lf 1044950569250865172) (lf 761889) (lf 761889)) (lf 3178821)) (node (node (lf 121508719763613) (lf 864793387331960876) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399665309) (lf 972882535489667132) (lf 103916399665309) (lf 103916399665309)) (node (lf 136355549880550) (lf 6936777503711955402790) (lf 136355549880550) (lf 136355549880550)) (lf 4496654376)) (node (node (lf 1035927981531652258) (lf 112163071950912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7046995977) (lf 6125057697579801018376) (lf 7046995977) (lf 7046995977)) (node (lf 136355885383860) (lf 8560181064089500958776) (lf 136355885383860) (lf 136355885383860)) (lf 981890282822516800))) (node (node (node (lf 2885787659) (lf 85770228793372) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834789) (lf 122606686879764) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 7969876222341210996748) (lf 1777753) (lf 1777753)) (lf 1056893)) (node (node (lf 1237139) (lf 98964368425000) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 1044940128051331110) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 8560036937906308562980) (lf 1892515) (lf 1892515)) (lf 3514795)) (node (node (lf 1564827) (lf 136347495596076) (lf 1564827) (lf 1564827)) (node (lf 11806208975238779568160) (lf 1098986074036666436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16108044516) (lf 7969876236634862157862) (lf 16108044516) (lf 16108044516)) (lf 98966985670700)) (node (node (lf 10920940896786378424328) (lf 119860592590932) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8634004080183119200394) (lf 8117315064743311228936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528306077785) (lf 8117540273311982485564) (lf 66528306077785) (lf 66528306077785)) (lf 16107724924)))) (node (node (node (node (lf 1335431) (lf 9664692264) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 860278797419986952) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 8560136001704948105224) (lf 1728595) (lf 1728595)) (node (lf 141303956185305) (lf 8560262136579375169606) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86321394720901) (lf 7084387479601361141788) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702859460787) (lf 127558314950676) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003407855819) (lf 1044926379994693652) (lf 138003407855819) (lf 138003407855819)) (lf 3293461)) (node (node (lf 972878685320429704) (lf 16107814952) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 7010609527555859234970) (lf 1004410480989077554) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876133) (lf 8560118002699601379364) (lf 1876133) (lf 1876133)) (lf 3539327)) (node (node (lf 1351843) (lf 837768495059386420) (lf 1351843) (lf 1351843)) (node (lf 11953940565910645915652) (lf 1044953873624399960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2105585) (lf 8560181056392919564330) (lf 2105585) (lf 2105585)) (lf 837765199141748782))) (node (node (node (lf 4630814725) (lf 102264246075450) (lf 4630814725) (lf 4630814725)) (node (lf 12886327440) (lf 1004421473286946824) (lf 12886327440) (lf 12886327440)) (node (lf 46734814781461) (lf 747674506507747340) (lf 46734814781461) (lf 46734814781461)) (lf 16846250203)) (node (node (lf 13892706439) (lf 981870488995971100) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 909832139095752740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 882808885621522452) (lf 8389369941) (lf 8389369941)) (lf 3424567)) (node (node (lf 1286173) (lf 864790088797028396) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 972882535221231672) (lf 35738221977645) (lf 35738221977645)) (node (lf 15503777959) (lf 8560262117887677497380) (lf 15503777959) (lf 15503777959)) (lf 89620666974236)) (node (node (lf 1368103) (lf 837769594571014198) (lf 1368103) (lf 1368103)) (node (lf 7047012421) (lf 7231754255613330292744) (lf 7047012421) (lf 7047012421)) (node (lf 68727597867061) (lf 7231970454783723536440) (lf 68727597867061) (lf 68727597867061)) (lf 981884785264377910))) (node (node (node (lf 11208351879) (lf 119856432119898) (lf 11208351879) (lf 11208351879)) (node (lf 133603213615283) (lf 1004411577950584844) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748167) (lf 6936741460621285212172) (lf 119311441748167) (lf 119311441748167)) (lf 2105535)) (node (node (lf 14161207443) (lf 810743593928343592) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 860290894061338662) (lf 35737953558569) (lf 35737953558569)) (node (lf 827459) (lf 1044956066809085972) (lf 827459) (lf 827459)) (lf 3162443)) (node (node (lf 990895282853224602) (lf 102262903357484) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 105565801365660) (lf 1098983325056270396) (lf 105565801365660) (lf 105565801365660)) (node (lf 1958123) (lf 7305739406784581795878) (lf 1958123) (lf 1958123)) (lf 102265520603176)) (node (node (lf 31338833174565) (lf 981890277923520576) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047159817) (lf 7231862342004387381256) (lf 7047159817) (lf 7047159817)) (node (lf 7986667575) (lf 8560262128882793775160) (lf 7986667575) (lf 7986667575)) (lf 105564056027200))) (node (node (node (lf 10403029131) (lf 864776894657429532) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412517) (lf 105015708942356) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 8560235083095773691916) (lf 8120901719) (lf 8120901719)) (lf 1056833)) (node (node (lf 12282159251) (lf 100061195714600) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 860290894329774122) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 7231889378995314442276) (lf 1990851) (lf 1990851)) (lf 3285391)) (node (node (lf 1826967) (lf 119855089664044) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705568800) (lf 1004421477447696454) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16107995340) (lf 8560181054193896308774) (lf 16107995340) (lf 16107995340)) (lf 100060054863916)) (node (node (lf 58827831877675) (lf 136355549659256) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980293) (lf 6936741458422261956616) (lf 13758980293) (lf 13758980293)) (node (lf 113643749955258445950943320) (lf 9003002003250161090620) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 864776900026302492)))) (node (node (node (node (lf 1597579) (lf 105562780467244) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 1004400582565707784) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 7969876220142187741192) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445854497302812360920) (lf 9002984000946279481426) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 702640716170477700) (lf 864776895999770652) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025317) (lf 1004393987374891044) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675210) (lf 846774590507466772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178789)) (node (node (lf 6107144219) (lf 136347495596072) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 1004421476105519154) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 7969840206738331500580) (lf 1892455) (lf 1892455)) (lf 13087408168)) (node (node (lf 1351717) (lf 112162266316852) (lf 1351717) (lf 1351717)) (node (lf 125357547602052) (lf 1044956072647655516) (lf 125357547602052) (lf 125357547602052)) (node (lf 7718199347) (lf 7969822200036403380274) (lf 7718199347) (lf 7718199347)) (lf 95668451049518))) (node (node (node (lf 11074117765) (lf 1116998270368809024) (lf 11074117765) (lf 11074117765)) (node (lf 131954281660560) (lf 1099000913752653832) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076821) (lf 6789140486433576091660) (lf 51133264076821) (lf 51133264076821)) (lf 68727329235005)) (node (node (lf 9731956877) (lf 98959536521256) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 1004421475165995044) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733389981) (lf 945863679390810132) (lf 121510733389981) (lf 121510733389981)) (lf 3506491)) (node (node (lf 51131384569869) (lf 1116991671687872556) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 1098983324787834936) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121032805) (lf 9003056033251550101540) (lf 8121032805) (lf 8121032805)) (lf 837759151358033948)) (node (node (lf 56628540153895) (lf 864791192335286326) (lf 56628540153895) (lf 56628540153895)) (node (lf 581641) (lf 738665108095533064) (lf 581641) (lf 581641)) (node (lf 112434676543674628493180980) (lf 9002857885863061717048) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 113262181244986))) (node (node (node (lf 13356032135) (lf 810733698323644444) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 990896930777956364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 8560054939110678544396) (lf 119311441649815) (lf 119311441649815)) (lf 2056383)) (node (node (lf 945853788618670227) (lf 819754091852234792) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524816023605) (lf 1004411579695415334) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 6567788577942053109796) (lf 1892581) (lf 1892581)) (lf 3424599)) (node (node (lf 270363) (lf 963875879145439276) (lf 270363) (lf 270363)) (node (lf 516155) (lf 909834889686761540) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 9002839861568947552294) (lf 16040943819) (lf 16040943819)) (lf 10939433000)) (node (node (lf 57728185999399) (lf 1117024661869101120) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416455883) (lf 8560027915313891016712) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 9003056044246666379320) (lf 16712130743) (lf 16712130743)) (lf 136353267867768))) (node (node (node (lf 13624270987) (lf 131951864676380) (lf 13624270987) (lf 13624270987)) (node (lf 64325524332597) (lf 107764957872148) (lf 64325524332597) (lf 64325524332597)) (node (lf 16711885015) (lf 828752495148040212) (lf 16711885015) (lf 16711885015)) (lf 141303889133760)) (node (node (lf 14429905047) (lf 112163071459368) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 1004411579963850794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 6789203550022498926628) (lf 7852597349) (lf 7852597349)) (lf 3342709)) (node (node (lf 4362346525) (lf 6862999539014284247086) (lf 4362346525) (lf 4362346525)) (node (lf 12953526433) (lf 1099000917913403462) (lf 12953526433) (lf 12953526433)) (node (lf 16175194287) (lf 8560280133385698639910) (lf 16175194287) (lf 16175194287)) (lf 107214866432044)) (node (node (lf 90068884478223274941366282) (lf 119855089664084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738501) (lf 8560090965708674318344) (lf 14832738501) (lf 14832738501)) (node (lf 113643749955257345633878072) (lf 8560181070686570725444) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 85771571658780))))) (node (node (node (node (node (lf 1106053) (lf 102264245534760) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 981902374833176662) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 7969822176946659196936) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775325369) (lf 9002956971651933814852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155085) (lf 6715425576528734748700) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 115461539381268) (lf 64325524299813) (lf 64325524299813)) (node (lf 12765696388745191309338) (lf 990882084149297172) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3244301)) (node (node (lf 14563942537) (lf 105561438289960) (lf 14563942537) (lf 14563942537)) (node (lf 103916399583387) (lf 1044940128319766570) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 8560090981101837107236) (lf 6778560549) (lf 6778560549)) (lf 3539321)) (node (node (lf 12953329821) (lf 9150449847353957941294) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 990907379560972370) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 7231970447087142141994) (lf 16040714415) (lf 16040714415)) (lf 13086916652))) (node (node (node (lf 1409359877) (lf 98965710864436) (lf 1409359877) (lf 1409359877)) (node (lf 16040452239) (lf 882810539452432392) (lf 16040452239) (lf 16040452239)) (node (lf 48933972369477) (lf 8117459179931387346952) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445854496202495295672) (lf 9003002018643323879512) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 9731956875) (lf 112160656031772) (lf 9731956875) (lf 9731956875)) (node (lf 1098979476296319140) (lf 1004403882979688484) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 846777889042399252) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 14698127515) (lf 810743593928343596) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 1099000916571226162) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 7748515306650433257508) (lf 16577798375) (lf 16577798375)) (lf 107214598701110)) (node (node (lf 88255274414891845003001860) (lf 131953475616820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173319) (lf 1099005867393450088) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577880275) (lf 8117414167024857743410) (lf 16577880275) (lf 16577880275)) (lf 819754099167117364))) (node (node (node (lf 2617319431) (lf 119860593033306) (lf 2617319431) (lf 2617319431)) (node (lf 63225878470707) (lf 860280996711710732) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995510293) (lf 6272640659568023879692) (lf 51132995510293) (lf 51132995510293)) (lf 1056887)) (node (node (lf 10805715081) (lf 13824786472) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 1098983323445657636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 1098987168514752532) (lf 1827031) (lf 1827031)) (lf 3506497)) (node (node (lf 121508719730843) (lf 100061195714604) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 1004413780195098684) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117024664621465828) (lf 8560054953404329705510) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 131952335355932)) (node (node (lf 88859811120682653817520134) (lf 864793391358541882) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 860229) (lf 990866690986377224) (lf 860229) (lf 860229)) (node (lf 136355885498548) (lf 9002893914660080746552) (lf 136355885498548) (lf 136355885498548)) (lf 113262583898176))) (node (node (node (lf 9731907717) (lf 85767544438812) (lf 9731907717) (lf 9731907717)) (node (lf 31339638579237) (lf 105014366601236) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571222) (lf 8117414146134136815628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1958079)) (node (node (lf 83418980840616371454885892) (lf 98961684070440) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136901614297269) (lf 1004421475300212774) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 7748380198661611896868) (lf 1925351) (lf 1925351)) (lf 3408225)) (node (node (lf 1826977) (lf 13691224108) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 1004423676336767044) (lf 1564855) (lf 1564855)) (node (lf 16175161549) (lf 9002857875967457067046) (lf 16175161549) (lf 16175161549)) (lf 10939760680)) (node (node (lf 57728185999369) (lf 13691224148) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416439435) (lf 7231871349203642138632) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577650871) (lf 9002893916859104002108) (lf 16577650871) (lf 16577650871)) (lf 131955758227542)))) (node (node (node (node (lf 1597573) (lf 9664364584) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 122604673466376) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998050958) (lf 7305757404690416893960) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641238745) (lf 8560280149878373056580) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86321394720907) (lf 9150395794262824747036) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973740197) (lf 120959097602068) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139083) (lf 828753594659684372) (lf 138003542139083) (lf 138003542139083)) (lf 3178773)) (node (node (lf 118757994446984) (lf 13691224104) (lf 118757994446984) (lf 118757994446984)) (node (lf 138001260109995) (lf 860290894866645042) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241445) (lf 7305739405685070168100) (lf 15638241445) (lf 15638241445)) (lf 3416479)) (node (node (lf 319523) (lf 819754093865517108) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1099000918718709842) (lf 1663171) (lf 1663171)) (node (lf 16175194345) (lf 7305793452179133595690) (lf 16175194345) (lf 16175194345)) (lf 136352529055788))) (node (node (node (lf 4630618117) (lf 113261912653878) (lf 4630618117) (lf 4630618117)) (node (lf 16174817455) (lf 945860934235734024) (lf 16174817455) (lf 16174817455)) (node (lf 64327672045651) (lf 8560280116893024223240) (lf 64327672045651) (lf 64327672045651)) (lf 8255135803)) (node (node (lf 11745222795) (lf 1116978477548601372) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 1004410480049553444) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 972878680487821332) (lf 68725718605909) (lf 68725718605909)) (lf 3506477)) (node (node (lf 14698111115) (lf 95663149137964) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 1004410481391730744) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911015) (lf 8560181053094384680996) (lf 16040911015) (lf 16040911015)) (lf 13087408212)) (node (node (lf 125355399856260) (lf 1116991671956865076) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035945575395639430) (lf 6272523563778688778248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16309182643) (lf 9002902918560800620594) (lf 16309182643) (lf 16309182643)) (lf 837769597188259894))) (node (node (node (lf 10134560903) (lf 119856431841364) (lf 10134560903) (lf 10134560903)) (node (lf 102816619602099) (lf 1004406080392364044) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 7969741114352389636108) (lf 48934106587207) (lf 48934106587207)) (lf 2105591)) (node (node (lf 5570207763) (lf 16106487848) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 1004400584578973734) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585337443753328672) (lf 1098993765584617492) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3260741)) (node (node (lf 121508719730829) (lf 112162668757036) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 1004423675799896124) (lf 106115557138589) (lf 106115557138589)) (node (lf 136355549880548) (lf 9002812839971183280166) (lf 136355549880548) (lf 136355549880548)) (lf 13086588968)) (node (node (lf 1035923583015338118) (lf 113262583251008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 860249) (lf 6272631650169745866760) (lf 860249) (lf 860249)) (node (lf 2023543) (lf 8560235107285029503032) (lf 2023543) (lf 2023543)) (lf 131954281570368))) (node (node (node (lf 5033271307) (lf 810733698323677212) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834773) (lf 105014769303572) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973401685) (lf 8560172032700990390284) (lf 5973401685) (lf 5973401685)) (lf 8658067521)) (node (node (lf 1237127) (lf 837769590141796392) (lf 1237127) (lf 1237127)) (node (lf 12953526453) (lf 1044957720237375526) (lf 12953526453) (lf 12953526453)) (node (lf 1990891) (lf 9002758795676143108132) (lf 1990891) (lf 1990891)) (lf 3162467)) (node (node (lf 1826971) (lf 8322187308) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601592) (lf 1099000917779185732) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131957100675276) (lf 8117450189224807006246) (lf 131957100675276) (lf 131957100675276)) (lf 98960543219756)) (node (node (lf 1400875) (lf 16107814996) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 8560036922513145774088) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528306077753) (lf 8560262131081817030716) (lf 66528306077753) (lf 66528306077753)) (lf 85771570970652)))) (node (node (node (node (lf 1597575) (lf 98965710602284) (lf 1597575) (lf 1597575)) (node (lf 1351112876580225036) (lf 1004393985495842824) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 50033618231379) (lf 9002857859474782650376) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303956185273) (lf 8560280150977884684358) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112709673787525) (lf 9150422815860589019164) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573477) (lf 134153237331988) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410684874907) (lf 1098969576328445972) (lf 120410684874907) (lf 120410684874907)) (lf 3326229)) (node (node (lf 118759605141640) (lf 13825441832) (lf 118759605141640) (lf 118759605141640)) (node (lf 9224227824150620029098) (lf 1004411580500721714) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547845) (lf 9002839860469435924516) (lf 16443547845) (lf 16443547845)) (lf 89620667826204)) (node (node (lf 1368227) (lf 864790090139303988) (lf 1368227) (lf 1368227)) (node (lf 125358017388738) (lf 1044957723592818776) (lf 125358017388738) (lf 125358017388738)) (node (lf 1990771) (lf 8560235099588448108586) (lf 1990771) (lf 1990771)) (lf 864786796906020910))) (node (node (node (lf 9463472261) (lf 113262583742528) (lf 9463472261) (lf 9463472261)) (node (lf 16107700398) (lf 1004423672310235144) (lf 16107700398) (lf 16107700398)) (node (lf 64327135158293) (lf 828739301008375820) (lf 64327135158293) (lf 64327135158293)) (lf 16846250171)) (node (node (lf 13892968591) (lf 1117024659453181980) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 945860936114782244) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 972880879511109652) (lf 6241820701) (lf 6241820701)) (lf 3506487)) (node (node (lf 33537050976269) (lf 113261777682476) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 1004421476508172344) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266164902) (lf 9002983975657512042532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89620667007004)) (node (node (lf 30239724216359) (lf 918839889314185270) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294601) (lf 7305541231908302716936) (lf 4765294601) (lf 4765294601)) (node (lf 66528305913909) (lf 7748479288848530505784) (lf 66528305913909) (lf 66528305913909)) (lf 1116992774085738550))) (node (node (node (lf 13355835527) (lf 136355549151352) (lf 13355835527) (lf 13355835527)) (node (lf 133603213598867) (lf 909832137485139980) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415315) (lf 7231889365801174908940) (lf 135804250415315) (lf 135804250415315)) (lf 2056439)) (node (node (lf 12013756563) (lf 819750793317302312) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 882810541465698342) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 1098999263142838292) (lf 942183) (lf 942183)) (lf 3244363)) (node (node (lf 8117414157133615939724) (lf 112163071459372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916332548252) (lf 1099000917242314812) (lf 103916332548252) (lf 103916332548252)) (node (lf 2056427) (lf 7969822193439333613606) (lf 2056427) (lf 2056427)) (lf 105564055535656)) (node (node (lf 22542605918217) (lf 131954280923200) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 7305649318299359805448) (lf 1663051) (lf 1663051)) (node (lf 16712130803) (lf 9002983986652628320312) (lf 16712130803) (lf 16712130803)) (lf 13826097347))) (node (node (node (lf 11476770955) (lf 85767544471580) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 122607894986772) (lf 64324987412501) (lf 64324987412501)) (node (lf 729173) (lf 8117540246923703418892) (lf 729173) (lf 729173)) (lf 17249018097)) (node (node (lf 14429642899) (lf 1116992771199516712) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780468) (lf 1004406082405629994) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990819) (lf 7969759141945038684196) (lf 1990819) (lf 1990819)) (lf 3178869)) (node (node (lf 1564815) (lf 136355548954668) (lf 1564815) (lf 1564815)) (node (lf 12953559225) (lf 1004423676470984774) (lf 12953559225) (lf 12953559225)) (node (lf 16175194347) (lf 8560235097389424853030) (lf 16175194347) (lf 16175194347)) (lf 107214597963820)) (node (node (lf 32438747488267) (lf 981902372551442516) (lf 32438747488267) (lf 32438747488267)) (node (lf 112713566560397) (lf 7231889363602151653384) (lf 112713566560397) (lf 112713566560397)) (node (lf 113643749955258445950812216) (lf 9003056046445689634876) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 85771571331100)))) (node (node (node (node (lf 1335443) (lf 13825605676) (lf 1335443) (lf 1335443)) (node (lf 11745452175) (lf 860288693024784392) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 8117450172732132589576) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445854497302812360888) (lf 8560280157574954451026) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 918813498284261508) (lf 9150449837458353291292) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460773) (lf 860280998322323492) (lf 134702859460773) (lf 134702859460773)) (node (lf 8191345281055680184474) (lf 882803388063301652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227941)) (node (node (lf 6107389979) (lf 8322187304) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 990896933328093234) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 8117414159328276348964) (lf 7047274567) (lf 7047274567)) (lf 10939924524)) (node (node (lf 29140078370853) (lf 1117004869854494772) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878448541828) (lf 1044957723861254236) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577896691) (lf 8117396152626348228658) (lf 16577896691) (lf 16577896691)) (lf 95663149309998))) (node (node (node (lf 13221601413) (lf 105562780958784) (lf 13221601413) (lf 13221601413)) (node (lf 16107700368) (lf 105012755857420) (lf 16107700368) (lf 16107700368)) (node (lf 64327403610181) (lf 7231862344203410636812) (lf 64327403610181) (lf 64327403610181)) (lf 14020102025499227619388)) (node (node (lf 9731956873) (lf 100059182366760) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 990896932388569124) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832845004) (lf 972885277557686292) (lf 14832845004) (lf 14832845004)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 98964368425004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 1099000916973879352) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121032745) (lf 6567806593440074252326) (lf 8121032745) (lf 8121032745)) (lf 864780749122306076)) (node (node (lf 30239724199943) (lf 1117004869988712502) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159879) (lf 828737101985120264) (lf 7047159879) (lf 7047159879)) (node (lf 136905641320629) (lf 7305793459875714990136) (lf 136905641320629) (lf 136905641320629)) (lf 102265520816186))) (node (node (node (lf 7305658333200028598407) (lf 819740897712603164) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061900174174208146) (lf 1004423672578670604) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116164807) (lf 6936804511016068513804) (lf 135804116164807) (lf 135804116164807)) (lf 2023663)) (node (node (lf 46732801187861) (lf 837768490630152232) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 909832139229970470) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925349) (lf 6789149506826970382372) (lf 1925349) (lf 1925349)) (lf 3490135)) (node (node (lf 1319067) (lf 981890277923356716) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 945863686705791044) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 7231970444888118886438) (lf 16040943787) (lf 16040943787)) (lf 119857706909736)) (node (node (lf 57727112241161) (lf 1116998269026631744) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509478091) (lf 9002749773083725561864) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880279) (lf 7305793462074738245692) (lf 16577880279) (lf 16577880279)) (lf 13826023548))) (node (node (node (lf 11476885643) (lf 1116978477548273692) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 122608700391444) (lf 31339638464533) (lf 31339638464533)) (node (lf 16644776150) (lf 846766893925957652) (lf 16644776150) (lf 16644776150)) (lf 3162371)) (node (node (lf 12416376969) (lf 113262583087144) (lf 12416376969) (lf 12416376969)) (node (lf 94905178124558541550600218) (lf 945860936517435434) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 6936777502612443775012) (lf 7047258181) (lf 7047258181)) (lf 3252619)) (node (node (lf 270365) (lf 7084360467899201519662) (lf 270365) (lf 270365)) (node (lf 17248559289) (lf 972888583004946506) (lf 17248559289) (lf 17248559289)) (node (lf 16040943823) (lf 9003056034351061729318) (lf 16040943823) (lf 16040943823)) (lf 105564055535660)) (node (node (lf 90068884532266470469812234) (lf 136355548954708) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121509793800333) (lf 9002812823478508863496) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905775554777) (lf 9002902928456405270596) (lf 136905775554777) (lf 136905775554777)) (lf 9664036904))))))
set_option maxRecDepth 524288 in
private def p25367 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1634180048cff1a04002435d8cfe001217ec35d05f90bfe1ae82fe87b70e1c1ed441b8712106a772c1991dc91b6e1c586da9c030604700439d87160e7275cc1971d710e7e1c5839e9d3f131c74f4eb183323ac20d5c1950355399633a8e649d33154c74c4e7b8b5e39ea738c38f1ce10ffe1c183fe9c8706547214e75871e39d21cdc38b07353bbe28686a684570da411541ad832a06b2209c4c9082508160cc82048413066410442078332081a24ec4c509390e5e1c5839687e30e3c1f843eb871e0faa1f4c38f07d11036264840c88171324205441189921042162c36705890b261b382c885970d9c165441d8722107218ec36506390c5e1b28316862b0d9418a41d1832e07420e6c1970399074e0cb81d28417066410542598336096212ec19b04b910961c88424883f0e4420f41cb832e072a1d7c38d075d11ae263846a88d3131c2344467898e119a163c367058d09860cd826084b7066c12d425f8336097a106c19904190ec61c683b0875b0e341d643a9871a0ea21d5c38d07550fb61c783ec87df0e3c1f744238722108a231c4c708c51196263846487030d8c1c048f78af623da252c4c50949128626284a0893f131424f44a3898a128a715c38f1c553b7e1c68ede9daf0bb476b4eed8a2a399a75bc3911d6d3a960cc8ea49d2f065474b4e49898e39220adc19b02b539561b38e549dd7092c74280e69dd312d44d446958dca1a5407246a98e061aa2773c6b70dbf1bb436f46b58e061ad271cce390495325e09281508363072c0e6800709ba06c249ec33d1279324e6498c969dcb087c03d82089dc73a4437d4ee18a6614ac30f46db8a261b6a76fc05d0a6a0ec276ec0b3015e008276dc00f09c606ba76cc4eb002e073a76bc3670bba03c41634e018cea133a6b5cd6b0852110c21f8cbc9ad735ac21b8433197d35ae664844b1c0110861c8842099273b5c649844b1ad53b5e21b843319213b5619d8ed3896e3b02768c1950a5638b400381d09c0710dc7014ecf889610dc7024ecd825e029c0bd4ecb8a12152a34dc6cb0d353b060c08ec0890b105c2424ec9831204321cec03b07393b1e263847e9d8b14ac2a54c138af215dc27c42c386ce03c41614bc78dd21c063818700978305fc25b84ce977330545dd813717912ea65e08bb9027604f45d44bb9978e04dc5dc4bc197822ecc09c8c129d8708741034d798a363a2a6b9ccc51c1a10ac703495399ae384421a8e20884316bc210489792a6227c44b832310fd325e64b8d79086a35ca210c0db08413b0633a84cf1cd61732758c38f0aca13e24a9ceb112c20c944a9439f807e0e7a18cc36506313afe0af816902193af60b3817502193aee75a8eb980a2074275bc4c5098e107275ac5330a5e19a2125c19304953ace0c1810c9d630cbc19d89c49d5f0e442104ead8a2a06ba342c6e50d093aae0c481149d5303c41644ea7832e14ac0e6431b86ca0c6a752c5650106082a751c66b0b6a19022c2c5850b0213e2750c6570c9a189274fc0f308cd3a761b285a10b4a0c7274dc15f02d2043a74cc19100e207fa368c6e50da13a5e28d804103613a560678031051610dc7258e939c8a0392748c6e50d2906ae01e81aa9d1f14442e24e8d870604e41ff8e5f0da61a5e35f86969d1701040d74e8989ce13a431d49058a6a2412743c479099d0dce336835b03020cf41b943718cde0dc2742c6b10d1d3a0e1c684c9098e0ec230bc6050c2e19a2740c44301c939fe115807d016e0fb2358c7090d6139f60c48117815a0322089c11302c2045a73dc0db08490ace1af82b29ccb0d6c7324e7982ca05dc0644e778316029607981148143028400480a4839f065c0e74e7580f20fb2482c197120939ce08e8486881f132405b840e9ce301e41f74e6f8a1239b62ac856e9cd71b1c375c6ed0dd539a62878e67807a06ba732c18106e9398e1b286370aee19a2730c4c506ca18e4334415b8b5e036c12e415982b2057c0ad4e5f84ee112c06680e68c4f14040d346238c4e193c3114e518a2639446e14e5d806e030c04f4e5b8306044272cc30702f5395e0a480c1013939562f380fd058d39461e38e509ca70f1c6ea4e518a123752727c011001201a200ec01d00120e721ffc5030066112c1ca439f87fe0e7a726c437019e039a725c505051606a2724c5e701fa119a723c0e71c8b1a84349c6f50d250e6e01f839a9c87143c0d64e4180ee027271fc6030c2a19a271ec38f0aca020c1f64e3b80ee08741044e398d621c2437b440f8b0e103a71bc4c90b0e104a1ccc38b073138d607882e5021938ce264840e8dab1c2436a4e3187160e7a355c7090d5538be079817a8db70ff41cf46d78dae1bfc36d4e2d8a1e06ba353c38b073915d60ca81aa835f06540d745718e121a9a0d9c195036503e62ba84df0ae103d607c80f5004126ee07780ed0041241602e81d091ef13141ee840e8e171ae4389870a8b9b0d6c1b945c78b9a13842e348f191e20b7416782db11ed23c647889bb05a22412478c2d305be23c2715c123024e0fba6d1c3cf1bc906960c681a484cb09947158e2d1a46099c6d442659b4609f413282791a1138b6135828119fd38ae7158da39b4609c41438cfc9b47345c1368da29c57342c6cd82751b7930ce02a805902f500967158e2d004a00a46194e2d9c562ef40168ba89c57009c01580311755) (q (ReplayFast.packedGroup 6 0x2b2a474cf431ee22b3474b8ad708a62bc45358ee70066112c474859b1eef092c34a86b29ee30d941b3825b04b213847b6c00b036523a67b5827715991b76236810e88a73ddc7b88a9b0dba114c5728a6b1efe23a428085051ed93dfe220842b08862b5c5708af10a2e3dce2d185ca91d329ac7738f71153600c47b980e50d261a840d488e91ee22a6c1b2836906c608d40618a43042a0d4c56a4ee786ca0d9c06580cd04b22b32474c45315ca0f4450a44538dba0b347b88a9b1eee3dcc236861b021611f45768a1503ca0f0c47485d501d63d6477384528dbb3ddc0b9865502ca198c36e861f1efe2b5c7bd810c9eff0d8c7b98ad10dba3df4578844b14d53df647382d5132d3dee286839c8dbb3dcc1b18ad11ee22a6c7bb817302ca29ac086811108da183c23e8aed03c6238447488e70baa03ac7bd86dd1e662b5a36ec447086a1b747004f7b80ce200a7b8cf7702e605947bd8519036600e4086817302ca3dc27bdce9715ae3ddc32a86631ef63df4576861d02160f3450a4f7d82e6059430d850f1df6043a7bdcf7702e619540b286630c3e143c0d98f79807204327bbcf7306ce0d8c41582f715a20b5c16c88e09ee73dac5668f7715363dcc578827714d53dde7b58acd1eeb09cc5354f739ed62b340b9816506ce0d8c28c8a6b036609a401c8ad105ee3dc6309810e9edf00e428c81b29ed70d941b38f6a9edb2bb43088af09ed7096c12c84e10b4a002c53581b315e20a2c54d4f6986ce0da47b3c051039516a62d685a88beb18b432145d18062068a23ac5d108ea17d27b2c35d0d1e03927b1c0f3021d055e04c818502ad3d86098863909413d7e05380a900413d7609181211eb7019c032802085fb046c31682fc9eb3175407582b49e730d1c0f88f38828312e40a04c398b620aa2504c4b9123d094607a802104a20b1a09ec13b027a30e243dc87b12ea12b4440487b895612e443d4a0588f611c450284ab14113d5e07e846a81ab036406a817a9eab0bbc0864f53824a0d340a84f5186ca04940bd4f4b824a0c6a78fc2090afe3d2a783c587016e104277fc12301623c1a159c0eb05651aee19181f11e3d18be0c081f1064618bc08f8eff05fe1aec3614f4f80ee3c862ad82089d03060477f454f894604c4791831a8a9b153426e854e9caf00dc04e49ad935a04ac12c49ad82b626b412d49af8ac6082a4d6c5ad094126ae07e8468935303cc23449a587220e3c24f45b9824a0552159c5d50565128e1f1812f0945037e2dc80df19ad267e095817a9333128c0b58e32927b3c840a0488f82d6128a356c0050d5920ae4d6888f127a20aa447c9af133e20ac4d280ad135a15ec71983d7111e395c4d482331332060477f86c70d7e061404c88f702ae3a044d581191e1124f649e89ae9caf395c4cf4f4d807e1b6a72bc9af1cae20ac4d6893d846624f44cc4e57911e26bc33684bd135618ac2538e571332060473f4e959be232dc2258de09c773a54267488f935e267c447882b1cae26640be8f130d8e1afc25c89ad1c7626921ccc03b07313d2e2b28e329e9314c41d74e3b815a38ea7a3c40301413d1607881109e8714640d64f23841208142b28f228dc31b843734f418b9a050434c86c69e7f03cc2354f3782363cda79ec1210246008279bc3331e6d3cee2ef86688b5316a43344e819352129c2558e8102ad3c4e19f8f129e73046c79bc62d05fd3cd62ad82069e67145c3534e2f898e38ba798c66f1cfd3cbe01f83989e5b1a943694f2b82e20432794c63909493c9e07882c684af18cc094825706393c960ad831c9e4704c42514f218d361c4278fc11f0c5e0bfa78ec16302e2043a78dc52b1e3301440e74f1782e2044273fc5cd1cfe1b0a78ac513072d3c4e33785cc9e23049c2514f0f8a6a0eba786c1531e1705ac0644f098c56121a783c3e101093c161ee840e9e070f74780c1310c72128a77fc6750b993bf620782389df700e40d94ef9815a23da774c07901453a1e01c8e86935326bc774831f1cae2664760847713513bde31586429deb013c0344ef38a2a06b2242c11d0c56121272bce5710553bc65da83c717753b361bb83589d870f3c1e881ec9d7714ac75c4ea98a52152a36ec6e90dba114274ac6f10dcd3a3604c81529c7715ec47b8e3b1c653a1e28781b29d03049c4d54e7f8de2190a739c07b010638ca027c04d009e05ea72fc0050d01395e11989ac9c9715ec2084e3b93560f5c3158e729ae700e42ba47158cda12e4267471381b616bc12f470f86ce3aa2386c1971d751c261c78e7e8e0735ac6b946ff804e3a0237cc6711d0d1bd62628ecc86e3065c761435b86b60dc2379c18d1d291bb60198e8c8dcb00c47254627831a189a371c0371cad1b2e0198e5e86eb066471d4249832609220d1c18d03450d7e1ad837483f706440fd41ff832207fa0fec19103f90ad61af82b4838f063c0e341c5831e07121ecc38707b1069e0c681a6835306340d4424d832609321b7c35b06dd0db61ad836c872b0e0c1ca441987121062364c6cb0d911a6637686988d7f1bb437146a58d7e1a92346c6bf0d19001637280048d171b9434546dd8e061b72378c70f0e191b8638786e08d771c3c35d46b98e261ae2377c6f50df11a1e37f868689b71c2426d435d8e120d7236cc7090db1192e38a864a89b71bbc26d46838de6136a340c6f109b5) (ReplayFast.packedGroup 6 0x28ea50fc3c9143d24667ea80351f32246459c8b331fa62cf428585a5078a2cd47ebc60f0b8524667cc8fcf006a05cc331810b08ce24645cc8b851fa70a2c7e981a69233110423889189fab030c1e48a0c9fa328e47c88a609f9f0d941b385a50522096a51cc45303ae0da41b180c3046e164c51c4fcd9f3209042298a5116be29f40188fcd0d963f447e981a703ae3f3a7e9c437019e3a4a7e8c2411f9a00c42298af116da0a4459681d5034e1a8c34280631f9f030c5134063808e018a7e6c2631f970a2c5784fc986d20d8c2c9823a83f307040fc84da9f8b1384277857295db0d941b48aec94770f2451d4fb78bde16ea5bcc17302ca01840864ae5886a0e52521c3c7148528561fd8a14948729441e98a27138b0da41b189c488a73edc22984011f9528ae528821115f1114e5218453159a28ac0308fc51f9128ae5218453159a28ac57284529487114c7b48a431472290c2298acd077a2de27e5c4531ed239e43654fc9944e0f0c5ac4fc7800e1a9a7e2ca4308a62b341e683b716f13f0e06780e49f83183c2a24b8d819e0d941b38f9904c216945c64fbd819a033c5508f99156d2b86036806f15f22b845ae4fbb800e06ba7dccfb90a0213fc5564fb996d2141c5614fb788a60d9c1b481cd1f53137427385729f4314442e184ef0ad53e3626e84e70add270616a89c09ceb156473a4f7f8a22170a753c5ef10553a2e30985c6972b0d941b383690396004c13084e903992bc61b2836716da3e345894a2b876a0f345154aed80ee0832574c06d01152b967b48a2694573da45154ae186ca0da42b280830419290e521845295bf001c7184adb9d22039a1ecc55307b12b5e1ae869d034d2b5627e827715a9189e06682730c4d2b562cd8fae95a300143514acd86ce0da454dc53500ba074a535ca6b15362e642f78b94953717cc2f88ba494d72cd459c85ed1679290e1b383691d4d28562ac8e7088a7114c53546cb86d20d8c11a445395a2114c578844b15ae144c568845315e2112c56b839715a2114c578844b15ae11241fe8ae888a72b4456686cb153600c4229826302e605945218ae9088e2b5c28b839d142a1a8c74880e102762b5414d810c948714445214acb80a60eba521cae514861a7436a8ad106ca0da47bf8ad7086a2b842d18fa115da0ed456d8455083a3abc24084890032004c56f83af09ce083456580710aa60f6a572cad115ca110456b85171efd2b4656686cb153600c4229826315a22ba47498a4394861b2c54d8031031a114c13181a90dca13ec2838af115ae28541fe8f9494871b2c54d836506c63a2c7c98ad5159608445218fa3829e0d52568c6cb153600c40c6845304c60da41b18ad115e214147d186e5034e3e4c5658211046a08dc521859301863ea45764fa38d962a6c566803108a6098c7d186a295a32b343658a9b0062114c1318fb91f6e2b5c7498a15942a1b2c54d803108a6098c7dd850115da3ef42e881e115a218447dfc5930a993ef63658a9b0a022bb47c98acb0422290c200859301f13eee3658a9b08a6098c7dd4fb79f7228543658a9b0062114c13185071f6e1a8c7ddc1a9034e3a2c0f08ad505362b427dcc6cb153600c4229826306d20d8c4748ad70a0e3edc35181a91f262b2c10882350186290a7dbc6cb15362b34018845304c63e8e7488fa301cd3ed60a78fb386ca0d8c1aa4fb1891212fa7d7c5ed088616ea7d6c13506a90e7e28b839e9f570ccc4a64fa983ca28527d3c4011c613e960b9816502193e8e09a836506c604ec1aa8ad49f43142c220843515ca2b847cfc60f0b46170a566c0cf019a2b847cc8acc9f3b00c40724f9b8a1a0e5a7ccc36506ce3e5e06d85af04c13e5601d8e309f230da41b18f798b2608da745c6cb1536083c7ca46cb9dda1b2a722c519035d27160618234930f0d941b48e448d971b2c568845306ca1954331836906c63e6414f8af11f363a2c7bc8aed0c3e17bc4e2898703e22b2c103820509be00240d74f798d9605cc0b28f791c593a2e52184531f3229ac015829f15e20a4c56686cb15a2098c7c88e8b15d93e4652184531f3229ac015829f15e20a4c56686cb15a2098c27e8f9108963e5a7cdc4531f320a7c57886cb15a20d9c7cd8f9f1f3a2bb42f7894905aa23427cecf991f363e7c521845314d600ac14f8af105262b343658ad104c63a2e2878f9d1d163e427cfc6cb15a20d9c1b1896112860b644614f9b9486114c7cc8a6b00560a4c566829f15e21b2c568826306c63e6c7ce8f911f1e230a7cec453053e2bc42818f969f37114c14f86cb0caa198c30f850f15e229ac745c44b1d162b5a7ccca4315aa3e643658ad102ca05b41b3836314d6054409b887110ea0b5442d4f9984263e52365c45305320a741478ad515e22b345358eed14861b2c7cbcd7915ad1b2e09b859b019a114c13186cb0d1e1ac412682fb1f2b2b2c7c9c36506d23cd27c8c59b019a3ddc16b8ee29f1f166c0668f7705b23b8e0728ee30b753e362d2825a9f170c944ca469f8d0e1a7a7c4c151026e3e1e4458889064e22427c2c36506c60d4a7c1c5ed1055391603b82048c4f039472286269f03144c7bfc3fd072d3dd60188f6b81ca39140d34ee78a520eba474c5170739114e4748acd1ed6114a4bdc1a90b761bbc35048e991d22a6c7ba845386ce0da4229897b06ca262c49881f11e6a))) (q (ReplayFast.packedGroup 6 0xe0c229818f06ca0da42cd81c10dca069c0fd81bb037a06dc4c281f303ea397a4bec897152e166c1e38a9303f625f454283fb0b2639ba341c1f70d0525f6283803508a6154c1ca8507006a0e0c0c786cd0da6136c35281bd034d225e13a8273152d07e61b2836303f229c444b826306a5225e229836506d207ec1578a750536264c4c0869583e224e20fcc507006a0d941b181f904e603344da46838a0e00d41c1818f036e06fc56b41fb86ca0d9c1b489b3130607c44a341f98a0e00d4229836506c60d4c131829b1616075455081a683830334749406b8832018c0358b41149a00d42838b0f14f209cc51c869d0706261c57a81c103f210d42258b4914822d520fcc453031e0d941b38369131e264c4c0824703f1070653c80350a0e2c3c066827314721a8c1e48a23054207040858b4c8383110434a406b8832018c0b2816d03f629445248a3f02a200d4283826d019a225c0d4869d0d461a943588e9103820a84154806b049a165c7bf86130c22296c1e58a6080d7033403580e7086a110452c8aed14b501ae17d8a47019a0e0c1b3836906c60ccc19289bd1312091c229818f06ca0da403541c1819a0e0c269897d0d060bec0e08a468d07114c1b28ada8383114c0c7836506d20d8c123832512fe01ae0e081bf0d060d742a8806b041925f606680e0912f083c356cf93148d07ee20c806303f61ab40318b1304da114c1b2836706d2261c4be8af88d5b29f458982a9019a00c4229818f06ca0d9c1b4898715f2083c17d8b090ef625044958b5d037e01c43568e9883f700d4283889704c60a841548a390d461b440fd8a71072a10d42208b1915da2c6a226c511089907ee01a850704c628e434e86ab157e07ec592820f13152c964c582fb1d322a14584c51107f62bfe2ac857283f700d4283826314721a7435886ab019a2bfc10782fb0492093426c81fb08a606dc1b288c095ff261c220843515fe2c04576c5110b46184c2e14a3988a60da41b18a38957f098c283803508a60da41b18aa11473069c0ec8a3904692a8635186d10729225e1b28897154229c4136899305f6262a550c36506c60a144c98997064624e244bc89715412ade30982f6954329c42258b25086a290458c4a678a22172a44bc897131610d42258a66953f0c9c49a4a67930e2c2457f8a418a223dca4c5c98714dd225e136845306ca0d9c1b4897c8e0f1b24383441980c62a845568a410832225c55b8a67155209bc229836506ce0da44c38a9f12fb0bec4be8abf13152b6e1b4897d157f06dc46f4ab794ce098c5548aa515420aa455f813505e600cc06689870a222a7c2e182fb0b2e168c1268ab70d6610d456d4abf957e2aa2449c893036e218255fc45306ca0d9c1b48987153e0bec55f8ac7928224ac0db88c0957f0d941b18abf11320cf444a4abf86ca0d8c19d8347138d284619f8954912f018c5568419154a2a847c28a41112e098c14d8a67158e03345084ab59d223eb40734a118a0600cc1b28363136b2bb41aa49b18b7a1a5437d489794220a6c533844b158d1066520841913620d941b18a67088e225a4d8caa108a60abc1b2836706c62aa44c38a9f05f626c44da833d128128461b2836314222afc0a783509423111c533488789be1b2e27785c289a70d941b38363131626341928886889b3f142e144199542114c1578a410832134c365844c8daf03340198f768d9709a4533444d930e2a7c1b28363089a0bec5548355026a299c06680331dd511361b28367136510665338aa1019a00cc1348ab501c9018e1b283671f32018c20c844d155a290455b86cb04c61b5c56385a514ce0984521843500160064599809d01860f245084b3394ce00cc576c13501ce2ad634986cf07291b5e0318f99089a29043658263155a1b5c533836506ce09840658ab7086628ee51d8ab18d9e0ffa51dc0330d26039236bca3b1f322adc2cc843309de2bb454f8fc508060fec55f8ab500e2154c241841b0dae0f6a51dcfbd14cd225e7d18abe8d970d941b3836304b616941a98ac714ce05940b68aa905123f142018abf02aa18f409d8890889b13ec2268eed14c913ee1b283670b4a0a5c12d444d9dda113452584d5851e3dc2226c36506c611341498352889b05940b68a4d02a20b342d883650caa198c1b18f9114c2187c2f788968833018c20c84fd0a062da45568e6914a110660318f9906ca0d9c27d84ff089a1694130825b052e032c55b841914cd11365638a651cd22e9220cc435006613fc26984d508a6063c1b283670b4a098412d801304c60a5c5618a41130e2a7c072868f0db2106420d844d0902285455a807106ba012c7738ab089f709045568af1052e2db2031cf990482114c0ce806309f63ee4283850514a22d7c5788b6d04c60a4414a85a5130e2cb45a08a7d15f207540188a43041e17443518e9101ca10ac7eb8b6080c7018c3654a2f8016287e00c809e9233004404f468589d213842a540639f9a018c7ea8a3e80c7114c48c81d51f9a00d47cc827f034e1a8c748868500c6287c51d8b33086a030c5174b339486114c01a81d504fe3daa521c0cb171928ee7cc844b01863f0c5174a1f88a600d40ea827f034e1a8c7488f9914b2033c21a80e492333f3401a8a431f323f4448c8a59147e292c7e98fcf14c9246601a8f991faa246450f8a3b1fa60f245174a3b9f9e) (q (ReplayFast.packedGroup 6 0x19d41af8e6b1c01297626384c90a42147c5368edf1505295e0018a4587762a0c04483d3141d27ee26384c90a42147c4fbcad91dbe2d6a4f6c4c709922b9c76f8b7493c3131c2648af31dbe2df24deca3701122dda367c5130d4d1a465758edf16ed1a362ad856c8d17279425589e68d1312d442a4483896e12e44fe406b8a0e01aa074c03f0a263e9a046c0531d05022626384c91325000e0018a63098e13140448b8b083e3adc5208a95002613a45d38e8316f602345cf80e908020ecc5b540e9889213244f040898006298c0468089173d02362628403097d02264de8b83090602242188a948113131426489ec8007000c0448b9f137a2e0c5208b8b152a021c0b3816f098a04e40a98483086222aa044c4c501122dac1fe84be81132a544fb808904c6171c53384e90b4616945c58b2313f609a43098b3a81132a5401589bd170601bc26284c1148a04d407486910d0e0222001c003011a2e7a1edc61f1d8d02365d38a9500560f6c5c5808d0d261b3c1ff8b6b01c70ff44d9408d819e023401584c501c604d426043db811a131c26283911cf6107c591800b019609dc36d80e516d61a4c558408d898e1314225843716d62e2c36d800b083d000e5d389bd170601bc52e83db152a04e4224808d0d121a3434586930da61a8c071800314ad29760158a9487b70f6c5d34a5989d209721edc4a7010e26f45c184c702ce05bc2628a9502a604e42248a5916d60e2c6bc8ac50a0a08541458b5307b603a45c586931cf61a8459181a7125e3e3c17c8b3b06ee0d5252cc44902721bb41ff8b230da6292434b8b8b019e038a52bc02b02720ffc22480e90dca2dac1318e97158929561ca8f2d00d527ee26384c9172e0ea44fd4a53898a22c425689fc948f131426480830aca0fc24dec9bd07ea2dac1d98a4716f5292e008809c87d7131426483eb07d2002426f8e309493131c2628a3e948f131c26284c907520eac273801107e1281e2d285ca93f7113c5bd49f7940e2e7c4fb89fa940f27ac4d983fd16d6291454a49eb898e13244f549f7898e131425584b513ed27ee26384c513f612a45034a45889610d45d38b8b1483168c75b4a3f872239ea51cc2ad0495287e28a8a1b853206b2506c0391d59271652a8edf148926f626284c9136b15641f449b3898a12fa4c9c053075519163368644931722c44c4c4ab1155261631c813106352606337862b1cfd25fe02e8f0e8df312d42d986f9178e17da4a2c6770c4924be066859b04ee0394742824c912f057c78546d989fa3eba20dc2f904150f6e03780cf0272120c073868f0daa1b641ed84d908351ab62ad86ac8f3f14a41d64419842a1062379c287042a06a2356c30104151a5614481371c991a0e31e88b08c4f084437945978ab615ca2b8c55b0add120610e8f2088330a1409b8e47035109262ac83ec848f15941f741fb843a073a0fcc109020605ea0fac4bf024e130a0f9c4bf0986049c25241c7856e07420e2c2b704b907060798464837b179c7ab406b806a06a2022c0d104da09340f981a880031064031836506c601ac0008b1314a229f40188273019a07045b081bd038a07d45b680450d3a069c7dc860f0b263f241aa80991f410116229817706d20d8c2b886b10496135c2cb859d038e2d7c02280470096289c5ac80370186115411d841d1d5e0eac47b8a1e83eb14142cd81a7049607ce358869c838b114c0ea81d7165a042c51341bd883206f45b080631626114c1578b2d14a20d941b181c516da11240fc41c586ce0d8c14d8ab6837b018c58980cd04e6294422981fb055e2cb431380631626114c52881fb055e2cb44c38af9019a09cc1b283691302261414d824703790706528898715f2018c5898a7d019a09cc1b481c5049207040fd862713020a6c0decb6d0a0a0da43cf8365130a00c4229892f090207d40f981bc8c4f07ec4c38af908a60d940db848116da0a6c34a8992890300c42828897034d07ee4c381fb15f1092653e836506c609220e2ca7d06ca0d8c0e28249887a07e67d18b64838b166c5b6836506ce070414d898f048e264a0e0c46d02e60594088400180d610640318001147e018c52481c10d5906f60c781bb037a397a0e0c0cd04e607140fc824914960a6c0e08a648493114c15781fa83f3114c1b2836706d2263c4c986831301071606682730a0e00d421a84470882112c52c8a5d14b629942d181c5149607de14d8e8a838b114c15781d5034e1a742b886b10daa092c12484d909ae07140e381f70096294c22a841d090212241ed8a5680030d941b181f9000229c42238fa3163d00060fc8627000225142238445085a10e45498a97150e25fc545494583f2189c0008945086a11042258fb517422e745c38b9112ff142c7cf400192fe00044a2cfb5151d0006229852103b2141c01a817706ce0da41b18445085a10e454b8a871516168c4c48a75055e099c0d3869d0ae21ac40e281c716f20004022804b141a092454080c303e211541d5823b083a23dc4a249898536260e3098e8e92ff114c0ec8507006a09cc06681a70d463a447d9813501c125f60be8f408c4f261c1b2836314de111c7d18b0283f307e41e38626912f0d941b18ab50d45189e4c38f91160d07e60fc89c50792286a0fcc1f9006a114c4be889703b2189a44bc1f912fa225c0e08f91174907060668507006a) (ReplayFast.packedGroup 6 0x5ea55bcab7194209b46424ab7850a09bc6814ab5830a02a40bd4a97888a112c66a4a95952e2ad454a83bb18412ad655a8a9787922a5a55aca9518312ac61de8d2e95430ecc1e38e18953b2a746d9828b19452a7613a827319b12a5e1e983bd1bf92a561e383b318512a4e1e683b71ae92a1622981d903aa2ce2536c4c9015a05ea532c4ad099d29762bf84f894ab16942e14491810212441f74a39806a29524cfc07704151bd60c486f51eb613144cf4a17830a026408b49fb830e0e024fbc9bb021927b61798110827f05fc09f424b8b36092a4f0c28b04ee2a8a4e2c29104b9263e17481109307146414f81ac8dfb144434646ef8a223a3c277856c8dbb1b74551828516211b76139826f155510961bb84248b77087410245219efa263a28fc0cd0b3638e456a43eb877600a2068c51901a106be00586da81cb0fd41f5408d82a21302014c029035e023450b8ead00820f3407244d7800e3ab20d7c4c709922992014c5390052295a072c4c7099227da014c4c7099200a40728a9d086e10d421889e1035e3b7c56c851709a33f1c1d541af96b6038c5bb40e5898e1314520841f1d6e2784005801309d211242258e8316ee1b6c5ad4029835e023450b802903ca14040728f6a835f033c06681af153a16bc26840e581ca27b4131828b04fe09cc4f08a9309a216944c14425856e0bda072c08d01c3059c0ba86dc811b022456e80510a3e0384072808d083713a426e85ca81c302240728add01c22d1420d8ab300a2023427384dd02ea198414d829515260b1c0f181cb043a2bf4108856d04621ffa20dc29f1edd0386044808d09ba106c4e280e101a22aca070c08d09d214e428080e08837022456e83db80a207f2070ca57035e0382156c4dd038f139c2b640e1850a00c410a813703521a8c74880e0835f131c26280cb019e109454e40e5811a13ac4f081af011203920d7c4c7098a16642cd8a9d1cf61342072c53914ae039455989e109fa194c330853900620a2c0d78a930c3e17bc0f1882b034e0a9c3508a490dde106c54e41af95ba01444f080e51566071c358828b055a072c27e808d09ce1374013821d15fa0f6c5ad810b13da3ebc37e86a5035e08444e284010ae50f6e018818d0706112c26d855316e22a144e28211072a3cb437241c789fa1a7437b8a4500620a2c7d781a713da078c0858a92835f063429c86e514ad039604684dd01a300e40d7408d8a72023406884d11492071c54e8a9301ca2acc52b8abf13c20a0c2f783db1af22d6a1edc599019e13fc01984351dc503960468add0a72039426b8a5681cb14e452b808d01ca0f1c5ad40e581a213445248a9d038e2a4c01881e30a02069c3518e9101ca27b429c83da81cb033c21580e4883710dc2dd40d1811a2b7402881750cc2090406882c703a1064e358819309b609342a8841a81a3023456e8eb91e3229140688ab30a76278413b82410a4114ee14e8f6e8a43042c1728ed713da3dbc41585ed13c10346522850104e6086456e8051043a2bf4068851f938a07f601b80c300d10346018821100da06a434e86ab0d6207f426c82ac804f14e428e85210a3e034450b808d004e295a0e3c08d14b9009e290851f01a2285c01382630a3a2b7426b8a6d1df63dbc27089e1050609dc54981c709a1135e139827f09a228e454941c795ba0adc12e8013038d03461ea80d089a3131c2648ab081a3147c29089ed01a20f344fd40d1804e098c28f852101a22a4c522827f1d2e29b2068c53914ae1474516802704c6147c29084d113c2184c28b85c90b4a2c5c137827301a11346013851f05120a2c068cab714d9009e28f85210a7214ec06889ed0216285c52b851f0a422a5c4f0851d145a2b7429d84d109ae131c2628027154229b455a869d0d461ac474882ad158a2a7454a841e958b033c21b80e4956f2d1414c8e9695430f1c5504ab583ca069a54bc51f0a4203444f6853b0c263b1a54ac01303a10ab615682b7162e033412540d18a3e148406889e108da2a5429d851d02ea059c08782e5152d297656e8a3980a2071a068c51f0a4203445208a9c81a328e455b8ab501a2148428f83d5142d034629d851f0a42135c28e853901122b7475c8051038e0ab474b8b1714da034412586b31d223e7452b4a39956a14ec28f852109a2135c28e829d052229b452e8031019e039434786930d621a840d381e5142e022456e8b1714723ae255bc3cb13f52ad628f8521156e2ad44f04ab78a72110c52b4ab58a3e148429c8a41153a10ac52b4ab1962e3b7c5674a9d898e13245718edf16e514ee75e8a9d1492147c0448b7314ba2ad455880cf0a422a4c26880e50d263a4435086fb156e278429d81a714da2afe28c82971df52ade26884d71f6d0f6e329866111d20f6a55ac51f0a4210d421b89fb11d22782558cab1006229b2558c53914ae00cc550cd7913f52a760ba8661058e147c290851d1d7a2a5e0448eb915b928b626384c90751285e26384c9145a3b7c50b4a958b62147c29086530cc214e430e8f8313d92a4e26384c916623b7c56949c5898e13244e24a8f83b2079450b4a6d898e13245364a8780ee0822542c4c5099201e41f84a81807e1a9a53ac3bf076a2d8a34dc03d1c89192e34d864a8a37146c1ce4a7181122aca537c55b041529b6290851f14cb2a7476f8ab294c716945334a618302)))) (q (q (ReplayFast.packedGroup 6 0xf1c6f54fe58a260e727f1c0510a5d125e040849702653f8661d821319b5315e10a820f188e076462e4c3f98ae30fa7efce23086a336262bc20f042a315a641c4330896320c0ec8ccc992332440ec8ecf1c2534ce6418d331915320e219844b19053f766fb8d6703b2348a6afcd5f1a3207646f24c91990232440ec8cc29f9b0b5c47a4e219fba3f340f281d71af92fae0b0810c975b2eec0ee8bac921b230c46882d7117d23ce48688fd05ae23ca5eccc2d17d607645ec49ff830205fc43143d98a7e27fa038c07107b133d6215843d1c41332e221843b0852332a61fccf5042630fa4a8c95b10ee0c944a84c47842a083c6234d8998ca34741088d88975f083c5d74fdd97da2f6c0ec8c2e9fb731140eb8c509faf3f5c5d58fd984262f3a7ebcfd504222f827eacbad03b22eea7e9cc4503be30ea7e6cd3903be33aa6e8cc9303ae3f326e3c9bb1d91140e2818d3c995b32a465984331959356e17082d912852f8e15582b705512f366ad8be317ba2f340ee8bd097c72f8c0f181d517dd2f8e5f18c0a9ab7356c0f381db03c233b26adcd5b19be077c68a4d5b83ca075c6ad4c2b991210d4698452f8a5e073a5f1c1d917c5306e60d844b086a374260dcdc7086e37025e2cc1b17862f142198bca9837306c22584351855306e6118437183534ce21a8d3297c32fe40ec8be08b7b16642de4fd19fa230545e981d917c93f467e88d2103be33827e8c1d703ca35927e6cc9303be34f47678c889a4f349c64084371a5914962928fc98a12152279fcf3f08fd3f1e7978a94924311ec4904fbd9d82230a7dbccc307922f227d3cfa703be079466d4fa799f6075c6a34bf79f4e2fdc1e38bf89f4f0f4c7d34fb59f6a30541e38c0c9f6b0f4c1e48de49f4316bc7d049e5895a27927d9c10d022603cc23f4dbf878e0eec6df47078ce61c1c1af4faf81aa107a051c00d0036028a7d6cccb086633027d3c3c91b251a7e108869e82c305840b880c88ccb19941304f378fe620fa042c16902e202144dd4833854e138413047078e0e17e23f9c7f30fea0ccc4194f259e4a3cda7d1c32b065a22823f9c327067e1fca6cdcca71b3609cc6854fa181b6108a7cfc3a500bd38ee6e58dd5076a370a716c4b91c751996333866501a638b27cec52d07613e462d2825c9f1f02b42064f838152017a612cf8307a60eec6124f83985a0ef470a4f7d8a5a0ea2190c321066e0ce444c43ed8aba0fb270bce17076e383a7aac07500e605ea72cc6670cca3d547498e589eef015c1d64f7386aa0a827b8c55f04110ace12182b2924311c44904f6f80fe05ea37cc17f0df13dae27b84229eb3001c00880a29eaf17bc7134f258e1617d2791cf611e463c927aac55f040d3d0601e8e409e5b06dc7ac4ef78a4a1522335c0150759094e172825286b705f419f835b0e0e3bda2c4c4e909de1622324c66b02fe1922789c5550ad93c3e0cb819b05892f1e5e385f88c930d1425c85b50c92133a785c5250a8929762c18a5c9def19ac2d985f69dd7119c23180fb07591e3e3c6878f09f13ba616b8b7084a7094c7934ee3851234da4b8c47b08e225c2323cd2f076e34aa2fec53f119d17e62fe86470bf13ade09381529d4702e40bd46e7896a259a324c6e90dce1c0437885f70c923a8a07bc46901ee118a749c07b041138ee71d85f49bff2a4c6b84aa19542384c1dd8dfe9d0b006400980b89d07093c72a4e6f81fa0b2a228c0eb08a13916175861e953b2a747228e6f1a7939fe66c83c7198939ee37886449cdf09dc1458d069cd70ecc6954e5f8cda12d42674e4b89720cfc58540f781ee108a723c1690595391654e8c88856b1ad415a4e3990e20cfc4a54d25879a0f0c6924e2d81ae05ea4fbc4e509c627da70cc1310252108a681c0fd0591328e01a81a6972f035c5cb4ae9867e0d6a34fc02d15d21a7c0d2493d823a24f477b4ca18c361532325c301054d05063258140985301640e84ba785ea15325c5c07517151c4e38982ca974b04c418e4ba180ba073a37cc5d30df12e7e098812706ad2e7602d845d075d2e5e181825e971b330c54b8cd89497001c5254b7b96f6252416789609717050c04e4b8780ea050c0514b83860e082a5bdc2d305ba250a585ce011cd62c2a5bcc01901392dc62e985fa8f3f014c3cf4b6b96d60ce4190895496d72534196896296cb01dc04f4b6192ce253c193895696bb034c12e4b59830a05425a9c05307592d26483834710c52d16469885b067e230a59ec01104112cee09080dc808b16740224ae580662b9220cc02d08311be633586f8828305fc0a04b3385ca3d122a7c6390a9d037e25d80de8e1b3da4386470986d21c22532c17f14c928e62838a38964b030c72b4b238a2215b258fc02f0729147e13b851e8d2b00ac34a44b183163d52242c4b1090906c60ca81b085fb0ccc17e4b1982fa3c4a372c18d0dc92c2e33a836e961300e47164b03815a392a577c3eb15dd2bf657e8b030f8a0c943a44b03864e0cfc39e4afd8f761f54199873e95e70eec1e38d2495db066c0cc8ae786a60d64571c12506392b7601f83f71dd12b6e2838447147126ae2f389aa8a4f149429386688523169414885c883f714ac0fd439b8a1a0e6a37cc4790df12b5e02d83aa95ab2b541e483bd1bf12b5661283b318392b4e0b4816102a52b3e25e8422958b14b41d64abf80ae) (q (ReplayFast.packedGroup 6 0x5941b48363048608d41c28b6903be236c46a88bb05320c8c5a043eb88a605dc0b2836706d20d8c46b839583be08d45b483859cd2406a1b8c45306ce0da459681a716260abc46b81fb88a6076c0ee8a2716122da20d3c45306ca0d9c7cb806309f62d7c5708b6d14fa0e24067843700560a0c0c981a5941a289a0c9c18f008e3d920c6c8a30972279a072ca0d0191012e0258ac1034e35e45b3408b898e1324833404b834e2d9c0748193009641dc264859312d1012e0fd8b67009603945c0404b811628dc0fd8b67009614144748ba28097297c037808b146e07ec5b3808916ee0e140168193031a06943518a9120e2001402583eb1ef6000a0fdc08b146e297c01681930a0e069435186d1072a198426481fb174629045c48435084e295c5c9879f0c1e3cfa0fdc44b1521022e0458b8103f603945b3408b81162e8c2828a5f06e241dc0eb8aeb0a5614740fd8b668a3b14342c9854886e301bc1c3851d005a064c0c681a50d3a0dc41ae408b8116147626384c9008e0124348408b94be14745c08a47160a01b45208b890712022a28eca5f070e01bc045c08b06e341c4548408b805a064c0c6867f0d0e022a0c9c193034e2d9a0fdc4c709920f341db800320ce2dda0c9c1930a2e07ec5408a5e83f7064c1088b050ab641e400183d311d228da0c9c193160a084452f907b034f131c26483b307922ddc4c98a3683272e8c8398505148e2e045a78a4520e200c4145819314be01bc2ad81fb16ce112c58f86cd0da61ac4352851d034e0dc4575907903b2000a0fdc55b051600c48388a4717020e1c8398505031a05d426386610992148c34e86f7034e29245758edf06e208742408b770602147400886b303f6072c0028003058e012436c9075146d148e5238b81070e1ac41ae851d06e22bac02580471379147617c8301049a2c820c9cba3148a0a2c8388b4f148e2e041c390730a0a01dc356855116421a3c3588193049a147429182f90b762baa347c28b0062141434e81a70d1e29241ba8aea8d1f141414580310d3a069c347855120e205d433084e709be2924575821d1e32073451b82c70dfe07945c980030c363b12524c1d903ae000c7bd8a368aa301dc1458031148e2e041c390730a0a063452483011712082c102855109ce0874575852309b61a3c34e8e4d034e04d40eb8b248a47131c264852307522dda356c077169e2d9c83e86ad164141f65228ba320e241cc1458a6f05f2093435986d107fd29162ad8a4520f2000a592cb25146d2d3e5a7821514be156c83c8003078e41ee0748b66a0f314242c9856ca0e3033c0669070a0ef000c0ec83eaa0eb042c5c950738b361664838cb2114922e22837c5131cd941b64db80b71a4941ae14d8110a0d30a5472a50678a520ea2095c12f025540e601b9038a0cb0bcc2e550638306043a830c4e50ae50d6e16b835aa0bf04c431c8318a0bb0bd40c58380a0b718fc38886c90b9941662948acaa0af0fe457f50558b464102829c4e509ee170a828c5110ae50e5e28b8396a09f142c2e1504d8b060e8c2085041871e1444820504b81861012095c12b004141261798112894b05ac20384a49baf375c27c504782d61292447c40b081a19644474f2982623ca2318c6310c6a13e2822c57b1c6516f6282842f0c7a0a1c2de4f0b815a10422a2cf0b0a8a14a42085043843a26da820c55909f140fe2c68668a07b0fec03c809ea07708cc1ac503980f2008281bc07300f238ca81ac5291596152c2ed8e9e9c630fd47184eab80ca3aaa80cc47d203139ce2bd8e731e4140ce1b385dd0cd1091e04182469a4b01748194d018a86150427c4c9f8bb6187a619cc3303a53206640828b04ea327a323cd011a4a191a819c535075934065ee8bd5076a2f5a234c5e308d126be18489ae9903320413b8d00a06316a412d497b8a0a25ea2d3c5ab0b4e19a2817c5df0cd216ac235502d8532390a385c70b05fd40ae2d0859f0cd140a614d90278c22171a59bc5190b952cd659b8b3502f540962ec85d709f1408e2ad899ea04319e4178901ca03f0bb4387501d869e27ea80dcb090191375e00d83ee9b3b36746eb82751a2140662ed84689dd70d347a540f789ba138477580f70846004c1d650178ab20fc280ac3a91efa404e2988668a0231b3c2024e23885a1114711500f832e08aa806c00d002a01a2805c4dd0d4d402602b83aaa00f03c408646cb8a221b2c2b6500589e2138c2b64fdf9fbe384a335c4ed0cd5400e034804d00a61042800c3af00ae38ca54fc933153e24fa7ffc05300d10fa62b083e89ffb155c2b6471381fa26ac72489b70e253fee1f58002838f14242c981c70a912e9e5d3823e9ff314a42a44dcd831a075c0238ad195a2068a6dfc8f31395340e4dd86f4974306247ae8150939736fc6e283b31b99094e2f08252937f179c68149b78a6a2e82479c8f3137e26dc4e549bf85aa0b844df470782fa1c1a4dbc2d9136d355e6ea8d1103b2355a292c58b0a493fde7fb81e303ba33a27fbcd3503aa35ea7fac671099d33ae0ee81e319d535666ae81d91a2d1fa66ac8dd903b2344a3f3c7e70fd2105c3f24de19bde0f1c6f04ff383b23f7a562c05315893fc607f817a9fdf1c0c6b58441084e333a7f6cd211fd731a41088d8c9ac337bc6b081d91a39275644e84ad13a93fa675284048db700ec36d4fe78766) (ReplayFast.packedGroup 6 0x3c9206dc24b01b639222b2c65f0ca2189227dcd350bde34da175c67905d5136e74a84db196a10fc65d44db8882110c6f3443b998a10ec66044d98a62176c1d844d38bb6119a20cc3fb1ce90e7e52a82a0872b34542f68d16870f202416b8804870b02b4822438381e6176c23e846685f30b644c6424d81e230a2125c5e71cdd06760ce8d2c841b18dc18e41ff8bfe11fa0e1c0830aca08220ddc5a7084506be17c8354835309d4143828b1939064e0c98273050a36a20c9ccbb04da32920b2c5dd203d04ee1278ed681cf12cc49e40cb8af60e9420840458cf2417201ac4df09de172a017c363005e2d3401a836506a500be017802d02ca05b418f8a8b008a039c06581370276296c1cf8b9081cf05541cf8150819700d406584d308a60da444181b710b9032e0228a8b050a09bc55d84fb163501c67c383211f462252022ca8b17320a240228a8b063e00d41b2816502da0d8c7c48a5a80c726544cd8323127d00d654580cb169a01c45c8803516363e645c2816502da04ec218815500c62aec27d86831731018e01a8b1b1f322e140388b910862032c5a6813b019e098c229817302ee05940b6803101ce1a4c74886a10df616f45cc8fcf166a075403185d0819705b401a8b1b1f3201c45c88165170a098c229817302ee0a4c14a828d15762e645458b350a0a10bc06781d51ee901c601a8b1b02e6059426d804500e22e6401a8b1b1f322e140b9816514b62a2c01586950d261a8434380cb157501c601a8b1b005e00b41b283670b4a06bc1304035806a2aec0178d79005900d620c8035169a018c229836506ce0da417d8ac680c7083c20c4035805e00b42898035070e2dfc1fa8afe806b011452d803515763e4c580821100da00bc016851315160334018826308a63734519803b00c60a6c5cc86e50a0a1a740e185531c622dfa031cabb08a605cc0bb816502da0d9c59a82af0375011601780e9005900d60b9816505320442017c453070600d47c98b01008a00bc0368a8b00e2098c0d48b1b019a07fc14f8b990896064c03141ff83522c6c5458045010e3e4c580836502ca05b41b48b4d02a204dc17d8395110906a6038803502e60594065c28f022101c65458045010e00d41c9816502da3e145a6815100e204dc58d84fb1f322e646b58289111901c67c28b4d1f262c0417d8a8b008a021c1b2816502da2d340a8838480c728345194045806a3bb452d403587260004022803504c63e1201acf9316022aec10880350c4e2e4201acabb1f262c041088507006a06a434e86d5049601c4288905716fd01161258abb00c62c6c01a8507169a083436c841904da08540d4869d0d621aac03682fb03fe011474c84d9170a2dfc12685a30912032c21146d997222aec0318b1b04da0854313cadb1515092e55d824b041910667c98b0084972e64125844b1515092e5cc8063163609d47c98b01042228e2106c3930001018e7cc8b8504962e641c9806306ca0d9c1b4841904b6096454584ef003208343138b0088333e645c2824b173210cc1c980630a0e05cc0b28a8b019e106426dcb4d051a0442125cf99170a0e4c031850706ca0d9c2d885a51516096c5218435052a10645a641c38d62063c2cd80cd09b60d740e1824a8da331c41d98c6c8d673fec81546ad898e3cea171c2e303a11a8e2d482608d23088c0e7468f88c20ec2181c30304c11a1e28286f28cff19bc08e84b312f916ee0e681cb09ce2cf22a8c20500f63dba175c2eb0bba18922a3c48b0839148e60d8cac8a3b3e840de45038cbe3f8c16444ff9bca0eec6ef44d589e64182213d01708090a8e82982a287d70fac4b38327129d0fae19e832313910dc606c8f6b1e7906760ce8c811b5a09cc662424589fe140a0fdc4e709be151a0dfc199201d06e64d589b7137d069e2ee82c6834b143475441a39e7a0542016c1a5155a0d9c0d381fb03720dc4570802d14fa06fc5898af10516068c49841bf88a60d9c13983eb1262063c1228243036e06fc3b78ad087d70d9c1b48927048624a21b8c1a5000107ee0d281fa837306940008263034a2ab41b48363005a06e40d48f791f7106e61b88b130372033453e41bb83aa22fa0dcc69d034a2ab40168ae106ce06ec3ba83691252114c0c7835d037222fa0ddc3711626069c0d28aad08a60da412282af165a0fac5a0829b14fa00045b6803115c21b9434e81bb0ed606dc3a641bb88a6063c1b4835d037e06ec45d43eb884e069a1b8ca7d06ce098c0d188bf034a2ab4229836906c60dc20d1c1a5155a114c1b4836303460dc60ec82370b262da20d1c36706ca3e5c5af8389034a2ab42298063005a2b84067818f06d2068c34e835d037e22ea0d3c1a5155a114c0c7836506ce0da41b88a7d000200c457081a712561dec0db81bf07d6098c0d1869d06ba03340678b131f2e2d7a1f5c1a50002069c53e8aad06ca24cc1398fca86e306941b28367128207ee00081a7834a2ab40438f93145506960d38b1308a60dc459682af034a0d941b381fb11de22fc0f883ea86e33bb40d38b1314fa0dc414c8b41034a05940b68a5102a204dc1ca842785f60fae7c98af8872b114c1b2836711250e16137813711110dc61b48363046a35cc0d58e78834f069c26a8b2c834b0dc40d284d5162506960d2845306ca05dc0b2836906c60e141ca88d8870b0fac1b8845302ee))) (q (q (ReplayFast.packedGroup 6 0x1ea419887ac865b1e8c19683430ef11e8e3c883290f891e86172819b032e0b0a3cec0f320311e6627284f30ad91e5e0cd819915c51d0e3cb874509521d0a3cbc4ad096e1f8a257c4af037f139427981bf0ad91df63bf87d506621eea0dfc1bf09ca13cc0068231201a19ac353907915291d460ca81970e7323bc7ea8baa837f02dc2c381be895f135439c877d095e1e84390c4bd0edd12be3d28721095e1e72390c7a50e421e5c3d187988e731e943a887210e720d541c787210f2e1e8c3d084b30f331e644c0477d8f321d4439087b30efa0e3c1aa47b381321eca3ccc72103021e5a3bec7a50f421c843cb87a3095626023b4c4ab1e611d463d287a30e421e5c74086c30de219d43a887390336066425c838d0efa18a418b47518f461da40ca84e509e6065c3d987a520f215b426a858d01321d447e880bf0fa21e6447b86f70f4212ac68f47d1832e1f0c62681d918d11f0e0cb81990422350c0ec8d8c8f671c8411a47a38ed21c843cb833d0f491e6e0cd81951bea347c13a8da68f2b13942798793846615b23c3c19b032a0d3c15047218f4608cc390438f82620e3a3bec7950e721e940be83250c5a3cc22c0c58104551dde17a82ef0b8d1dc6092835302b11d8e0bf84b91fe91d6e32b864f069222ec18c474f86962612398c67116e107ae44b806103d51cbe00780c317410fb62c383ec8e4f11544bf472386320c5438ec563150d1c660ef81e519d11c0e2ff860b0cd11b8636a870e8c8f197c328861c8c6f176429b456b9ad61c0c37087d089eb00ec034439195aa0f141c844f183be324a275c00f0c6618dc68044e384ea25ea267c3d10772309a1c8c3d1077230621c7c19b033218e418e41c1816e07021c6c4b90c850e2e05b82f5038302b411a41a990ce2404725891e834f14242b54017912e0542007d00509c60e4400b84f1001e06a438c838d1606069c0e0838b071e29843eb84a72096191a0d4c4cf0352005c27581d109ea07041c5800f071a08cc39380690e4624f43a781b70c362fa45f783b517cd1c660348647838224f40d384f507160e3454a861b0e31138e3b1871d071a138a1c8c38d07221d8c38e84e396061d6a1c8c01709e213ac0e886470e4e1cbc39881c100c224f427a84e30716003c1c882f30c26186c0d98dd08e63069c0e087770e5e06dc39181a914c2129c3984647802e13c427581d1071a191c581877d0ee21eca3bec4f5071a2c0c0e08061127a138c1c5800f07220bcc309861b036637443ec4771802e13ac0e88231071a2c0c3bb81b70f35191e030801709e213ac0e884e307160e342a4877103ae3b6c3234777834e0e2c1c68d55076e354a3b8cdff15260f0c6b4474f834e0e2c1c6871998060ecc60244f189ea070400b800f02ca1c64278874f127a253c034474f89ea059476c82ed11ae13d40d3838b071a0e443ec85230c1e272a38cc1a91db113c627a82ed071a0e440de81a70382138c1c584eb09e21c642a48e3a8e33069c27a838b071a0e443f287e70a4637246e0860f076a373a278c38f07223ca43e184f1064e1fb2278c1a703820e341c78b0b0fb6129c44744178baa105a0d3c1a70fbe13c40e0838d071e0cf47608719096a25020d3c4f1059a13d40e0874f0f0e1e4c16d82d5096a1dc43bb8ec101e2069c193877c89e3138c3ee84f10ad91f7626781a9002e003c11980691db21c7476d82cd0b262f323e4c6790cee08ea396c34b13f51c2e25a8a6089eb1f2439684f50b661f7a2fbc5d305ae17da27ac4f509c6170c1c5838d14562a820aec15d0e151f263ec87c90e5d11466238fe0882f105c228472d8fd61cb43ee4a45983e309c1da8c2e948719c45324a37869625a23efc7df0fd928ce1bb8fd09457138c275854a8fbf1cb43ef4a2785c2392a2dcc34d0b7128061688f2c8cff0cfc33f49ed830605444f3c1690221275e750831c8fc30f3c6fe41c188e211b40e084770fc12726337836e937b141c58f41c1871a0e440e049a5846201a24cac16f0cd126362838ca292fb17741624969824a0c524b3c3b3078e38524a7c2311db125067c787d886430a1c1428cd280e301c4190493d87160e3456a492b8cae193431047d199a610d470e4719894e12e425587188f930e341c78f8e8dc311b47f744cf8fa21cb43e44485897205fc336846f090a1b84267472d871a0e3c44941a9a00a08c439641938352064a494c2bf03a123be7e981e51fb522ee0af83808e6312dc25487198e3222ec398472d8e5a08bc80245a38666168a46dcbb3175e2eaa46ccd3b1a0a09ac68948d78b0e0e341c780b70825235670f843519a922ee09389a4915b0f0c6fd48938af6102a446c0b71c6d069e12781a6911316ac20e48859e5e054a441c187069e05523bdc2ed1e89192e32582aa8eeb060c7a84071867e01c2190c07106423e2a3b7c1831d6d1dae56781528e9b03cc23e89ec8dff1bfc14381928dff1bfc645827118f51bfe13782891a111bee334849503751bde1fc8e328de732c46e284351b9d1b9607882e90db30b2436ac5310bce2b2a358c2e905851aae17489be8beb0c9c2fa46a180ce340a34ec5310bb62b2a34ac48b0c75037e484890f11c6037c43246938af62b120cecc8103391a1e25c8ae9067e39ec36146838aaa155c33446279eaa3a8a2e8c33b0ff916f645689d71c9628022d1c66d0972) (ReplayFast.packedGroup 6 0x1dd40f881b70f5d17560cb81990baa18ae0f1862a828306540cb80c3033217d47fb83b9078a0f3c0a0862b83aa31441088d468283065427284ed1a5e34ac5a981411f2917d60ca85d51a2a0f3c68845d5832e066428382111a8207646c2450798960764630411f89aa028c119811901fe07ac1a6829b0216061404c811f0a0d151e2c6859509e5047e0078127002a1394006839d06e2047a283c4f7003e13943b58153073a12f408fc56b023e1efa279c16d132907ae0cd819705ee07ac1c64119846604640c28195032e225c0b080c91cf205e4283815d179a13dc276858d09aa16542798657071a0b942f4810f02a6116c28fc3fd152913ce05184f7033613cc0cb866905960bdc1a68153097a18ea283ce7d014613dc00f8195032e05745e682f306a60e3c21184ed002a0e0c1d884b389ca00343538a94856305fc158436b867a2722038c36b00e1121e05686f688e70c7c37f43d788a61aca151c22105450e3657680a286e70bbc3c343618a621a3a196c5ab0a8d032e05a80ca8607035c18142458a0e091217fc0ef1d550bf61fa906e856b003c10c84af1db90ac63368e2c8547157c72c4243888633d210dc6731dd107ae32b82ca82bb13cc83c414187ea0e1208cc09909a903ae0c280a3063e03ac3c881191d02057208cc4af0336065c1258773036e114c36386bf0f0602b41c283d70f023be4717878b023212ac78440eb8282028c18f84af0f121dcc0db80eb0baa057474082d5056a1b120a0c14102bb08cc3bf414181460c7c74086c70dd605040c087911cbe1e120a0c19b032e092c3c484f709ca13cc27684730485047e25787e30f9618bc3c2411d815a38ca08dc19b032e0b3416a897d0f5d028e2578219054608d408f811d0e2e0a8c08d80a30f31046e25c873e81471c5c08f811d028213540518733023612bc74086c10d723be43de8f390e81047e08e84a70e661c5c08d82a3095e06542798199023e07c43168cf309aa07ac0ab80990232315417f90790f861ae43ab86c106e5047e0518717023a12d43df411d89aa046c10d82a30146047c3dd811d0e661c5c0ca84f302ba347c108907918ce37cc20083c71bc5086e15180a3023e1eec08e87330e2e06646c584d502bb12f43e081811301047e399811b095e13cc0cc81f11b1613541fe8d8720f20f1c6c6411d81461ccc38b811b054612bc08e873f0e7a07c4316866f0bea0574798411d823a0a8c10d872b0f9e047c3e3421b823612bc38b8b190d821b0c35c8f390de21ccc322821b0e661c5c32285b101461e6c17e87a88437028c399819509e6065c26a83fd0f7e41e4760843f1abe1d5208fc0ad11ee135208ec2a302361c5c051811d095e1cfc3a2873d0c561aec08f86bd0d721d1c35f86c1090e1a641eb83850e81047605187330e2e046c15184af023a1f343e0866f03e23c9208ec0a30e2e046c15184af0c56047410d87bb1e721af435f84870e560f5c3e783850f8d086e399851f0e2d028e3998717033606641c78315065a0494051821b0f6a171439d41418972050210dc0a30e2e19bc0cd8199062a0c5c3148125071e1ccc10d8f310c8605f438887350d920b544e4421b8cde3a0436186f1071a0506255874481470a8c19687b10e92066c0cc8315024a028c04382a30e7e1c5c1c787cd09660cb43d88119062e18a439984af06c2065c2018da71b16358c158821b0cda05023a4c73302360a8c257819509e6065c83c8757036e1f4467047338e2e046c151819b03320cf41a3877d12d21cfa38bc11b0546066c0cc87d50e2e0c8c19d87c512d21d2238bc11b095e065427981990ece1c5c0db87b9065a1f140f88cf303b241e46c647178ece1ccc08d819509e6065c0cc8ce11a86084462680c320f23f4234ccb190e2d0bf60cd819518721912121c1650f1d07ae15184af043208d208dc11b0f260a8c25782190336065c3bf87910e961cdc3bc83271d021b1435487a3046a061417e84531a9a1e0c58180ad0c82092c3b982d5048635443b687811c5e0bcc04c81eb0a7e1e32320c01509da0eba17ec4af033600540cb84ed036e1dcc1258783075e2c0a09fc0f10595046e3c982a3026a2bf43c8819b032a1dfc3bc866f163218b408d84b90d8e1b0436186990d721bc409f82fd0c8209dc2d882a90ed91e8e2578219046d1e4e3c8819b03320c54092873705461e4c19f877e8f27066c0cc8315024a0e3c151877f0f161cdc2e2c4b30a3f05f44c042a389ca13cc3c982a2865b066c0cb8199062e0c5432b8e46854712bc10c82390cf60a8c3d9874a854719ec25784f703360654272801b09e6065c0cc800d065a1c6c3d1818b008a0a8c35883810b8a042c3d387d9146e02746c490790fa23f746708cff1a4231fc0db851e8d63066c0cb86b08f4f12bc0ca8197033207c46a18cf303aa06dc0cf80450546360417487a6865b1eb43eb832c8f5b12bc0cd81950036065c0cc800d146e0c5c18a809d0cae05a422882cb0f5a1d9c0db87b88f5b12bc3d68347036e1cea3d1c5930f451f662578195032e1ea43d7819f036e33823ebc04505451ece25784f70336065427281970f22062c02282a307021e342e2876d05d216d43b981b71a9e359c1368cee8f5b066c0cc874b068e0cc43aa8a370e691e967fb8d568f4706540cb8a3317990a8e0cd819505de0a8a196c32d0eda)) (q (ReplayFast.packedGroup 6 0x28fc3c88a5705122d2c067838904c60d740c78aef056e08740d8426f83662c441448a7284831e341318271048206b455342418f1a09041378b3e84e314543c68241167e2a9c137c28b14ed09063c681b3161a098c53141b38f1a098c0d9827104de2a6453b902714ad06ce120878d04c605d40b3879504ee06cc59586dd16ae14ec745810e83671e5413982770f1a05e40ba816702de0f5459f8aa70e96000c3b68b350f1a098c7438a2103660f0459841b384c614643c4800703651d2e3c68277167e09cc553851904c63bec3c6826314420f3474b8b2e87ab1e5413982410f2e000c50f874b03ee1d541df8a7107aa284a3cbd02d04821e5a3cac2410f1a29ec53b8a570f2a1e5e814874a8f2b40b452b479384c6409a3c7c4c712411e363c6878f0f23098c721478f9ff61e3452b82830006098c3c78e9716de35cc1e68a3c8f1f1e3452b826904c6146400181b5059a1e3c0d98e9700722c541e68a1c8f1f14643308175059216947b6825c8f1b098c3c6878f04fe099c52b8a730a16281a3c7c2cd0f1e1e341318a6904d22a8c2d286530cc2171c37f86248f1f1e3413185c70c1e295c13f826914c62a8a3c6c78d15920a0c534478d84fe0a0454c478b819a28ea3c4c4c7099214a41d847878a5615223c2ca75098e13245b18b5b07aa264c514478387660ef45144781898a131c3a58a3f0ea22a223bfc7fd09561fe23bec08916e91de617089c08d170f3400146898d121a2c25484c50ee712dc25a88b48d17294c34484c509722622344c4a702de059c0a9868b01321a223b6c60f1d8d1dae25a84a912e91a262648689095212ac4f84689898a1a24427475d818600dc48c80688d17131434584b5095227a23aacb1d04e62af23a8cb8f05162ae23a5c049153229a413a8a728093278459382731591011e02384b713c9011e45284a9114500a6023804900511d2600389188e8f11e45e0474585da17740b286250a563c640894119950a04623a1c45316a20764554445188a2350c626821119c11d0614d90688e7f165481f473d8ace15a40ae473b80fe04147f847378b8216fc0ae473386c619ec2d3472b84c2097414a89848e5304c431c89850632070c0ad8f288e37005438d47258516326a38fc0150eb91c5e00a874a8e23068408746bd897a049c35e46ff8a16172a37bca670c3a17d437ac5090ad91b2602d8abe8d8304c431c8f6108420c6235fc64302a51af60c28e8c8d77060c75f81508d73348c13b8cfe8d6702d401046b1830605a40a886a7811e02540d046a1936e103c6924699802a1d5a347c65f0ca2187a336c52d2025003e00786a086e3003c1b8465b801e40e2322c00f1bad18c600786308257003c09541a3801e068a321c00f1e7918be00790248beb003c68045d5801e371a042c00f010917160078a5c8b0b003c37a44f9801e3d6a27bc00f1eb9138e0078f5e84a3003c1284373801e16120d7c00f182503d600780f48343003c4dd4021801e00820aec00f09f105061fc89b4806300c42cd84e2802b007c38f8795003e00540ae84af0432050411b415d81460c7c1a6838f06921cdc3c8878b0b8a1dfa0a0c0a301d608cc1aa411f95622f7208dccb103b231f200fc0a302360ddc00f815d023d007e257811b002a0b94179819902ba007c0db86450f6e18bc085853f08f6366200fc4af0432028c08d8377046e00540ae837301d60a6c00f810b09ee06840d784f70336065c0cc85d5042234fc6468d49028235122eac19b032e30d46248c530282313a27bc4af033606540cb819919b6337463c8c3b19de33a40f8802b0283110c497401f895e13dc0cd801f032a065c3178751004a07c410885f519ba31e4677838f125e10dc2118ce682370dcc2578219032a065c276811b036e175466f82d905aa05745e68ced0f2a08dc3e98141077611f45658ce48bab0dcc0ca81970baa030c0ae8bcc8bab05742ea411b8336065c1618015032a0664321864519e2057408d464581460c7c25781f10f5e1ee41a6838f06921cec3da85c50f61190e0cd81970586005405184af0c8a07c410887af0f720d341c783490c8519160cb81990c8a35040f1815d1a8d19160cc81d903aa05746c24373895e086411a86b106e606dc39243738036003400a84af043208d41b9809d01460ddc1a48195032e06640ae85d519b607c43944015895e0864051801506ee08dc11a80eb06b1005625782190c8a08e42c9800d002a065c0ca806917991916051879901d640ea321c7b10e7619fc3da462f832e06640ca862d9f4e2f845e7411f895e086411a80c3046e03ac08f45f586aa028a08dc195032e066408d411f814606540cb8355071e13043a18e208237336c0ee8cfa8233114c56181dd154903ae08c80c3023e08cc08c80eb0236067c2fa85930ba917d60c280a301fe0bcc1a987ab06ca0494536411b823e046407585930466066c76b84af032a066431785f5017e345467d862d03e205a408089d7023518be11980a301fe0bcc1a9838d0cb602fc3ba45f5830a065427680bf0c5e07742fa83bb08fa2b2c687462f895e06540cb819919be336c57781f102361e5c7a881011d41046e08d87ba823f046407584af03360654272819709da152c119811f0586030c05f814102021754316853f0fa61edc0db82d519bd18b62578195032e06640018cfb19da) (ReplayFast.packedGroup 6 0x13bc13047978ac2012a1ebc3d71d1d1e56025831d01c617a23c9c30700fe29ba3c8c30700651e3e303861900951e3654384df1ccd1e2e76282e71da11e2622d804a8ea30da40d084c688c3016c23045ef8ea217bc6fb85f11bdd17be2f785f31be11e160c181508f0700b451183cd16a113fe7f384fe8f03360c1e38d848efb1e043be8c148f031df41de8dea8efb0eec1e98c0e8eeb19dc39b876d8c5e187a3aace331a4a2a523a8cdbd1b7617b46dc4723856e15ca102c0770e4608123a5c07501391c0e29989288ba3174438142c1836a114c07182c1056e057207ac1d10c8603d4019473f82d6058c0aa473b8cae193430f47338e662f541e98d2a8e670f1c1e48bdc8e27052c0a280328e1b1c3419e833b1161174619e85d08e1b276c1a3889c8e071fd41a3883e8df72d2419d833d10d90a2e6de828b194d027e01f8401013d117622e83aa8dbb041407f81908da703fc01946cd87a62f4a364c101020e00ca35cc2831a451a960c8809e8d47251431185110c5d031606280bd00651a5e0b5817101b91a2e5bd8931126a0b5c4154689903a206416b88228b4f169c7cb4683893e3a22340c47b105519b61458df08cd3038c12e4661893615841f84653893213ca313c3130415185e24d863a8b530d94275804a8b4f3c0451f4599927e21bc49a8a271179154e05f80328aa304b429dc129004100c60188b0e88c311847a4452781020fba1b8c12706e114660c2810f0d62053c0b044d182c63caa264c36701e200ca263c189015600ca262c1930d7231fa209c3e50c6a411c209444f85ca3aca216c2b50455016602c8055006510ae215842d199e111465e442d885a10bc662442b9f5a335a214c07f006510962ee8e44830f061c092834b02a103f62888a67006a167c2d083b70ad9036e2f380fd0e26036c01084e3025a00ca20ac65f0a6204741d643ff922612ac48b43d591e2237441582d711c1000e00187328797000c36443c1800619b21dfc0030e750ede001873e8743000c3814389800640c21aec0030c4d0ade001868284e3000c37d41bb800606ea137c0030ee909060018e3e83f3000c0fc41fb800615420fbc0030d4506ce0018fae8363000c817419180063d520c7c0030b4d05ee001902a82f3000c80a4175800630ca0b7c0031de9059e00190328283000c55a40e58006149a071c0030b5103860018f5081ab000c06a404f8006013a067c0031d69022e001870c8113000c30b406d8006398a025c0030cd100ce001817a8057103c78f402780061b241d6400583863c02001c4c9004e000c52b879f00560ecc5414003805600cc0138005098e131426483b3078e0f144c98b7500061db45be844b07fe1e2c3698b170d2e28fc7e18b728057009c344804b0db6009c0158b6301122d6c344804b02f2059c264806d0116100c1dd8849000603940858509155e2cbc2a4852b15b2075448a408d94c223fa045c6891366012a036c02701122d6c2c9806c80df042c155404989d213842a4402b88da0124015406b88e227e2024c4c9004e1e7c1dc8b5a805700ac0014027804e0124035806f155d01ae0138049142601ac001808b076e2aca035c39301c101260248ebd00d60234763861b0d15023603780cf0006022c3c18b5a80d701ac0378a2880d7283c0468a0b1d7a00140bc816701c626f436986a5131a01ac1088215143228942ad837720f2000c547821d019208d2071c44b086a28f45208a3081c30f34557408d8d12012c7a6808d00060f1c067408d9d7a0124344804b08060232067c3d314510236284861b0b2607ec2b7406f8d12038c02540279d7a287c776802680530a640d5402782ce1a24025816f098a0232002c00504c63bca002c005048200a4013861b00db0eec001402780520e8400280270cc23cfa014c0e10052022c044800300de033c1e6806c819f131c26480ce81c3131c2648ab3011602240018a13079a2abc067ca2d09ba1342014c02915060a2c5be406f805228f41458a0e80db00a45b7828b14fd0016002804982ea059c0874005800a2a34024800500521e0454c842913d501260028a8d005213243c08a57089e1e7c5414005804e00a42648751009200143cf806d089e2df41458ab280db00a40138751085627aa002c0490052194c330861d000a1e3a024c02917360a2c55e40058ca600a4330861d00920014120826300da1094577406d8006076455e83bf14e100ae1e587848053001412081f70056000c014806d0f0a0f2c1e68a3480db00a4002824103ee06cc13185170b9616940708b1c8053001412081f70056000c01488e90f0900a60158003000a09040fb839314ea0f2c3be400580da00a4002826314ae298c36e406d805200ae3c98240805300140148ac916ae0a1454c4029800a00a4555828b14f500a60028287051229a2013c41514821e02002c00504c61e440018f4304c6009c6b98a3c804f098c74b83cd16dd00163c88a570512001452782630355001626284c704de28fc3c88a5705122d2c06785990712000c27e802704c600ac0378af7032201b40a08681000a00a40d841418d12012c26284c90aa605045a3406f8f22295c144826300de3a5c5a1406f898a131c1378a3f0f22295c1448a47168e01bc0158b4b000613f41318ae5031e06c66b98a24831f1e4400180290d9a1314263824104de))))) (q (q (q (ReplayFast.packedGroup 6 0x732073c09906aa0d9406240dd8342007e00f80e6811b0b0c2b3818903d6164c18f8e7902c2225c064811704623a4c3e380a90c5203741fe85d309a2043c166891f08da023471087f9099a0db43ac89f2811b0ffc04640dd8b2607ac16180a90cae062406480a70b2a045c2c68567095613a427680dd06aa398421344ab8312106608b88971cf2009c54a40a98ace062406480a90b2a045c73c858d0ad217942598e79009608c40c480c91d26225c0b087b31032174c23f8518858708cc0f582c3083203c41b38fa90312195c11886d10596226c3874419858606240f584190956050c31f44ab83d60b0c20c80f106ce031220cc0f106ce062444b8231076e20e440c8eb3089e0aec57342c39f8a3ea40c481eb09c6021c07482c3015a0e14581857b142a16540008419093638bc3e544198312012c37885e908b6043a161c4e3083219742558143058512ae7d48189004e07ac2c980e915291066271841901d207ac2c987650286151c7ac84aa8ecb138c07480870002138c7e28fa9018a1bc607985e9076d138e7d4818903d639e444b8117004e3c5437840dd8312032444b81611d66174c02182f7051a138c7a9869501b91bc60f586c38b262a5231fce3506b114ae0038207079512ae20a8a9486db0db4798866f0d861bc431f84ab0a5616cc0d48a27115514ae29588b28eb312a425688b08ea70c1474486bd06a91b460e78007040e016234cc17b0b850b0e1858354840f2e1c44b41eb8466031c05f8067040e03c42648989032e066c3d081eb0585081e05f8233063e081c3688699003e1d4c3b387650cde0b5c1b786c70dd611ec7008759095623dc3af46d180ce1b3c103823300ce019406180c70b1a164c18f86d110a6081c11980671312019405f80c70b2600cc36481a107c20eac3f043e187c20e123f0c7e112ce37e41dd8e0a8fc30f141dc87e090a7081c11980671312019405f80c3018e16342c9831f1c5e1b461b283550d7e129c243802d078a00bc08581191d8223fa103c4d50732030c2ca858d046608c42c982070ab2070c7d4857309c214444298acb0bd22c0c12489b50032398413083530da20a9a429c399040e08cc033898900ca02fc06180c70b260c7c0798e2f06ca0d5435f84a7127a11b4085811911e6214a49ec6631f62119a103c385046201940e58067017e030c06385950b1a08cc2c98207010a3ea44c48b53127a1b4608586d0927b00cc331893c8da31f744e186d104220f141dc8d8e88d306c4234815c840f3e4c2ad87d700963ea42b984e1040d27866c9821118dd276e1e28e5293af178c29b49d39aa634340ec8dc4939b07740f18ce2939307546bf45078a0e30f24e1c7dd12ce1b441088d909383262426449bd93121b22478c62f0b5121ae0758758884f1304213481990323b22431c36500650be647882f88bab00f40ca8029021a17541d880790709217e435885f05ae218a1d8c05b01e60ec24ddc9bb07a60f246e249bb98060f1c60549b3912e032401384e71dc92656104807f1c5d263607f80e08fa323a430f429385261f424c4c06509ee25ee2a8835492eb402c78c494f87a62f5a4a0c3bb077a2f7249ec70f1b7d0fde1fb8208925f0eec5db43f780fe1b221cdc3f7073524a660783b91821249604b80910341247e1ac8355051a1f8a45dc493098122860d081108da31b441dc83c518d50c8e45d8323112a0cc445049198ac6012a48bc8ef1fa924565618211160d244e63a8d310422365a22ec3cb08ba00ca47ec3a9075613747dd4499839a072c26e8ade87ab05a4235849908450be61ea882b05c20be247cc8f9120e0b5c49248dd81da07dc15343078fae012c103c307040e07ec27780f30bd1226618984f286470c8c19e889891af0fac4e18331139922ee19d8347065e271a45ac33506820d0c45048af8aae15ca452c0e30be922762f08f2691370b941a942b580860ad2447c07f170505d675f900702e920661ac881906a921b603f820a81cf1d9439a87670ebe19c40bf80e690a72c2c47e484f812e02442ea45c982f6172241fc7b706391e8e21e8cd68a5712dc3d141758a5605d2183c3071c5e17a23dac28d01b9188632f86510c4101b61b2804b00da1ed23cdc6330639030605d80c1006e13dc047879a8f231e440fd48399e421e4c7c980a70065208e317861c903b15640424819851a0c723fcc9d30972226a3fac5d306a91fb628887eb856e15b23f3cee10c3e17740e947d78ac61f5a3f2c0d30cd11f8e31c8ba48fbf0adc31d47dd95e639ac69743bf9e42156c74983be8fb705ec74747d99caa25fa3ebc309040d1f560c78eae8fa704240a947d1863a0d523e7c3e11c651f3623084070065109633c84248f970f2c1d747c780b2072a2e9c18502a50b2e32b830505950d6e2e9835a8f8b178402547c38cae0c1416342e785ce1cdc30f42779a2e33f413b8c7c8f8315f410c84af06d219dc317804a8f7f0b9479347bd819e074215fc2bf00951d0648287411dbd1eee223842a8f7310ac22589528f6f155c3dac63302b91ece35685e302b91ec654e83c703391ebe3fb88391c96214a3d6c03d16c91eae20184c284af095c18e863908391ea606a8eae8f4f0c1c0a183548f47280c25c88ae8883112c2248e08887b1104221843d1c2117961e083ac8bc317942f0815c8f37068401947998416) (q (ReplayFast.packedGroup 6 0x247c78083e5150d00be0c480bf00ce2624369401d859a003411983f7003a11b40858a1709aa12ca00ec00d04660fdc1c7809903121c5c00e84ab00ca019c24386bf0d7a198c01781ad01ee0e741e2802c871f026416682f306a604941c7801d142e11b43e984d5894e2c2c4ac44939e2a2a521fbc49307ee040c0c4823309aa14641a982f706ca04942f380c502a612fc31c83b68a330fdc081810b0532146473c80871e5e000228cc1890a323c34366c14301891466006814f1cfa259226ac49308fe0fda249c3f702060624119800d05e60d4c1b2812514da25921fbc00d0e2e0fdc255849301e6062400687170186019403384870d7e198c233800d097e12241c289648957003438b8971005e121c249c189021e14643538ad2890f062405f84f70da50fde11982f306a60e3c1fb81891ec50fde11982f306a60e3c0c48365024a3c547d487cb07210f8e1e087ca871f062405f898c835b15ec24340e78cee163c30285a8811b29844a1896112c6256c37c8874803b0264007c16101cd00360068a0d1dda058444b8ead001208c479082330a2a06b4007831f16b20072007c593001a28346bc800f1f6900761918315051e3b22007c00d141a3bb40b08515035a0a64764400d801a08c42c9808d001e10047a780c3091d003e04685690b2608c40068233001e0f8c44b838f152a0ff40ab801d07ed114610a845118e60ef45dd445183ca24ba1fbca9507fa1cd21c7c3e3112e003c04685690b2608c40068233136e0e3c1fe81570df6007420c438f846226dc1f18e79001e164c0068233091e39cc4d98185071e1bea1f1c08d0ad20e7404680c7017e159c2c9823107c639cc7c983f7132a10564c987e087c7003c2c98c3f07c61f741e384aa87c7003c04685670b1a164c118800d0466014c4db83e30df605641fc8487082a1d642a38b5887c7315c1e38cfb04263112007c08d0ad2164c118800d001e0f8c228801d803a3c82228cfed0d9a0f4c3ab43e3811a003c2b4839c801f00342c9800f1f6905066a881d91b75003e0068593001e13fa095c5510d91003e11889b7011a164c0068233092610140e186d11fda11440958159001e1bdc0ee83c509a9003e006808d080a02fc0a080a307c6003a249c00d011a159c06380bf0b1a121c02981410b2a17945a980a30ebe019c249475f9c5e264a3accb5309d212f431d812516b11d5e5d9874d84222fd226ac4a913aa13544c5473586461c344c284a90e6a310c1098cf88e6b08541078c5a895312a43b946f78dee282443346f7895212d449146f1861e3cd2368cc631a3208446c3449389d204bc249802102523a2231fc8b511160cf444841419f2605022e9c32f111510667e88fd71f4e084c477408d9e2a08c40468593001a10647a7848f9f6a123c399441983123ea404685930831123e1078bf6871f1ccc10a8916871b058408742c38622035c1304193863604a433483168257362c63382111a3d02367d4812b070a2d4c1188f19001a08cc061808d05860e6405f8593071e156c1fb87e0825708c47d48f19001a08cc061808d05863f141cc806700ca02fc0638593014615640959041006638bc07f8acb05562c0c0c9412f825e04b431d41939f8a070c124838d08a20064191825f032634641d98d1a8327064c24788e48aa736242a98c59041e31022a9c213042a33da247c1d91fd50e3e3ee84ff18ae1bea1c6c1c3130a26d2173c5110d310b0e1b28f93064605065548a4d04222bd2095c12b0a4d03ae247863a811b030c063800d003f028c03280670345006e2ee82b705cd0036119801f0b260c7c0468141032e03ac179800d179a1d9c3ab818106da0d5439a838f097226043af400d81d606243a6801b09da00345658b0310d60d541c790170982030c80840eb863e0d641a9838d01d60e3c31487670eae1d7c0c087688283023400f859302820b0c28fc84f07ff0584764436d8132058475942c3803e164c046856702821a8c33b856906da18bc0c480670fa204044c483ff0aa505062b485670c5e062433b823105e60bb41ac835301320d9409287c70a3e285c0b0858d0586050403688230a6e14ae23e83aa8a3f0bcc3178189021603fc37b882310723a72271cc091bb2079468944d5895a392c4fe44b38132225c2e944ab93c20ecc63982111b290ffe0168001078e24521b6c2310ad2159c0cc8f930fae18bc1db42cb81fa1db2161c29b01f9023600f8189011a3ea433b859301860b2c08980e9058607ac54a42cb803e135404682f31f0a0d640a186a701890b0e04385110bfe22bc00083b683d7187c64f86630a560eba046c01f011a144c7ca84d51f8a06bc4578e7902c23b243c780e6811b06247d48593011a1062073c189021d02362c9801f046206247e28fa909aa019c4c48085020211f441c8acb017e1b240468000810b019c0c48677017e039c31186a30c4a41042ad8663010a00ca073c2f301fe3e1401940dd84ba2b9a054c8af0741023601687dd04220ecc57d401f84660b0c2b48567003e023404c835900be1e842f0408d858607ac1188897003e03c42c980a90cae017c2278353059626dc28f85d280bf0d641aa824f0f7d007e16185690ace07ac18f808d010e0fec04c8091012e100c1c2835506ca3c0406e80e702d60c2c2a38129046216342ca801f0f6600840bc805f0a66) (ReplayFast.packedGroup 6 0x231446380ad142e23dc42d8a65119900162c9800d005a00c405f80c3018e08cc46180050e2e08c404288d108f619cc06d82d7117e1cbc1b380f110b616140be88cd0b9a1b1c3758a4281b7019c0328b2918be36ec6dc83c70a7a04040958db503f635e46c0869f1a15021601880c3018e0034119802d1186001400f885b010a11b476988c88063030c063800d046600b446180050e2e042c03280670346216c4ff8e810d8e1bac1c2800d046600b4461810b1d021b1435a823101b63c6c166871702ca0bcc308860501ce22fc45e803111821e7415988ca81b70b3406180c7001a08cc01688c3000a1c5c085806500ce068c42d89ff1d021b1c37580db070b234423d8ff5196e04e463240db801a08cc01688c301b62c0c46340db8cee1a7430e85b10d0e234a016c59303120e1406d802d001a08cc1c69007060d0e36002802d070a05046bc8c011b760f346da43858b26019c06d802d000a00341198231070a0c1c07881ad09fe35e44ba8128870b00b400282311b760f1c6da8d7902523c641b7c4dd0739036e2c980da85bb183c15540db85ba001401680db02810b7633b802d000a08c45068129136e3c642ec87d109fd05060a082dd1a42078460a42dd83c6079c5e941419b76342c0f28c00825f04bc60a81db1ac904be0f381dd17c904a60948d0b19c2077469041298282078c0ea8d64805b164c016800504620b7401680051fa2036e6bc8fb4811b19cc1b740598b3220aa016c593021601640168005001a08c40468d7909fd023604689ab12e237bc1dd8de8811b3d9c0978d6080b3042c0298231136e031c0168005001a1c5c119805905ee35cc03383671ac2036c4b84059941a08c44db80bf018e00b4002800d0e2e1d0c6b0897101fe38bc2c2805916a613a42988e9f011303542114059870a0e8c04084f901ae03641548e9f0b3e4102016c00504620bcc016861b08fa042c3be89b71fa206ac73e88fc805b0bcc002800d0e2e04a4103838d0b1e02342a08189005a3d8c1d4402d870a39f41cd802d1cfa40dc1c285410a8606240448059012e1c421c6c00504623f4416ec9b70ef9081e0c481ab071904a617682f301fe35cc2c981288063150c6b980bf03120014006879f206a0e140ad8f7b0bd6136c1038aa916aa00c453c42078b1e19dc06a8270825308c47b380bf0312001400687170e8635842c28033025204be1e783b91bd504a633b86930d3a012c30e82b70b4218ec0978119825213e2046c92907a20ef46f4402d94460f2401640598c62158432283ef1ce216ac008816109a60eba00dc2b720a100160028059001a0464468847b003622f40c48207117e03c4046810c840f003411988c305ba19cc1b786c50e0217dc2db88c88233003402c8233000a04642c9808483d711dc464411988da07aa042c7170c4625142cf85d90e7a231202cc59300360014006871700b2147c04281890462401c1034085831206ac5f5405980b2006c002808d04623d9c119800d0d1635cc08c806700ca02fc0c4871706a602940958e2f12e2355a02cc5930cee006c00282311de604640c48085179a0f942ee8ed70c3e16945cb805907ed0216006871707c2019c05f80c3001a1c5c1198fc513123ea4364808487cb3bcc006871704620f921fbc41b039d0f965e68119039a3ea41f0c6770597159c2b482ca871f132404084f8860f356c4b082d5129104ae1b2812a8037164c00d8005011a062480341ad936e1b62046c00d0e2e08cc06380bf00ce270200dc005001a1c5c00d8fe50a3e001400d8fe51af208c400681ac8037001400687170036147c00d8005046200344628189040e023454a4207979a04640e587c7000e081a0f5cfbd119212d4469408d83123b240b08e6709ba175200dc08d00360014119800d071e00b45068119121a0f1c59c40a58c8625ea046c01b000a02340f581131af2003438b82330462031c05f8f6700762624052897111420f844c983071fee2432183cdcb077637520f5c08d1af20014118800d073206b624c8bcd1189023600d8005011a044c05f80c7001a1c5c11980671312029445083e10829029671780f320d628340d6408d800a02342bd81eb03120bfc0528f9d0fc107ae2bd857916a61f82046c0050226023400d844c811b08c405f80c7003600140068717046616547e28fa9141a06b4046835500ce26241838e2f054e0c143ca41ad823229ac468408d941a1654063808c8037164c00d40f7821a1a9c0b0408d869a2374088401b801a1c5c0028677019e08cc046836702ce006c7d487531dad023600280f708fa00140068717019e03dc04685670ad218bc3ba8189035a213c5f541ad801a1c5c1198231018602fc7b38067131214dc364899306ca06b43fa408d800a003438b80cf01ee07ac4c1808d023223120f5c0050cee3ea407b83e5031207ac24943e58cee187c331838f801a1c5c11980bf00ce26f207bc677001a1c5c31186250d4617642ed85670ab20e5c1c283a90fc1033e2bb85790e6e1a3a046c5c10151011e0da81cd005f114c067401d88f625b2002c02f08da08cc00e835905ca0bcc1aa82cd0462003404684a710f6001448f402f83120074119800d0e2e0d541b2802f021e05844928189003a08cc006871706aa0d94017810f02c20d641798f6304620b944b88355059a130c046804712ca))) (q (q (ReplayFast.packedGroup 6 0x16a611789b68b33080c11a458b887a299a2bfc267050236c22bcc2211ee11586304856088c73924482846308ca14cc61445778bb625122b0c17b0dfd08de1b182368887110c37a428b8516342a12fc0d304bd14ee2e2840a862f30ec09b8c7884030c5c18c82010a7508de1b48235846e08d2159c2b305fd153e6b68d2903b2382a2a0cea5081d14f60928a6e887b13bc21e442b88560eba262c4c509fd147e6f08519878a368a27cc57d000a1c6c2b383390bc2072429b44c59926131427c44ff9a66349a27ccc91192513ae2738eb90b0113166418ff2846f001411b447388e6131226dc02d02a11356386896f12b60cfc43b442b9d120f02118c247081d05362ca85690d3105262b3863b076d051e0a681470065050e0a481430065034e069823084ab0ce42bc8536836f06dc215844904a9131e33186550c3d11a62348902896732c468a82731b41035632980d489573e442d280d781ae034c431825a893320ac29f88ea8927121c1f744539ff23c1a1fbcb8d08a60fda243c55d0f2d1216530899688ef15742b0878e88eb059c3de4471868e0cec4cd436786ce177415b44418882070a234c53f13b9114e5c68a97088e38a20d3c443034d113e1b387c4889b31dc09b8cd08887139c26f854888833c1c71e443f8cae193430e443d89c215b221dc8b70a7e21a221cc8d3018e230220bd0410809104e24a848b08090fde70984491c1d0fae744802e87cb19dc2d443e182c63c5a0d1c0a3034500c645a8030810b156404243bb888611021dcc1730fc90e362d2872a843718cc10d417f82fe1c521c2c57f08250d862d289c486bf0da4263434581e2113a19cc3390e790b0e2d682c280b7016c1b04339800a1c6a017c1b5005d0cce002823484a33c3c1284327835e14da183c285050e32ca181c39b12c109361268e5b00bd0ace21c82b285ff0bfc21e843a85ff38247068449197d0b763bc89b905b22762159c43f0f450ac615383030555095621887bb1c0d093e33b819b0b162292119c91d1f9a2402118c0d70065086e12a8316840f19dc30f41eb81e626a4331846883732adc65b8d1d04e636920dbc9530f72380c215406b88ee11ec03540d581aa06ea0c6c18d096a12dc45341818672234a0bec7b3009504ee49f8385126902b65b58a9e806300c405640c786660ac202cc2dd022100b609380c6803f122c25f400d924e06dc4984005801a08cc00f88c3000a234c0c4831f0e2e0ce419f8327117a216c4608365024a1ac41dc401f801a08c41198005005a007c02c813a82af19c42db8bc70e8d04ee49a8189063e258c5b5834506ca21d4092813b01e203145ac413b92c224d44b185b505be24b44a182f70f8e06dc2e38d5c80b30034016823312c608cc006802d003e0164002813b02fa055c07882e5089e21d423f83331d0625320abc9610a7e19c40ab87050dd625644ab8763142e21d20bec31f0e2e02fc03280670e5e04ac7d58874827708cc006802d003e25843388059000a0c7c38b823102fa21d40bf87150dd21c0429f813b12ba055c17281b882af25841838b71128504ee4b0853f08ea16cc4ad401f801a08cc0168059027624d433b8005063e1c5c1188b6b12b6007c2c784eb0b52059c2ed818112b9007e119800d005a001418f8059027624d44b1834510ea256c5b581890462007c0ab847d12ba06041769006830324d449689430e5228044af86b70dbe105a0abc005063e0034016823300b204ec49a8963068a21d433b801f16d604941b2823103121d143e3820701b504ee006823312c600341198717000a0c7c09d887505e619dc199894d06ca06042c7854109d616a412085db05fe055a0c0c00d0466001438b831f027621d4199894d12b608c40c0847d12ba12144ac895f1ce626120c0c00d04660bcc33b82ff0c4a176c2ec8157875e07aa02cc233001a00b402c40ad90ea0d144b1405988ee256a00ec477003900b60168005046600340ab82b3015a00c41cd818100b20b841af8a610d8a1c0429f821b0bf217ec31e85cf1102252c3df8325049d02b60168005046608c400680ad071a0b6c170882a815b00b40c48005063e003438b82330e5e38d418380ac877303147a940ad863e298425385b9015a0faa159c02d000a0034159847b073721fc19f897885af0c9450842b388da001418f800d0e2e05f60c4872f0d62043a016c593005904ee397839a805b19dc002800d0e2e08cc11882d702fa00c4016847d05660b5409d893f070b0cfc437413b827622044a583251dae093e127895482770cfc1938873027621c2159c181056500b601682cd05aa18942ee8e38805b060433a838d14c2399417986c70c4a1bac2ed802c82fb0034002867708da11c40be85db0c4a0bcc1c242d783120c7c00f82d707360e3416682db05aa401c498439b85e61ac4759438d863e0e344b7893f14c21b9c5b584a70a9e1daa1c6c3390e1624e216bc31f08da0b5c1c2401f8312030c00f4385870a0ce423b896e870b11dc49c42d78e5e4122159c6751cca298436386eb005907ae581895882fb21e419f897282af19cc337897881b72f6438c8d7b03ae34d2063c16d09e604943ef40ad82ae026444b40858a260fd42b9403186720cdc440402d894e0c7c43d86c112a22f0472f8880800b00b400681eb000a0034119802d11863a0433a86c70dd6) (ReplayFast.packedGroup 6 0x12c625883c7079230c21e7c2590b5a0c6a0f9c7a903e502d6206840b016a14ba124c16b02c6054203ec07d04910aee1e785ea85730ae415d825f09e600ca143c4c7050d14061448c88850f0a1c26bcc3103ae35fa263c28703ca07645f844b198460f4c709449781621aca246c05508210cb606981f6827f04fc17b41db865a076c1f1848d0365113e14382851cfd10e62848ff8879f0f441e283cf18410c462d5869484bf00cc188825e84b7096c23943eb848a14142808e1287070fac0e7435d9c4638142178e12867f0e0c72482f685a703cc233864f05a50c3e051821b062a0dcc2e24301912e1f1a0e6cb9503990b4e32b865f02f90b0e12e80ed021d07360e687c7058600ba165c98513590a4e06c849684cb2f7c69e81df19dd064e0c981e784b616241c441938636064c0b585890d0d060632b865f0cc605f20b9c5590a4d035e06b825c82973c1c48285e882932eac0f38c44828b03c475940df829605141ae405b83c2079c69c401b8b1a016c2c9811308fa037c00d86770292131c39d817306a63afc0c583e3152905ce02d85930cee059400d80df0292131c1c480051de62f3413288028293299c0a4817b179a0d8c0c083530f0505267d2844e81bf0d9406f8183024a016c2c9811308fa006c33b8a9501fa1cec1f140df80b6164c00d867701fa3bcc30f8bcd0bae176419c84c301bd04be7ef8ecf199a10cc66140cf8cee001438d82ca80370a4c02d86770b26006c06783551d6610e475981730226001438d85ff0b7e1ac40a486c70e41033e02d90210526164c089846d025e19dc067861f0bae176419c85a2819f134475f805b03160d8c1498593022617fc2df86b102922a5447b845c8037016c02282930b26001438d80cf0cee3e9429b801b0c3e176419c86931f69006e2c9805b000a1c6c0678fa50cee14dc26880450526044c23e85ff00360ce40a4863711ee2b5c7598fb50646207a149c2d300b60a7c2c980050e36033c33b83010c3e1cec2eb85d906720d3475f830f0a2a165c149430f8c961b4a180c0050e36033c14f836502260e8418486d106650b4e2c9805b0cee001438d8ebf05a6187c39d82ab0bb20c6c28a855b0ee90b4e02d85930226001438d80cf06ca0e8475f829f05a60a5c18a830f06021aea187c593000a04bc19f8fb485a70a8411a830f0da10a7e1a4804482ff01fc313412f8b262f3402d80050e36033c3228ead001212c409781831ea629bc369412f80b6164c089847d046e001438d80cf0cee2f34756800b0faa1454097876d0d6e159c421412f8962016c2c9811308fa08dc002871b019e19dc5e68ead00161f54268851505a605942ff829f056e04bc2b987750c6e23f447b84c109ae12a40bf88d503ba079c5f644d78e1a18f2258c593179a016c33b80450962260c21cc61f08c22a52180c71b0f5a1b647a042d38b2626ea162c58f07c9016e089805b1f4a060c75f84d11c5e11fa119cb9d1529085e16e823283b705ac0bb83e280b7164c02d858d000a076c11a8217179a202a10bc5150ae6156c36841db80b63ea42c98a950316044c5ce810c829b091c7b08ea480b7164c2b48567152a016c0a6835906aa0d94002871b0dbe16542c682350da20c2418083b702fa17541e0859f075e135c153414d80b6164c4dd80050e3615a42b386df0ba23ed202dc593152a26ec002871b0ad2159c36f814d06c61954117811300b611b45fb81db042e2f34399821110b618241a48438842f044c32a818b06c616547568ef31d7e134400383491c5e117447b842a83b726ec2ed81da83df10ac00880130b69076e3ff81db069207ba0f8c4c1036d07be409880505a6200a0edc1f1102905fe60f81db1add053600280a10ad21a242ca858d0b261914043871b022611b40a6816303160ccc3ff822b0df607bc16282170d5e1bac4dd88f902fe217a0a6c237000a02843298ebf09a238bc2ca858d000a05343ea81b7101d1a260028f46836303cc0d845d18ba21a2236fc5e10e1d1b663638eb28daf12dc530442980f610a2369c2350da31344115465380162de2304c6530c1220ac16c89308d8f026c04981a08d831f8c0e18f288d6308dc35846bd88ae09c235bc523178a076c64946b18cee17fc00d444f82f62cda0c0c44f117a0604461466f8cde416a2ced05f097d0abe2ce82af086a1b5a07dc0fb0d610b167a782c520451ad63f78815018e201a358c0b51f3d0cfe40487ef067e2052353c9871232267a34cc45513ae0ce22d1c90f10ca031c47d41f19002201c3f781f10b4519167768bcc80b70de4117858d1ce63b94322805b0f2114de071817b0549113e2278907066a23b21f4cf4b130a0fa2036c53700d91a4e46b8b60889f0d0c19e88e0858b080c22785e1061e0b12345d00120cd17e669285f88d0f034c12e4675846e0b9a339c6cf0fc10b3e47a8901059e239a32ac18b0cf60e02237c90b08de2422329c8d1117e0b4c45e464586f61f5c0254387870e204a30ec61d176118f64a382d512b518962c9823e8c3b31840f28c3c8c130b7c168894881ab035401945f9937e0ea456b8531059117de79085528bd3161c2f445eb8bd630b41e38c1c8bd70f4c1e48e0a8bd302dc11545db975a079c0ed8c508b7708742dd45d580960f042f445cd846a08fc055822a8b8b05ac11545b781a609822dac1330795)) (q (ReplayFast.packedGroup 6 0xb2c033806508da001411a8219095e04ac04b80710b6202244e88ed51151022610b891113ea274445483d90e0d01c6000823500ce019405f8219095e04ac04b82370d9211fc0858005011213a42ef8b531e7e16bc153835100e1025e2a0814a811302fc0c4800505620d4406b8070810f06242c2808880f3147472a407791a222f4464815710b500ae25b84b5110100a6543820509de035a000c0a7000201dc2bc8199017a06240028029021a213c0158f0b13c500ae07980ef01da01dc4bf8ad7173a04fc015823109d23a9475784c31ec100a603c80a7000201dc2bc8987033202f40028ca103f22a548218097010e00f401481ab0d36399c147878d1f6a0bbc26f84e1133e0c4c70c820108fe03ec09d8bc507a604ba09dc9cf11520cec4b54087814e000403b8579017a261c0fc809700f200146508a950276116c0b6867d010e13ca0b6c0770af208b41bf871d09e504fe03b8a871e3e139c1d6413b814e000403b8579017a261c0fc809700f200146508a95031204ec116837f0e3a3c7c0bc413b930e1e9c7da80311c6a064c36582a8812f261c30386190f1e021e18986a680f3029c00080770af2261c0cc80bd15ba35e401f8a8107fe38cc0d084dd09be145c0fc899f150e0dd44478313061a0804116878f05523e0c17b813f0bce0ea2000c001014e00140d38ca1031200140488097109e27dc27685488003029c77680790002029c0c480051f660cbc153819b046501e600080a701d202f40c4810d1f6603cc04380790089021e11a83611529000605380e9059a11b414d800105ca0bbc11a814b06b9000614d80a701d2001400082e905da1b2c09d40018536029c07480870002040c0628189000a05b214dc0a701d2021c0008103018a0b34236800506ee3b3414d87ab087a0d5470c81b70b790ca66db8dbd086636d2145c28b06520cac42d43ff9e5e2a04272884e86bb001424789d111521b5c4b5413b859a11fc2368a950e66123c7da8455027615fc49c835d0ba105b60b6848f12750e4613e854c86b7028c27e427d8a12180c30a87ea814f029c1ff41a984fa06a2197c511046e182c2ff87ea80b7016c271430189360fba165c9bf02ca11fa0f3c139095106a61978ec11269029e0c480a705de0f3a0c9c07f01a60c343cc411786b606a2053c005066e0bd437780a7066e0ddc11682e9046e040c0c48117059607ea08bc0a7066e0dfc1bb822d05ea0ba411b8189000a225c08b87c70596079c779847303250b2e39484c0832724dc472854d0831029e19b82f50b8e0cdc11682e9046e06241808337045a06240c980c9014e3c820c9cef3066e0dfc1bb822d05ea0ba411b8189000a032408b80a7032611cc2a6839083270b2c0c98ffd01f2144c213439191ca268420c8e21096e21ba19bc189079d0afe11282be850b060423541bf837e13da09dc285066e3eda018c031027509b615d8ee7072105b67da8733089e09b40b6836386c62ff41e38bfa86c70f4c1e48daa8467213c07c40799d9203bc0898ebf09a206241bd8079109e13b41194079952a0d8c2308ad707c610dc03c84930c720d5a09dc471027501c62a682f90be612cc6cd80710afd17ce2a6849904fa36ea041c4370106052a2f6c2831d4d17ae0ea8d708aff17f44bb435186a208d40df811886c325fc11585e91ef905b60b6816b06c113ee32b864d0fd90d86069836080e301c413e43958c4613ec49089710d02067c54e89f50be60e5227dc9a30c4627d46ce857f09f504b609687e88bb717cc7ab439b87360cf419d88b88a030ddc11a420b80ba0ea47be84e70416163a24ecf611d4a082c31a849c88d30a1c2808264866f11a419b843a8bab192446943cf819202ac11a42c3879e0b0a2b8c56f0ae22072096cd3903aa35f208cc12d023111c6238863e84b70d4c12d45278a4e19a22e9c2370fd5174653089348b7f0bbc11f42e7846e165417345b5846e05f22d5c939098a22f2063c93f10de031c499435b918622fc42d88d306b62342278cc3f1a310d065e284f1025d0ca61a0832910c1165e3178206873f0e7c155405b80b630bc0f18bda8b1f08ac34b842c86870d0c4f745438b261a8a23cc54308f105d678d8174856711b415943e99c7a0fa206cc42101b10c1e1838b6a8abf024c77f43118aae0c42114c55f0451162604086608a6f1c6c002876081eb065c07a405985e6016223cc67711e10f5632b83d4871f06241c741759f4a05d21dfcf93077d0b060cd82c082af11e40ab42578cc61f3206cc0d904ad12a6254898a89ff361c1088c628977148c09781dd19250d0e45484bb10b10cd67ec8bd286570cac4604071868201c41948894865f24fc25c886e860f0cd41948343138d08c611885e88517217445e832f11bd0a2609784ff03ca2f1213ec0711322174c49a422984523a4a13dc227047509e6144827904f61ae463f427b84fa09ec645428985160c1c68b828918f90606327818089fb1edc18d427984fe09e41408cba85c3376c6e985ed1bb10b6617082d9105911660698258864311641908ee319090c9679b87f3106a0c943fe417782ee199c7194459996e19b468e44379c6610342c183ae816b103c4db80b487d7334471384371c3509161f582451a5a13f469540d588b2115c06a452d86ca1edc3c7452786ca096224bc021092e1f3a263c52d1595) (ReplayFast.packedGroup 6 0x393c01b8e5700d200b40c1804e830b145c540417d8a163f020bcc1791b6605f41e98bfe82fb05e46d983c71fca36b20bcc1790b2610e20bccdaf076636b46d78f7b077a2ffa0b6c001047101a6000806882c335e400d4099801202647904157806e2e2c72786e302dd01c60be8070828f124c00c81ba8287006c11e405980b20b3a09ec5230909004e38d800b002628bc35f412f88b60f8a096c88d0bd2161c3c4897e825717e40de4127935e08a402541218c260a4208cc37d006503ee174818b01ad020e2a9808281ef1fa4675812c819308446c2407782d6049403b40c5806217ba061c2b901ad020e0ac8083017503062be8f12817f000411f40bd8c3e175c2ec8338817721f400287f081573c8420c40a39d2638ca04cc55b0a2a3ab40048a6f01323b942ca8d79141a0da42c9857d000e028c18981f90575028e6bc8369014605f40388a9481333bcc04ac0010b7d024654d848d03a5023e005801300d1013602680b8811311544eb408791b60cd410a874c8107020c09e844c810732dc63281391bd9019e22c80d7024a18cc014831a80cb0ab4346835a802f061400b400f8736277c1a3889e801b3eac4b14001846e003c04380c30112021c0338065000206240d1800d1ea60d3c05f8235043212bc27b87510d92132471780190106023c4748414811f10541ce8d79106500360438065031200040338089000a00341ce8d7911d20e6427084e509ee1afc1f980bf0d921324717843701ae0e52006c0fd010e02fc03281890002019c0d18089000a023c08880f30019023e043806700ca000408086c9028e13dc1b881b70e3d0226043800101fe022405d80c10286028a044c08701fe00040c4808905de02fc11a81bf0065022604380650312000403381a301fe042c05f8377006613dc1b884ed09ca0cfc1ce8acb0fc1021e00080891d66021c1b68fc702c102260008089068a062400282ef066e025404c808f015602444828103018a08d4093823113c502ae04482ef000203dc19b408981560224043c0011d66044c04384ed1739022605580010312022404a808f01223a2c06480a30312000404480950156023c0488103017a031413787130242049c32180fb08fa0bd4176841f046a116404b820a81f700040d580991e5e00147da8733089e12641fb899c819306240008089012a02ac04780c9012102ae00080ab01ef02647e340c982061b32055c1890192022426840918e223d8c32040898002062406480890491021e000818901ed000611b8001001f00142214001801e019c3678000801b1f8415683ae800300340008189022203cc076800f00ce019400287e101860ebc4c984c709ba13b424b8570801b003c000818901fe003417282ef01220864055835f095e046404b80870fc235e41ce84dd09be138428b8eb910da08ac332835505510246053800c80ef21b4115400d801e00340338001045a19cc10c84af01fe0d7c08c80ab0002021c2078ea505260cfc1b0400d8122003c061800f1ae603fc16680670002062400280bf006608d428082e901463d9c08c81fb08b200342a986cf078a30fc28c400d8afe007403b81b9001a35ea053c2ef0469024617a8234810f2d4c26e899316a619ac27384e9010e0b4a007c0010226062400782ef079e03a4053400f8002062476680a3014e003c01f8f2f01221c42007c001001d029e00082ba81130ddc1e7407187820eba037c081060213ca02cc52105b60b444dc40018002283400080bf00e2001411b827d0312000411b807108fa040402c87170b0a06cc03380650256042c00280fb00de08b4197867900ca062434784250fce05b419687b10b5501be000806700ca016438b812b046e1b24038800501120cbc085846d00de09e40d4408980ce262202cc001017e00045068001046e1b24038810b00ce019400280150256016411680450112183c0248f1b02ca029a044c07100b206240008237020219e423e80150b0a06cc0ab806700ca04ac08580050d9e0cbc097868f084a0cb40b6808880b30624000823700e211f4080801500ce0194364810b000a08d40bc860f20b23c1c052805904f2268a0bcc001018600540ab8101046e1614033806502561b2426080a5064637cc63481e71971055e29c8001046e01c4080810b00ce01940c48005025616140ab822d008a19e41ab838302ca0cbc0b6c68f065a0a9a0abc189000208dc038847d020216140d9806700ca1b24085800501f613040528157065e0aaa0abc10b065e09e40db89a681f703ec000413f939607543ee413b992a35dc21a8d70814f0ac41ab407987b2246a038c001000a042c080847f00f201c42bf854d017e08dc00a858512d6029c0688d7909820fda053c0050002042c080847f00f201c42bf8015017e233c11b85850a9a21ec260812c80f302fc7b4819700ca161403c81d1120a13a4299808708d501e67b481970312395403c80d3071e1a82038c001002a28340384015802a14da038c001018601c405f823702160b2c002810100ce019409580a70d9600142a6806702761b3c262843d010d04ee0028189045a07ec2c2854d01f604fc145813b06ae3fb209fc2a71f4207c209dc54d08b21ec424c40fb80ce1b3a053c001046e02fc364800502161b2c002854d0312246c1ec843d0562035c044ca9d134d01c600080bf0216)))) (q (q (ReplayFast.packedGroup 6 0x5ac0fe808f021608d41bb82ef0dca1e1412e831500d617dc0dc80c681c3160c719817102c6102c1d1847f0221037e18282aa81bb1cfc20182488147160c27381c30145036612183ea817302e406c8cc48173037c06e80e71942037c05c84d101be03740738eef01c2001c000850d1092151423e83f5086d039e06f80b917960f4466940e19f36037e06f8fe51795037e1e98cd881bb164c66c80dd07a62f2a06ec0df00a6331c7f280dc81bf001406c84f51989037666280b9076a336206cc3c9078e2f2c66c80b981720004284859308a608e205ccf7b198a1e7c1d98cc6815b164c0008ba68123099c0bc407d9a1a0f1c68a407b82d6058c0a9406d9caa0b044df40638a22017429a83af08b60eb456681970c160adc0ae85a10d5a161c4db405792fe17a48048360809b15a41938338809308fc11a857d045500f61838063015a0cc419e89908027060c0008365024a004c026803d021e09bc088804f05ea181405f871b07ca15ec2be8e4f017100f6026801300021c6c024811301ce004c024803d022501260098057009a05c402481830ef6049400080ff1d7624ac310806d063a08ac3e483b880db004c02480ff125601b41a58621009a000438d823f0b3211e2036c0ff00021c6c4f6806d1e95015e024804d00260d3482482f316120aaa024c04d002604941b2818300021844089804900fa3d4a024c04d0306004c308811102261dec0b8850b024a0d94000871b095600d420d85cb107e15840248e4f0afa0822026c01303061dec1b2804d0222044c2b286231d4205c402b807b01223d4c33b817b14cd033e0ea81e3027502460c180130ef601343118ea1022205c402b811300f6061c05f407b80021c6c036c0370d8e2d9202bc1251dd601b2026c013024a013407f826f00ae01ec21f831d0632087c280407b80ae013407f826f024a0d94300860d01221e1403d879b05e6299a03dc07b024d02460268001030604941b2807d806e05ba02bc00100260bd438d805709de13842d288230cee02fa02bc183009a0004009877b05e6023c12e404d80ae0bcc026405785ea000411f80130c8e10fc83180ed05ea0bcc0c1877b024a19dc293831d046a080c3e08513057501361b280fc807b0bd405f401f800208ea009c05708fa04941b2818300020364026801f002600f42ce84bf069618e479486c107ce0fb478383a10f1e095c103823e807b0004026803d1e0e1f2402b80130306013401e84bf0c72000423e801f1e520e1478380d9024a0d94048807d05da03c4803850302cd0246000871b09c21694071876d081207e203ec36500ae004c0c1804d007a12fc31c8f07000211f400f8f2908823bac3a780d70812012c00081bb047500f60098057097e013423e812503060d943e5858309d225fc0b2800100ae007c38d86391e5212941d0878f07ce038406b81a1069a3d4c01e82aa802700040c1847d00ae013400f812506ca054c2dc8155110a004c7b0834b00fa02444bf87cb02ca2962048c0010e92060c009847d0e363c1c06e8e710cb6139c23b855d200e024406740dd8e9210dc205889304f501f67b080dd01be091c03e40df95ce083432c8e71081503761b28fa90f95007e09283650842007c009841f1d5e18e43f18f1109d21f2c220401f88420d9400f84bf09120c74207807d0f960f2c2738e93086d01f620582290819013602b847d0306000403e842101ba01342ce40dd884204940a980130e92107c1d586390fc61104788404d80fa03740b8847d0842015c000812506ca060c00f831d08520a8c3c78eb3043e013206ec47d00ae0d940c18fc50f5101f602b80d9024a0d940c1807d01c21b2426480ed01be0d94092845d06960d340a184bf0c723ca471e8fc501b9050e0928885152901f602b800101b211f40928365030605c403e8153110a1d2435283ab006e2a5203ec057097e01f479440df82aa0fa479484be81b3000430a81b301b1033e000814280af060c000871b00ae03843638187019e036638d80df047d033e000871b0306015c07086c7030e04941b281f91ea6033c11f406d89560c7202bc00100ae02dc3e4800100da015c05b81b3047501b602b8677036602dc1994057824a0d940c1805702a6055404d8093069603640a78365000201b4268804f134a0132036c67708fa000438d8607046a02cc2be8223075615a4036414f8002186c0ab84d081b300040c1812500ae05541a5823e80af000402b834b047e11f425e8057029e3e0406c80010e36159c2b4862f0cee0d341a5817106ca03f42c983b70c3e0c140858a1b16760ad411a40df8c060b1206cc889083a107c06c84ef09c2074c3e0868c80af060c092815100ae11f405983ab1e9a037c0008183024a054404d83650379037e08581e680af060c092815101263d340b883650002037c026805709a2079e30d8a9483a7107406c84ef1d2506fe4e689d28377175c2ec865706ca11f419c84c303ea12fc0c187cb0376261423e85d90c0e00042eb8339097e0d9432b84c3030607d43e581bb0fc619dc0d985dd069a037406b800b037b05bc26841bb8ab6110477281f283670bd439641ab862e3382061c0e3018506a628787868347195411c419b9d42159423a4199a0a23f142aa8f7f01531444054419382e21a9401b8f1c83131f845a982ba812325fc783809080d3) (q (ReplayFast.packedGroup 6 0x62c7b14237840208ce78981c30d9508c60e18f7e837f03942a5411f8cae047c163413f875e101c0d1407380e6039a09cc1db0755033e0798e5a812b033c04a8ccb0171045e13b8117017209cc0bc411784ea1c92067c09507d602e42178cc880e700041e3810b141a033c08b8e4f0726272c03984550de6210a039ca0d021601cc03a8993159606fc273806901ee0fbc22381390ede228a067c393141a042c1e383b3027e033c4c98acb098e1374273853100d2101c0f9806f0b2a39b2067c3c70726115442180cf185506fe4c98acb09ce01a4248840703e504fe09f8d7480eb01d428340e793a606fc0734075846207540f18c5080e73974039807503e508c662281dd1875059e11b8166845b08dc2db4229846e09f210fc2370721086e11b86dc842f08dc2144193846e064a038c23700e104be11b812e833308dc0cc40a9846e02a20cdc2370335051e11b8146818708dc0614067846e019a109c237057d082e11b845881ab08dc06a4209846e0b4a0a1c237028506c611b81b083df08dc0f74207846e1a9209dc2370275081611b842a840708dc3ea40d3846e034a100c23709f507f611b848683f708dc23a41f9846e1fb20fbc237049d07d611b87da83e708dc36441f1846e17920f3c2370f7903d611b80f481fb08dc07e4027846e009a0edc2370795074e11b83c0839308dc1db41c3846e0e820dec237071106ee11b82b6836708dc13841af846e09020d4c23703f1069e11b81f6832308dc0c8418f846e063a0bdc23702f505be11b816e834708dc71740e5846e0392071c23701c5013e11b804e809708dc0254033846e00ca0d0c2251fc5065602981fc830f1a148274177895212b4241412d888e04b20b2c2810171004e0098ed702ca298a009c013008a05da0baca670e75004e0b285dd002608dc33c836702ca41e407e84248027017c009835282cb08dc0b28ed705da061c0c5804516660a542128175045e0e420c3c2370bba094c76b82ed00021c6c05f8677030e0a5c0ca418782ca061c0e48234830f061c76b80bf02ca2f8c33b80010e36094c2e081af0581065630f82b70be90036191800c830f3b5c14a81778bba0bb4000823f0b26081a006c0bb05ae00320abc9e3000a21020aac23702ad005e1548017054904d6783823482670184089412d888a02e208cc2370231046e00b8ef2822f046c64740d9802e35ca053c489048d026648282350092052c7bb409581b2090c22484311c39022617f83bb0566111c71340799ffe1f8200bc01705320a3c7768a0d013235e400080790112164c7da8bf71de2084c05d896906c60bec40d40898532005c04c8d79141a01e428a8eed1d5a001c000823f02ee0bc47da8089017610ec0aa8bba8113092404a40799af20a741478299030e145400b8eed141a0264756800700020224178811702ee2ee40538c17181a112c03c41178532061c00b8eed141a35e42c98bb91f6a029e09b83c7176902265d48237047e08d42c9858d0b2a029c391808907f20c54187816b0ea9029e11a82370cae1c0c2f485e51529022611f8593026a0c947da40178532145404480171dda3ab457f8007049235e403080f91f5241141d686c2802f3bb414c8089002e145404c8ead000e060c06e80950b1a165417780490e06054426d4095855a15b411c823f05c6160200bceed0112018414c801681130a6404c80891af2018428a80950b260aec54a82ef046e08d402b845b115e0eda04ac0010a2a02242b785590aae069c7c68ead000e0a6404c8d7900c20aec54a8239047e08dc1bf812d0759022614c8d790132022410d84e9012a159c756800b0012001c0308515032a164c2c68595046e0aec54a8071075a18c409980a7016e07e2044c0951af20a6404c8061067202242c98a950a6a17a40534089812a159c83c81a1012a0ce40ca8515035e00146bc8ead000e0a64030828f053a3ed415d8a950756092c04481a308da0b3417782f30df6045a0d1c46d00c20b341a082ef0f5d06866bc80950a2a1e2c03083390a6a2a520c3c187141a3ab402080259f6e0f4c01241879f7e0a6417880990b2614940d485cc82ef15341788e4282cf0af43e3415584262fe20a8c4e904a60742066c0cd0b3626c207dc2ef01f5047e32e811e80ab0154348414f8ab63b920a1c6bd0fa904ee28b85c8824f15a427c411f8b5a097a08ec5290d150466214820881db047c4a0894e8133026475640e1a0463fa2064c0c909e20f1c06340c9819230fc1078215078e3172064cfed078e13fa063cc4519f6084c7f640b181923452051c46708ca14c41d6402b817600ac25c896e80ff0c7c0ac84d480fb08dc772821d090216ec11a807f057a0462012cbc9078e2f0a011c023013a0092034c4dd073a139c26e856d014601a42c18e330162058c20583a30a5214d408e8177081e13b427484e709ba1654739838b0d46165c2368fa91cae10142e581db04c6395c11a81a3053e0a5435a80e1018e01f44e980e78bd634aa03ec07d1472033c379407d80fa341c0738d30818f031c03e89131a0e34ac073cc89055e33b2070c3c7037d031e315850704221e02034c58308160474051853102ee103c27482390b2a01a42c1840b07460e9c2ca836f02ee139c26e8573080a12f4009842a8147160c71980b108160e8c1d38535023a103c27480a301c2) (ReplayFast.packedGroup 6 0x25c0298eb10c6601c2027c05102160b2a01ec6db00a204cc002808f0b2a16340018235043212bc0858a0d0026035401e84ef09c2038c02786df054e0be402c8523104d00f60998005011e035436d80510202041c2ca800302162834009803d018204ac23f80bd097d03062ca8005046a11b432b85570e7618ec38781bb0092129c26084bf01ba0d3418282f900b204f201ec133000a023c06a86db094e01442ca858d0006042c506801308da030423e89bf025618e40d382a705f2096c01e835306521212060c051026616540858a0d0026030423f412b82660724028810b141a178c19c829a81ab16542c6818f08460a741014051826600140018235044607cc2c6810b00a2165400981fb1c9e1204083808f01aa11fc095840f1e0e052c82685590daa01b42b4806e82573494095824f07aa079a06ac0d508fd04ce00180be823f0c1415340038216000a068c26b050631ea025c26f0522078c133404782fa011c0f181dd18f1011e64481d51929000e0258593045e03441bd8a0d0026000c02380c1817a0a6a001cfe5009616342c9822f01a2283400980c108fe047c7b3813300e612ec0018698826716342c98001011e2834099411f81a2012c23f8fe50002055438d8101023e0b2a099c37b0266069c1a4852682670a9c3d888028183000440780c101a20dec025822f0b2611fc7f2858d00020554047871b02022834009811f0d5601cc07b808b06960d241388176823f08bc1bd8051039e072c78c85a90aae1f0c26e8fa91d12104c14240c181a2012c117859308fe3f940808001141a004c0608fa91e3201ca060c58d0b2608bc047837b0e36159c2b481810b6a0304188846b035a022a060c34b02c9022e0d382a70f62209a025c0d1043e05d408081070002004c0998239011e0dec025834b023e1094060873b0a4e022c2e2831c823f047c41441758ab63b9413d411f81f228344108811022a067c782840f048e0fe4689827d1a71012e11c81151e0e02dc2c380970daa047c02540b9817205e4134811682670004068808f06f6283400982a704ea0d2421e8261084a000407c823902ea0bf41fc813282eb103c42441338002023c21e826101f208e40aa84050ab211fc16585e70342088c025861703e503460008a0d00261954099404f8b26165a026c51101dd004e288823703321634002871b0ace042c28880130dbe040408380d1030e013c0478e4f05ce182c2ff847d038606cc0bd804d02ea264c029819707ba0a7c1024197800a1c6c2ca829707f60fe41998069202e12743b78f61071a3dca034c14b1e0e14c40dd404f802603440c3804f032e0ce47bf80690151065e2cf8240809f041c0c3801300a6013c0cb859f0b42151a0cbc0050e360ce402689d703fd02a6295863680270144288810b032e090c009864d0461004e02883db0a22042c0cb824311d202a415185ff0386004c0318f671e0e088c0f98589005a22ec20240a980a214440858197048602a20cbc19709d20a940e842a9887a03e41568416854b13bc2d2889c8547171c0a885c2815314442b980a9110d0a76245845703910a6e002807310150a66002880a852f05ec8204293959625fc00d4291939234f2147c0011025090e121852e8517044c7bd862284ff0ddc48f41218a2e04820cec7d912f9059631c84c080b3067408b81651a660162136c677017904b607e88228123024409642158afa15ec742420f8136010a063cfed018e083c10a8c5c808b3f9450680450a3d04ce13c82ab10510456000884881df0e7c2e3407987be14ea022c10b0251003e23d800e8073062c32a8045007204cc089818b000209fa01cc655008a000401c80ef0a9a01e2077c18b022a39dc0778d7904d901e628d807884ff057c0b740398072044a099c13302260f840af854d0076068c49087e112fe0f140734133808a195408981330316000412e854d05163ffc4bf803904fd0a2e11c8f07109109fe7fb881084430a5450342178c263dfa078c0f116b906ee0dd8ee5042e29bc1108899006506fe2c98fc881230b3404888d8826704cc0df8dc282673944099839d180d06fe4ed8133180e06fc7bd8dc2837f39442c98ff90766372a072c5491d1203920d7c1af037d09f664385ed1a75030e13180c304f102461408090801f003c18140c584f20aac062882a84ef1bec5a241d7870e0b640eb40eb860a03aa13ac593043d09c61ab8b9f0c72128c79141d7902620f416a883082fb05f461b827504e105f613b827519520f4c6588d7918fa164c28683d1077a1e1c6578cab191e14a40eb817d0172141434f868d193109de13b8bbe84eb09dc5df83c704ea32c213dc88f03e509de13b85091ef6164c7fc8ca9076632aa13bccb11fca0f1c65442758b26018410f811284e71634173427181d232a2124c249098503d629a805d01e9051e24a81468233156c08c415f82be279a137cd591bb907666a581d91b41099e0ee8cee81831a3c28880c084bf062c078898e84bb03cc08840478c3e1cec2ee804684af001438d849684a719c42fd424f836211fa125c4551125092647b84c0848f1dfc25c84ad10a9059613f8164830f183c0c341cf805e073a121c219095e0dca096cddb1a2609d46cf408985660bfc044812d19a107ee39d81fa80e70e6403942418b42072211ec33d106d030e06184728477))) (q (q (ReplayFast.packedGroup 6 0x207c406884d06d61b143548701004e01d417282f3109614fc23d8731105d009e0308ec303d207b40da83c71fca153a00bc00110923bf4000802107ea005a010c001108a1654000884502ae3c547e28fa9108600842bd871b004e00a42ac9041001208d43848089014e15aa014c0090045009e000884502160032010c57b016a0154208805d120a25fc4db87030426013c0a381a908c5006624784010031005e08d871b109208e411f840f016e0ddc1fc83fb087a0aa417780fb08e620a2007c0f9000a210a006c017001e00840048085004e04c41aa800d0b263ed2013c00f010202142ac8e9b02d6046c010800900021c6c1f88593142a15ec0218411004e0d643c980a505ca0e9c04c4027810a28540218173010215641f88027001a3ed2013c16b0af610442b4855101960e9c296847e802f003c74d80170b2a16340bd8216802f003c0b59045023600042c980270f26156c436830d002e0272013c00f02d6411400480010b1a01246928755001e3a6c236816b0236008400482cd000203a40429045004e03b4014831f06aa0c2c40688371096023429f86c50e0207242e7825280531df413b8451103d009e010800905e60d64018877c801f009c00785931e2a0aea013c009001e06a40e081568047103c11a400f804e164c08d8021001200040078109035208d42ca858d029e088c05b80af016618b441b881f004600a47bb81390152115442586750a7e01f40198245004a123c39982891d9a0a3413f8211033e1fdc1b188470cfe0332019c08507fa388424f81768053039c07680e904221ce2007c2bb07fa02140748f1d0ad2159c08d8021001216542c680290066014435080830efa00c4179800e8067036c2658e2080530aec1fe80850236000438d8ecd06aa0bcc78080290d42012406d8e21061216d4502402980021c6c0f58c25140a133a013c5930002009c78e82bb010a41144064027801208d40d480b700022032010c0090042009c09a8156804f00840138029007d00b623985950b1a038c0e24029824a159c4368009030600a403980070d9d009e00081830e36164c013803303521b1c56983fd0575009e2c68595001208d408d8183029e088c01380e3031e011c2c740278042002411a8223004e3c740598f070b26163419c80a908fd009e2c9858d0b2a15a42b380010e3606040d882548043046c0c1800900021c6c01385670ad208d42ca858d006e076c038802d02e23c740a7906d01ba02bc02b84550042011e107809b07fa054a010c0210b1e1ed41828352805b060c0d1802d027100de0b5812300ee1a8407a8085041d00b6822803307f20fec5694027801208d42ca858d03063f147d4803707620ea4013906308b600b201bc183081e1564715802b83b604fa014c0e907fa00763b881528033006404340118cee04b2004c777003a00dc0c5837705de19ec17480090aea000417a881708e6012c64b80bb045e0734008810b08da0b342c9802b0baa0a3a00ec0110206042c01b82ef001215d41bb822f03160464043859300330f4c063401185de00242ba822f06ee19ec17a818b00021c6c014801d0e22043c78e8011003201642c6859300de030c472868101b500760c582f505de0ddc0048575003a00dc117867b0002393c0b785f702d616340618680803b000400e402985de00242ba837705ea000400e803705de00242ba822f06ee19ec17a818b000216342c98029021e3c7402c80c30d02036c401402986ee0e64014403785de00242ba822f06ee0ba417a818b000200dc049875d01421d2402381cb00ce11cc340810111c5024e01b82ef001215d41bb82e90316000404980d50ca6292c3a58e4100de0b0c04ec4731049024e000871b0d8e024c8318fff013e00fe2c980e6806f0bbc004822f06ee0ba40c5800102060644103809d01ba00040c8809d0aea019c239903d208a2092015cfd10e7211a414381370356077c5de400986ee0bbc17a80010012036401b810b007600a4015801d902e0074190402b85ea0bbc0154029845e00a2015c67b0b1a07d2014c0d90b260efc0644009823600a400583770cf60bbc17482f50002010c004858d0a4e04ec2394009845e010c00381cb0012164c7c08159100602ac0158e20805308bc17480070396002c1bb867b05de0004776803f005208ec2c685930a4e1ddc2398803104e0d044128143049500a6776822f05d2001c0e5800b06ee0bbc17a818b000211fc0358e9b1e3a00a416181b9100604062c980da8097012c0de40e78fc2000c54a404b84b2012c10540d58436395a068c56302fd030633c8c9e817b14a476540b98292078c0f08bba812f045c05c828101a1022e207816c80fb135c1324075901a20940cf881e80e705ac000823f009216542c6870302a200b2037c57b04ad01660b4816680a3156c03e40478002011a01ec6570079013e0fe806e8097001410a404782c6064a01ec64f025d004e1ac811f06a9000e001801300021892009ca0d00a2004c001810b00b2012c01e80f70266001402384490b2a163403980bd0ad2159c11a8107012e01d4027808f043212bc7f2847f05ba01fc04580e70b6a04a4376830503b233f202cc0030266041c028804f0202016204bce4f011e00dc72b816f0a7a10b202cc595000a163411a8219095e0a642b38569101a103c78385e900d2) (ReplayFast.packedGroup 6 0x44004821f137612c41418024802b001408a40118012044c001c015000a10f40018a0d001200440c1811101e203f404b802e8023001408a8037002a004400e8357000e3c0c0bb4011803a00dc00a800500060ab421e81bf06b20d5c00886ef06f228340048033105602440788110803b001415681bf000e0fe4045803480230de400280090c460bac37e8b23002208340b584eb02d9005600f80150026000c00e856a803f0014006401d802a000c00e4015800a0454156843d006e001c2888b23005a0054207801f06f607e434e86ca803b0074002825f017d00760028a0d0012007405f4037800a02fc0048003007100d6001800707fa0622019c2e10bb638a42f88e24804f00140134015802a01e2000c001104100c60008048805f0004414402d802a4102015c001107500a600087fa8047000442b40218002216200dc1d10bce094200cc001000a08fa009c005001f0004014400781f200162c9800f01ce16542c6800f0036021444985691fca03a42c98005001235e400380e30672004c117881f101a2f3401786f100420064136884b05be20941558379200e073200cc0071fca088400c4013803616542c685691af2001c071800f010a224c1fe8fe50b26159c0028235004616c47bf87c10c52004c0214023846a16542c68d79000e038c0078085112603a4002800904da008c40f880d179a08740104023801e08d4093800503ad006e2c9800f1e2a039a00bca451c2e0f34456400f8b2600240078d25005a00140b08bcd1019004e00b884c801f004c001857b003625fc29a80090b2a241403685150ad23954071801308b60724002871b0d420a5c0428559006a16a400780eb17c609e40188032801f1c9c0db800e803715ec2ca8013000a1c6c004801b02c2144c7c08f1507ea001c2b390450046038c0b5816302e20574015803d07020b241d183050b4e1a0a01ac013001214242c881af017a155c0fb819d120a006c0b08006806300242ac85730a2a05040a28030806715642b98515120a00145f18802805b000c009c0130b2600240898a0d032a19544f6802d0aee0134062402d80260024089819513da1954506802d15960024002871b09ce150c2c980ef018900b600484dd0a260a4a00bc23d103d004e2c980050012044c5068fe50b1a165400b8623005a023c009806b04061e942b5880e8027002400280330226057c1f0802d0dc21564029871b002603cc06781a30412028c124818b09ba15a40a68098806700b42ca80090226014c1f0904503e2264c32b80131d3d00b600485a9022614d475c86d50059005e2ca858d0012044c0298593000a1c6c00b81b50a6a26dc0cd83d7052e103c3a040178012044c0298a0d0b26001438d8273128a150c2bb84d90ace1564011801700120a543ad834f0986063407b846f0b4500b60898535049a3ae2009c0090226164c22f802d09d200244a28a0d04ba062c0c18f7f0012004c0e4402d8012001438d8113141a09745a981630316060c822835506b241543258048805700ac0ae40299af20bf428980f907fa00a42008f13109201ec71940298e36001c014884901f20ff421e85131ffa3c4c17e853b1c66266408e81a502e23e8410f84d2805303e41fe85131ffa3c4c17e802902ee26641a1402981f21b3c1fe8009007600d2010c029004202c40f283c31a1d00a65d88bf304222f42003c0290012001c1538033000a209478a83f50a2641141ce800909a100a60008009006e001e02080290b1a165401f86751f0223a4799800702f63c5419c802d00c6070c3148567010a0c7c002871b0b62144c0048043045e22740e540438b1a102c2c980050012203441b805b109a1334337402d810a164c2c68009005a02a2020c0290b2a16340bd80050e3600241cb85670a863dfa01fc02900120a842c68595007d00a62898009073a080478980290d9500ce004809704c6162c131858d0b2a00cc01fc17b14cd00ce00480968057074c29d400b801600043678041007600ac0198037854e025c41440338066044c10081c28067197c328868f0a2e174a015c6cf007609d4089400b80123f947c080010e36043475f800b02a61b1c442400b9f0200cc23e842109a23afc803803701a6002c6bc800102ee00d4286861500563bdc01f80df0a4d00fe28686151dee06ba01bc4a11ec216b4116400b806611f42108d791f02000413a81211e6616940c288e9021a401c0058ad304c23d840bb803580b62042019c0330a2e1694832803311d2044a019c28b0ef63e04179815b012a0032016c4d11c6500ae286854d0c2a0392014c1c30225009e10085110465008605c861c803b0aac15383491f2d005e01a85430b1500461f080d6801b000442840098042009c1fc83fb07ea005c2b38001001200340858e4f003a00441798029101a0fc441b884b0ede16542c6867501121fdc426847b144d00a600680ff020a0004004871b0af6400c0038028802302b4000871b0042005c2b4800d0216159c00e800900220bda00ec001002e00340858021004e0fe41fa80ad05ca0bb42e38089104e0fe42b483f505da0004006810b05ca0fec00485c7011201fc38d85670bc20414047811b003a017c407802d008900a62ca857b0ad2159c19980691e0e052c01580d100e1009e00b800d002e02b408d8001059a042c0048023106e)) (q (ReplayFast.packedGroup 3 0x9c258846d000e00140048029001a008476a85b3005603040114001800a0002003c013000a0024003834d024a019428885150555001e002816d0026001c00a840300320d3c00180090d7500560038017002a088c1128003000a0ab4009800b0012007400f85090a2a083c0128411074a157c00d40259a4a039a00fc003000a15b43c385590ea900762008159069e006200bc0050d1a144c07040158026002400a8651044e40740184015800a004c115816b110602fa005c0130006006400a80050012004423f867920420a7c0c584c102ee08a40f7800b002d0056002816d000e3c1400a401380260014017800301fa) (ReplayFast.packedGroup 0 0xe38005001e004400580030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25367 : (runProg 6 (evenMask 217) (s25367,get4 s25367 0) p25367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h74 h76 h84 h86 h88 h104 h106 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u39 := (R u48 (R u40 (R u36 Z2035 36) 40) 48)
  have u38 := (R u48 (R u40 (R u36 Z2041 36) 40) 48)
  have u56 := (R u48 (R u40 (R u36 Z2047 36) 40) 48)
  have u8 := (R u48 (R u40 (R u36 Z2048 36) 40) 48)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25367 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4769 u8 8) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1063,(R (R (R Z5851 u56 56) u106 106) u126 126),Z1063,Z1063⟩,⟨(R u118 Z1969 118),Z6818,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3101,Z7754,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5087 u86 86) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1303,(R Z6134 u74 74),Z1303,Z1303⟩,⟨Z2295,(R Z7043 u74 74),Z2295,Z2295⟩,Z3321⟩,⟨⟨(R u76 Z600 76),(R (R Z5261 u84 84) u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1478,Z6330,Z1478,Z1478⟩,⟨(R u49 Z2545 49),Z7217,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3860⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5424 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1655,Z6616,Z1655,Z1655⟩,⟨(R u127 Z2847 127),Z7423,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4278 u38 38) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4796 u8 8) u56 56) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1159 88),Z5984,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),Z6845,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3120,Z7839,Z3120,Z3120⟩⟩,⟨⟨(R Z297 u86 86),(R Z5147 u126 126),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1335 u74 74),Z6182,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2344,(R Z7102 u74 74),Z2344,Z2344⟩,Z3493⟩,⟨⟨(R u79 Z645 79),(R Z5301 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,Z6436,Z1501,Z1501⟩,⟨(R u49 Z2598 49),Z7245,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R Z3990 u8 8)⟩,⟨⟨Z876,(R (R Z5559 u39 39) u106 106),Z876,Z876⟩,⟨Z1765,Z6698,Z1765,Z1765⟩,⟨(R u113 Z2943 113),Z7575,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4868 u8 8) u38 38) u39 39),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,Z6034,Z1235,Z1235⟩,⟨Z2151,Z6912,Z2151,Z2151⟩,Z3200⟩,⟨⟨Z390,(R (R Z5196 u84 84) u86 86),Z390,Z390⟩,⟨Z1382,Z6220,Z1382,Z1382⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R Z7133 u74 74),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,Z3614⟩,⟨⟨Z695,(R Z5340 u86 86),Z695,Z695⟩,⟨Z1517,Z6494,Z1517,Z1517⟩,⟨Z2678,Z7295,Z2678,Z2678⟩,(R Z4158 u39 39)⟩,⟨⟨Z935,(R Z5636 u106 106),Z935,Z935⟩,⟨(R u36 Z1827 36),(R Z6737 u74 74),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z3006,Z7646,Z3006,Z3006⟩,Z4494⟩⟩,⟨⟨⟨Z141,(R Z5061 u84 84),Z141,Z141⟩,⟨Z1287,Z6090,Z1287,Z1287⟩,⟨Z2235,Z6979,Z2235,Z2235⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z480 u12 12),(R Z5224 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1412,Z6270,Z1412,Z1412⟩,⟨(R u113 Z2527 113),Z7177,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3735⟩,⟨⟨(R u79 Z743 79),(R Z5371 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6550,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),Z7348,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R (R Z4242 u56 56) u84 84)⟩,⟨⟨Z984,(R (R (R Z5789 u38 38) u39 39) u106 106),Z984,Z984⟩,⟨Z1901,Z6764,Z1901,Z1901⟩,⟨(R u127 Z3057 127),Z7692,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4773 u8 8) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),(R Z5862 u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2019,Z6825,Z2019,Z2019⟩,⟨Z3108,Z7759,Z3108,Z3108⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5103,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1307,(R Z6148 u74 74),Z1307,Z1307⟩,⟨Z2326,(R Z7050 u74 74),Z2326,Z2326⟩,Z3376⟩,⟨⟨(R u76 Z610 76),(R (R (R Z5278 u38 38) u84 84) u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1482,Z6346,Z1482,Z1482⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7226,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3866⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5463 u126 126),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2855,Z7439,Z2855,Z2855⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4823 u8 8) u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1171,Z5992,Z1171,Z1171⟩,⟨Z2139,Z6853,Z2139,Z2139⟩,⟨Z3124,Z7850,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5169 u39 39) u56 56),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1339 u74 74),Z6190,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u48 Z2349 48),(R Z7108 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3510⟩,⟨⟨(R u79 Z656 79),(R Z5314 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,Z6450,Z1505,Z1505⟩,⟨(R u113 Z2623 113),Z7252,(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R Z4002 u8 8)⟩,⟨⟨Z889,(R Z5570 u106 106),Z889,Z889⟩,⟨(R Z1812 u100 100),(R Z6713 u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2953 113),Z7587,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4880 u8 8) u39 39) u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1256,Z6050,Z1256,Z1256⟩,⟨Z2155,Z6919,Z2155,Z2155⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1392,Z6232,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7158 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3619⟩,⟨⟨Z711,(R Z5350 u86 86),Z711,Z711⟩,⟨Z1527,Z6510,Z1527,Z1527⟩,⟨(R (R Z2696 u84 84) u100 100),Z7306,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,(R Z4186 u126 126)⟩,⟨⟨Z961,(R (R Z5679 u38 38) u126 126),Z961,Z961⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6745 u74 74),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z3015 u106 106),Z7654,(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z4524 u39 39)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5070 u56 56) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1291,(R Z6104 u74 74),Z1291,Z1291⟩,⟨Z2240,Z6989,Z2240,Z2240⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z485 u12 12),(R Z5229 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1426 76),Z6278,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2531 113),Z7183,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3760⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5394 u39 39) u56 56) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6558,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 Z2791 118),Z7353,(R u118 Z2791 118),(R u118 Z2791 118)⟩,(R Z4254 u86 86)⟩,⟨⟨(R Z991 u24 24),(R (R Z5810 u38 38) u126 126),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1918,Z6770,Z1918,Z1918⟩,⟨Z3068,Z7700,Z3068,Z3068⟩,(R Z4700 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4781 u8 8) u56 56) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,Z5962,Z1082,Z1082⟩,⟨(R Z2028 u104 104),Z6834,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3112,Z7765,Z3112,Z3112⟩⟩,⟨⟨Z277,(R Z5114 u126 126),Z277,Z277⟩,⟨Z1318,(R Z6156 u74 74),Z1318,Z1318⟩,⟨Z2330,(R Z7058 u74 74),Z2330,Z2330⟩,Z3415⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R (R (R Z5285 u39 39) u84 84) u106 106),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1492,Z6408,Z1492,Z1492⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7233,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5521,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6674,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2896 118),Z7448,(R u118 Z2896 118),(R u118 Z2896 118)⟩,(R (R Z4310 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4836 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1218 88),Z6008,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2143,Z6882,Z2143,Z2143⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5177 u106 106) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,Z6198,Z1356,Z1356⟩,⟨Z2355,(R Z7115 u74 74),Z2355,Z2355⟩,Z3553⟩,⟨⟨(R u79 Z660 79),(R Z5327 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,Z6460,Z1509,Z1509⟩,⟨(R u113 Z2634 113),Z7280,(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R Z4032 u8 8)⟩,⟨⟨(R Z914 u84 84),Z5587,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1817,Z6719,Z1817,Z1817⟩,⟨Z2965,Z7626,Z2965,Z2965⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4886 u8 8) u56 56) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1264,Z6062,Z1264,Z1264⟩,⟨(R Z2212 u47 47),Z6929,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5206 u84 84) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1396,Z6246,Z1396,Z1396⟩,⟨(R u49 Z2509 49),(R Z7163 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3639⟩,⟨⟨(R Z718 u74 74),(R (R Z5356 u86 86) u106 106),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1547 u86 86),Z6522,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2700,Z7332,Z2700,Z2700⟩,(R Z4194 u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z5729 u39 39) u56 56),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6752,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u63 Z3024 63),Z7677,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4544 u56 56)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5075 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1295,(R Z6118 u74 74),Z1295,Z1295⟩,⟨(R u48 (R u36 Z2247 36) 48),Z7004,(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5236 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1433,Z6290,Z1433,Z1433⟩,⟨(R u113 Z2535 113),Z7190,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3773⟩,⟨⟨(R u79 Z751 79),(R Z5406 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1629,Z6572,Z1629,Z1629⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z7359,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,(R Z4260 u86 86)⟩,⟨⟨Z1025,(R (R (R Z5822 u39 39) u106 106) u126 126),Z1025,Z1025⟩,⟨Z1923,Z6778,Z1923,Z1923⟩,⟨Z3087,Z7726,Z3087,Z3087⟩,(R (R Z4752 u8 8) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4786 u8 8) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,Z5972,Z1129,Z1129⟩,⟨Z2107,Z6839,Z2107,Z2107⟩,⟨Z3116,Z7795,Z3116,Z3116⟩⟩,⟨⟨Z288,(R Z5137 u126 126),Z288,Z288⟩,⟨Z1325,(R Z6168 u74 74),Z1325,Z1325⟩,⟨Z2340,(R Z7070 u74 74),Z2340,Z2340⟩,Z3456⟩,⟨⟨Z618,(R (R Z5292 u84 84) u106 106),Z618,Z618⟩,⟨Z1496,Z6426,Z1496,Z1496⟩,⟨(R u113 Z2576 113),Z7238,(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R Z3980 u8 8)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5540,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6686,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2920 49),Z7480,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4338 u39 39)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4852 u8 8) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6018,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2147,(R Z6896 u74 74),Z2147,Z2147⟩,(R u127 Z3166 127)⟩,⟨⟨Z349,(R Z5192 u126 126),Z349,Z349⟩,⟨Z1370,Z6212,Z1370,Z1370⟩,⟨(R u48 Z2364 48),(R Z7125 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3589⟩,⟨⟨Z689,(R (R Z5333 u86 86) u106 106),Z689,Z689⟩,⟨Z1513,Z6482,Z1513,Z1513⟩,⟨Z2647,Z7287,Z2647,Z2647⟩,Z4130⟩,⟨⟨Z923,(R Z5601 u106 106),Z923,Z923⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6727,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2984,Z7638,Z2984,Z2984⟩,(R Z4466 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4902 u8 8) u56 56) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1282,Z6078,Z1282,Z1282⟩,⟨Z2219,Z6941,Z2219,Z2219⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z450 65),(R Z5210 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,Z6256,Z1403,Z1403⟩,⟨(R u49 Z2518 49),(R Z7171 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3697⟩,⟨⟨(R Z722 u74 74),(R (R Z5365 u39 39) u86 86),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R (R Z1552 u86 86) u126 126),Z6534,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7339,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,(R (R Z4222 u39 39) u84 84)⟩,⟨⟨Z974,(R Z5736 u106 106),Z974,Z974⟩,⟨(R (R Z1894 u38 38) u39 39),Z6759,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u127 Z3049 127),Z7682,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4624 u39 39) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5082 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1299,(R Z6126 u74 74),Z1299,Z1299⟩,⟨(R u48 Z2254 48),(R Z7037 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5246 u84 84) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z6310,Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z7198,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3847⟩,⟨⟨(R u79 Z755 79),(R (R Z5417 u86 86) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u88 Z1646 88),Z6590,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 Z2837 127),Z7387,(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4266 u86 86)⟩,⟨⟨Z1038,(R Z5841 u106 106),Z1038,Z1038⟩,⟨(R u118 Z1958 118),Z6790,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3095,Z7736,Z3095,Z3095⟩,(R Z4763 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4770 u8 8) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1064,(R (R Z5852 u106 106) u126 126),Z1064,Z1064⟩,⟨(R u118 Z1970 118),Z6819,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3105,Z7755,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z239 65),Z5088,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,(R Z6136 u74 74),Z1304,Z1304⟩,⟨Z2300,(R Z7047 u74 74),Z2300,Z2300⟩,Z3325⟩,⟨⟨(R u76 Z601 76),(R (R Z5265 u56 56) u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1479,Z6334,Z1479,Z1479⟩,⟨(R u49 Z2549 49),Z7222,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3861⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5436 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6620,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),Z7424,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4282 u39 39) u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z4797 u8 8) u86 86),Z35,Z35⟩,⟨(R u88 Z1161 88),Z5986,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),Z6847,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3121,Z7841,Z3121,Z3121⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z5158 u38 38) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1336,Z6184,Z1336,Z1336⟩,⟨Z2345,(R Z7104 u74 74),Z2345,Z2345⟩,Z3495⟩,⟨⟨(R u79 Z646 79),(R (R Z5306 u84 84) u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,Z6440,Z1502,Z1502⟩,⟨(R u49 Z2610 49),Z7247,(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R Z3992 u8 8)⟩,⟨⟨Z885,(R (R Z5563 u39 39) u56 56),Z885,Z885⟩,⟨Z1808,Z6700,Z1808,Z1808⟩,⟨(R u113 Z2946 113),Z7577,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4358 u56 56)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z4869 u8 8) u38 38) u106 106),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1236,Z6038,Z1236,Z1236⟩,⟨Z2152,Z6913,Z2152,Z2152⟩,(R Z3201 u54 54)⟩,⟨⟨(R u88 Z391 88),(R (R Z5197 u84 84) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1388,Z6222,Z1388,Z1388⟩,⟨(R (R (R Z2400 u106 106) u112 112) u126 126),(R Z7134 u74 74),(R (R (R Z2400 u106 106) u112 112) u126 126),(R (R (R Z2400 u106 106) u112 112) u126 126)⟩,Z3615⟩,⟨⟨Z705,(R Z5341 u86 86),Z705,Z705⟩,⟨Z1518,Z6496,Z1518,Z1518⟩,⟨Z2684,Z7296,Z2684,Z2684⟩,(R Z4162 u106 106)⟩,⟨⟨Z937,(R Z5654 u38 38),Z937,Z937⟩,⟨(R u36 Z1828 36),(R Z6738 u74 74),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z3012 u106 106) u126 126),Z7647,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,(R Z4504 u56 56)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5062 u84 84),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1288,Z6092,Z1288,Z1288⟩,⟨Z2236,Z6982,Z2236,Z2236⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z481 u12 12),(R (R Z5226 u38 38) u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1421,Z6272,Z1421,Z1421⟩,⟨(R u113 Z2528 113),Z7178,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3739⟩,⟨⟨(R u79 Z744 79),(R (R Z5372 u86 86) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6552,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),Z7349,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R (R Z4244 u56 56) u84 84)⟩,⟨⟨Z985,(R (R (R Z5793 u38 38) u39 39) u56 56),Z985,Z985⟩,⟨Z1906,Z6767,Z1906,Z1906⟩,⟨(R u127 Z3061 127),Z7693,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4654 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4775 u8 8) u38 38) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),Z5956,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),Z6826,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3109,Z7760,Z3109,Z3109⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5104,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1308,(R Z6150 u74 74),Z1308,Z1308⟩,⟨Z2327,(R Z7052 u74 74),Z2327,Z2327⟩,Z3378⟩,⟨⟨(R u76 Z611 76),(R (R Z5279 u38 38) u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1483,Z6402,Z1483,Z1483⟩,⟨(R u113 Z2569 113),Z7227,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3873⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5509,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6664,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 Z2886 118),Z7440,(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4824 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,Z5994,Z1181,Z1181⟩,⟨Z2140,Z6873,Z2140,Z2140⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z334 79),(R Z5173 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1340 u74 74),Z6192,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u48 Z2351 48),(R Z7109 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3517⟩,⟨⟨(R u79 Z657 79),(R Z5315 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z6452,Z1506,Z1506⟩,⟨(R u113 Z2624 113),Z7254,(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R Z4006 u8 8)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5579,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1813 u100 100),Z6714,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2955 113),Z7594,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4390 u39 39)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4881 u8 8) u39 39),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1259,Z6054,Z1259,Z1259⟩,⟨Z2156,Z6920,Z2156,Z2156⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z406,(R (R Z5202 u84 84) u86 86),Z406,Z406⟩,⟨Z1393,Z6234,Z1393,Z1393⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z7159 u74 74),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3620⟩,⟨⟨Z712,(R (R Z5351 u86 86) u126 126),Z712,Z712⟩,⟨Z1529,Z6512,Z1529,Z1529⟩,⟨(R (R Z2697 u84 84) u100 100),Z7320,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R Z964 u84 84),(R Z5723 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1832 36),(R Z6747 u74 74),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z3016 u106 106) u126 126),Z7655,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,(R Z4526 u106 106)⟩⟩,⟨⟨⟨Z194,(R Z5071 u84 84),Z194,Z194⟩,⟨Z1292,(R Z6106 u74 74),Z1292,Z1292⟩,⟨Z2241,Z6992,Z2241,Z2241⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5232 u56 56) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,Z6280,Z1427,Z1427⟩,⟨(R u113 Z2532 113),Z7184,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3762⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5400 u56 56) u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1606,Z6560,Z1606,Z1606⟩,⟨(R (R u118 Z2800 118) u126 126),Z7356,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,(R Z4255 u86 86)⟩,⟨⟨(R Z995 u24 24),(R (R Z5817 u39 39) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1919,Z6774,Z1919,Z1919⟩,⟨Z3071,Z7702,Z3071,Z3071⟩,(R Z4724 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4782 u8 8) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1084,Z5964,Z1084,Z1084⟩,⟨Z2029,Z6835,Z2029,Z2029⟩,⟨Z3113,Z7767,Z3113,Z3113⟩⟩,⟨⟨Z282,Z5115,Z282,Z282⟩,⟨Z1319,(R Z6158 u74 74),Z1319,Z1319⟩,⟨Z2331,(R Z7062 u74 74),Z2331,Z2331⟩,Z3417⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R (R Z5287 u39 39) u84 84),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1493,Z6410,Z1493,Z1493⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7234,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5525 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,Z6676,Z1712,Z1712⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7450,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,(R (R Z4312 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4838 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1228 88),Z6010,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2144,(R Z6884 u74 74),Z2144,Z2144⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z343 79),Z5185,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z6200,Z1364,Z1364⟩,⟨Z2358,(R Z7117 u74 74),Z2358,Z2358⟩,Z3560⟩,⟨⟨Z669,(R Z5328 u86 86),Z669,Z669⟩,⟨Z1510,Z6470,Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z7282,(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R (R Z4046 u8 8) u126 126)⟩,⟨⟨(R Z915 u86 86),(R Z5591 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6720,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2977,Z7631,Z2977,Z2977⟩,(R Z4440 u39 39)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4888 u8 8) u106 106) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1265,Z6066,Z1265,Z1265⟩,⟨(R Z2214 u47 47),Z6931,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5207 u84 84) u86 86) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,Z6248,Z1398,Z1398⟩,⟨(R u49 Z2511 49),(R Z7166 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3641⟩,⟨⟨(R Z719 u74 74),(R Z5361 u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1548 u86 86) u126 126),Z6524,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u49 Z2719 49),Z7333,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4202 u84 84)⟩,⟨⟨Z969,(R (R Z5731 u39 39) u126 126),Z969,Z969⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6753,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u63 Z3025 63),Z7678,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4546⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5076 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1296,(R Z6120 u74 74),Z1296,Z1296⟩,⟨(R u48 Z2248 48),Z7006,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5238 u38 38) u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1436 76),Z6292,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2536 113),Z7191,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3774⟩,⟨⟨(R u79 Z752 79),(R (R Z5407 u86 86) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),Z6580,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z7361,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,(R Z4262 u86 86)⟩,⟨⟨Z1031,(R (R Z5831 u39 39) u126 126),Z1031,Z1031⟩,⟨Z1955,Z6781,Z1955,Z1955⟩,⟨Z3091,Z7727,Z3091,Z3091⟩,(R Z4756 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4787 u8 8) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,Z5978,Z1142,Z1142⟩,⟨Z2108,Z6842,Z2108,Z2108⟩,⟨Z3117,Z7833,Z3117,Z3117⟩⟩,⟨⟨Z291,(R Z5140 u39 39),Z291,Z291⟩,⟨Z1327,Z6170,Z1327,Z1327⟩,⟨Z2341,(R Z7095 u74 74),Z2341,Z2341⟩,Z3458⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5295 u56 56) u84 84) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,Z6430,Z1497,Z1497⟩,⟨(R u113 Z2577 113),Z7239,(R u113 Z2577 113),(R u113 Z2577 113)⟩,(R (R Z3982 u8 8) u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5541 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1761 u100 100),Z6688,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2921 49),Z7567,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4340 u39 39)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4856 u8 8) u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6026,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2148,Z6901,Z2148,Z2148⟩,(R Z3175 u126 126)⟩,⟨⟨Z380,(R (R Z5193 u84 84) u86 86),Z380,Z380⟩,⟨Z1371,Z6214,Z1371,Z1371⟩,⟨Z2367,(R Z7127 u74 74),Z2367,Z2367⟩,Z3591⟩,⟨⟨Z690,(R (R Z5337 u56 56) u86 86),Z690,Z690⟩,⟨Z1514,Z6484,Z1514,Z1514⟩,⟨(R u36 Z2657 36),Z7289,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z4138⟩,⟨⟨Z925,Z5606,Z925,Z925⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6728,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2989,Z7640,Z2989,Z2989⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5057 u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1283,Z6082,Z1283,Z1283⟩,⟨Z2223,Z6942,Z2223,Z2223⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z452 65),(R Z5211 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1405,Z6258,Z1405,Z1405⟩,⟨(R u49 Z2524 49),Z7173,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3701⟩,⟨⟨(R Z723 u74 74),(R (R Z5366 u86 86) u106 106),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6536,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7340,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,(R (R Z4224 u39 39) u84 84)⟩,⟨⟨Z978,(R (R Z5737 u106 106) u126 126),Z978,Z978⟩,⟨(R Z1896 u38 38),Z6760,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3050 127),Z7684,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4640 u39 39) u56 56)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5083 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1300,(R Z6128 u74 74),Z1300,Z1300⟩,⟨(R u48 (R u36 Z2259 36) 48),(R Z7040 u74 74),(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5249 u38 38) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,Z6314,Z1452,Z1452⟩,⟨Z2541,Z7199,Z2541,Z2541⟩,Z3848⟩,⟨⟨(R u79 Z757 79),Z5418,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u88 Z1647 88),Z6592,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 Z2840 127),Z7389,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4267 u86 86)⟩,⟨⟨Z1045,(R (R Z5842 u106 106) u126 126),Z1045,Z1045⟩,⟨(R u118 Z1960 118),Z6808,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3096,Z7737,Z3096,Z3096⟩,(R (R Z4765 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4771 u8 8) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),Z5855,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1972 u104 104),Z6820,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3106,Z7756,Z3106,Z3106⟩⟩,⟨⟨Z244,Z5090,Z244,Z244⟩,⟨Z1305,(R Z6138 u74 74),Z1305,Z1305⟩,⟨(R Z2318 u47 47),(R Z7048 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3357⟩,⟨⟨(R u76 Z608 76),(R Z5266 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1480,Z6336,Z1480,Z1480⟩,⟨(R u49 Z2550 49),Z7223,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3863⟩,⟨⟨(R u79 Z786 79),(R Z5447 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6654,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),Z7431,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4818 u8 8) u39 39),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1162 88),Z5988,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z6851,Z2135,Z2135⟩,⟨Z3122,Z7843,Z3122,Z3122⟩⟩,⟨⟨(R Z299 u86 86),(R Z5160 u38 38),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1337 u74 74),Z6186,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2347,(R Z7106 u74 74),Z2347,Z2347⟩,Z3496⟩,⟨⟨(R u79 Z647 79),(R (R Z5312 u84 84) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,Z6446,Z1503,Z1503⟩,⟨(R u113 Z2621 113),Z7248,(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R Z3998 u8 8)⟩,⟨⟨Z887,(R Z5564 u39 39),Z887,Z887⟩,⟨Z1809,Z6706,Z1809,Z1809⟩,⟨(R u113 Z2947 113),Z7583,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4366 u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4873 u8 8) u38 38) u56 56),Z88,Z88⟩,⟨Z1247,Z6040,Z1247,Z1247⟩,⟨Z2153,Z6914,Z2153,Z2153⟩,(R Z3203 u54 54)⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5199 u38 38) u84 84) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1389,Z6224,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7136 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3616⟩,⟨⟨Z706,(R (R Z5343 u38 38) u86 86),Z706,Z706⟩,⟨Z1519,Z6500,Z1519,Z1519⟩,⟨(R Z2694 u100 100),Z7302,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z4170⟩,⟨⟨Z939,Z5661,Z939,Z939⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6742 u74 74),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R Z3013 u126 126),Z7649,(R Z3013 u126 126),(R Z3013 u126 126)⟩,(R Z4510 u126 126)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5064 u38 38) u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1289,Z6098,Z1289,Z1289⟩,⟨Z2237,Z6987,Z2237,Z2237⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z483 u12 12),(R (R Z5227 u39 39) u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1423 76),Z6274,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2529 113),Z7179,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3756⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5382 u38 38) u39 39) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6554,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z7350,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4246 u84 84)⟩,⟨⟨Z986,(R (R Z5797 u38 38) u106 106),Z986,Z986⟩,⟨Z1911,Z6768,Z1911,Z1911⟩,⟨(R u127 Z3062 127),Z7694,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4664 u56 56) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4776 u8 8) u39 39) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,(R Z5958 u74 74),Z1075,Z1075⟩,⟨(R Z2025 u104 104),Z6829,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3110,Z7762,Z3110,Z3110⟩⟩,⟨⟨(R Z272 u38 38),(R Z5108 u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1315,(R Z6152 u74 74),Z1315,Z1315⟩,⟨Z2328,(R Z7053 u74 74),Z2328,Z2328⟩,Z3380⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z5283 u38 38) u84 84),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1490,Z6404,Z1490,Z1490⟩,⟨(R u113 Z2570 113),Z7228,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5510,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6670,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7441,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4827 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1216 88),Z5996,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2141,Z6875,Z2141,Z2141⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5175 u56 56) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,Z6194,Z1341,Z1341⟩,⟨(R u48 Z2352 48),(R Z7112 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3524⟩,⟨⟨(R u79 Z658 79),(R Z5316 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,Z6454,Z1507,Z1507⟩,⟨(R u113 Z2632 113),Z7256,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R Z4008 u8 8)⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5584 u56 56),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1814 u100 100),Z6715,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2956 113),Z7596,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4418 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4882 u8 8) u39 39) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1260,Z6058,Z1260,Z1260⟩,⟨Z2189,Z6921,Z2189,Z2189⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5203 u84 84) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z6242,Z1394,Z1394⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z7160 u74 74),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3632⟩,⟨⟨Z713,(R Z5352 u86 86),Z713,Z713⟩,⟨Z1532,Z6514,Z1532,Z1532⟩,⟨(R (R Z2698 u84 84) u100 100),Z7321,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R Z965 u84 84),(R (R Z5724 u38 38) u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u36 Z1834 36),Z6748,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z3017 u106 106) u126 126),Z7657,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩,Z4534⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5072 u84 84) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1293,(R Z6108 u74 74),Z1293,Z1293⟩,⟨Z2242,Z6996,Z2242,Z2242⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5234 u84 84) u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1430 76),Z6282,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2533 113),Z7185,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3763⟩,⟨⟨(R u79 Z749 79),(R (R Z5401 u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z6566,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z7357,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,(R Z4258 u86 86)⟩,⟨⟨(R Z996 u24 24),(R (R Z5818 u39 39) u106 106),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1920,Z6775,Z1920,Z1920⟩,⟨Z3085,Z7723,Z3085,Z3085⟩,(R (R Z4728 u56 56) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4783 u8 8) u84 84) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,Z5966,Z1093,Z1093⟩,⟨Z2083,Z6836,Z2083,Z2083⟩,⟨Z3114,Z7788,Z3114,Z3114⟩⟩,⟨⟨Z284,Z5127,Z284,Z284⟩,⟨Z1321,(R Z6160 u74 74),Z1321,Z1321⟩,⟨Z2338,(R Z7065 u74 74),Z2338,Z2338⟩,Z3418⟩,⟨⟨(R u76 Z616 76),(R (R (R Z5289 u39 39) u56 56) u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1494,Z6412,Z1494,Z1494⟩,⟨(R u118 (R u113 Z2574 113) 118),Z7235,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5531 u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1737 u38 38),Z6678,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7458,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4848 u8 8) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6012,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2145,(R Z6885 u74 74),Z2145,Z2145⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z344 79),(R Z5186 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z6202,Z1366,Z1366⟩,⟨(R u48 Z2360 48),(R Z7118 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3575⟩,⟨⟨Z671,(R Z5329 u86 86),Z671,Z671⟩,⟨Z1511,Z6474,Z1511,Z1511⟩,⟨(R u113 Z2636 113),Z7284,(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R Z4122 u84 84)⟩,⟨⟨Z917,(R Z5597 u126 126),Z917,Z917⟩,⟨(R u36 Z1821 36),Z6721,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2978,Z7633,Z2978,Z2978⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4897 u8 8) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1268,Z6068,Z1268,Z1268⟩,⟨Z2217,Z6935,Z2217,Z2217⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z447 65),(R Z5208 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,Z6250,Z1399,Z1399⟩,⟨(R u49 Z2512 49),(R Z7167 u74 74),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3661⟩,⟨⟨(R Z720 u74 74),(R (R Z5362 u86 86) u126 126),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1550 u86 86) u126 126),Z6530,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7334,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,(R Z4206 u84 84)⟩,⟨⟨Z972,(R Z5733 u106 106),Z972,Z972⟩,⟨(R u36 Z1838 36),Z6754,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z3037 63),Z7679,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4550 u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5077 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1297,(R Z6122 u74 74),Z1297,Z1297⟩,⟨(R u36 Z2250 36),Z7024,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z550 79),(R (R Z5240 u84 84) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1439 76),Z6306,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2537 113),Z7192,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3823⟩,⟨⟨(R u79 Z753 79),(R (R Z5411 u86 86) u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),Z6584,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z7367,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,(R Z4263 u86 86)⟩,⟨⟨Z1032,(R (R Z5835 u39 39) u56 56),Z1032,Z1032⟩,⟨(R u118 Z1956 118),Z6782,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3092,Z7729,Z3092,Z3092⟩,(R Z4757 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4788 u8 8) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1156 88),Z5980,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),Z6843,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3118,Z7836,Z3118,Z3118⟩⟩,⟨⟨(R Z294 u86 86),(R Z5141 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1329,Z6172,Z1329,Z1329⟩,⟨Z2342,(R Z7096 u74 74),Z2342,Z2342⟩,Z3488⟩,⟨⟨(R u15 Z622 15),(R (R Z5296 u84 84) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,Z6432,Z1499,Z1499⟩,⟨Z2594,Z7243,Z2594,Z2594⟩,(R (R Z3984 u8 8) u84 84)⟩,⟨⟨Z864,(R (R Z5552 u38 38) u106 106),Z864,Z864⟩,⟨(R (R Z1762 u100 100) u106 106),Z6690,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2932 49),Z7573,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4857 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6028,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2149,Z6905,Z2149,Z2149⟩,Z3196⟩,⟨⟨(R u88 Z382 88),(R (R Z5194 u84 84) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1375,Z6216,Z1375,Z1375⟩,⟨Z2383,(R Z7131 u74 74),Z2383,Z2383⟩,Z3595⟩,⟨⟨Z691,(R Z5338 u86 86),Z691,Z691⟩,⟨Z1515,Z6490,Z1515,Z1515⟩,⟨(R u36 Z2661 36),Z7291,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z4142⟩,⟨⟨Z926,(R Z5607 u126 126),Z926,Z926⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6731 u74 74),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2990,Z7642,Z2990,Z2990⟩,(R Z4482 u39 39)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5059 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1285,Z6086,Z1285,Z1285⟩,⟨Z2224,Z6943,Z2224,Z2224⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z455 u74 74),(R Z5222 u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1407,Z6260,Z1407,Z1407⟩,⟨(R u113 Z2525 113),Z7175,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3719⟩,⟨⟨(R u15 Z726 15),(R Z5367 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6538,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),Z7342,(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R (R Z4226 u84 84) u106 106)⟩,⟨⟨Z979,(R Z5750 u56 56),Z979,Z979⟩,⟨Z1899,Z6761,Z1899,Z1899⟩,⟨(R u127 Z3051 127),Z7686,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4644 u39 39)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5085 u56 56) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1301,(R Z6130 u74 74),Z1301,Z1301⟩,⟨(R u76 Z2278 76),(R Z7041 u74 74),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R u79 Z557 79),(R (R Z5259 u38 38) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z6316,Z1470,Z1470⟩,⟨(R u49 Z2543 49),Z7215,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3849⟩,⟨⟨(R u15 Z761 15),Z5419,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u88 Z1649 88),Z6600,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2841 127),Z7392,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4268 u86 86)⟩,⟨⟨Z1046,(R (R Z5846 u106 106) u126 126),Z1046,Z1046⟩,⟨(R u118 Z1967 118),Z6815,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3097,Z7738,Z3097,Z3097⟩,(R (R Z4767 u8 8) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4772 u8 8) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1071 u86 86),(R Z5856 u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,Z6824,Z2016,Z2016⟩,⟨Z3107,Z7758,Z3107,Z3107⟩⟩,⟨⟨Z247,Z5102,Z247,Z247⟩,⟨Z1306,(R Z6146 u74 74),Z1306,Z1306⟩,⟨(R Z2319 u47 47),(R Z7049 u74 74),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3375⟩,⟨⟨(R u76 Z609 76),(R (R Z5267 u84 84) u126 126),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1481,Z6338,Z1481,Z1481⟩,⟨(R u49 Z2551 49),Z7224,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3864⟩,⟨⟨(R u79 Z787 79),Z5462,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6658,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),Z7434,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4288 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4819 u8 8) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),Z5990,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2138,Z6852,Z2138,Z2138⟩,⟨Z3123,Z7845,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5164 u38 38) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1338 u74 74),Z6188,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2348,(R Z7107 u74 74),Z2348,Z2348⟩,Z3498⟩,⟨⟨(R u79 Z648 79),(R Z5313 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z6448,Z1504,Z1504⟩,⟨(R u113 Z2622 113),Z7251,(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R Z4000 u8 8)⟩,⟨⟨Z888,(R (R Z5569 u56 56) u106 106),Z888,Z888⟩,⟨Z1810,Z6708,Z1810,Z1810⟩,⟨(R u113 Z2952 113),Z7584,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4878 u8 8) u39 39),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1248,Z6042,Z1248,Z1248⟩,⟨Z2154,Z6917,Z2154,Z2154⟩,(R u63 Z3233 63)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5200 u39 39) u84 84) u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1390,Z6230,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7144 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3618⟩,⟨⟨Z707,(R (R Z5345 u86 86) u106 106),Z707,Z707⟩,⟨Z1520,Z6504,Z1520,Z1520⟩,⟨(R Z2695 u84 84),Z7304,(R Z2695 u84 84),(R Z2695 u84 84)⟩,(R Z4178 u56 56)⟩,⟨⟨Z941,(R Z5662 u126 126),Z941,Z941⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6744 u74 74),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R (R Z3014 u106 106) u126 126),Z7651,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,(R Z4522 u39 39)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5066 u84 84) u106 106),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1290,(R Z6102 u74 74),Z1290,Z1290⟩,⟨Z2238,Z6988,Z2238,Z2238⟩,(R u127 Z3261 127)⟩,⟨⟨Z484,(R (R Z5228 u84 84) u106 106),Z484,Z484⟩,⟨Z1424,Z6276,Z1424,Z1424⟩,⟨(R u113 Z2530 113),Z7182,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3759⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5389 u38 38) u86 86) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6556,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 Z2782 118),Z7352,(R u118 Z2782 118),(R u118 Z2782 118)⟩,(R (R Z4250 u84 84) u126 126)⟩,⟨⟨Z990,(R (R (R Z5801 u38 38) u106 106) u126 126),Z990,Z990⟩,⟨Z1912,Z6769,Z1912,Z1912⟩,⟨(R u127 Z3063 127),Z7696,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4684 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4777 u8 8) u84 84) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1081,(R Z5960 u74 74),Z1081,Z1081⟩,⟨(R Z2027 u104 104),Z6830,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3111,Z7763,Z3111,Z3111⟩⟩,⟨⟨Z275,Z5113,Z275,Z275⟩,⟨Z1316,(R Z6154 u74 74),Z1316,Z1316⟩,⟨Z2329,(R Z7056 u74 74),Z2329,Z2329⟩,Z3412⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R (R (R Z5284 u38 38) u84 84) u126 126),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1491,Z6406,Z1491,Z1491⟩,⟨(R u113 Z2571 113),Z7229,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5514 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6672,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u88 Z2892 88),Z7444,(R u88 Z2892 88),(R u88 Z2892 88)⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4830 u8 8) u39 39),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1217 88),Z6006,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2142,Z6878,Z2142,Z2142⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z340 79),(R Z5176 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,Z6196,Z1343,Z1343⟩,⟨Z2354,(R Z7113 u74 74),Z2354,Z2354⟩,Z3533⟩,⟨⟨(R u79 Z659 79),(R (R Z5320 u86 86) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,Z6456,Z1508,Z1508⟩,⟨(R u113 Z2633 113),Z7262,(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R (R Z4024 u8 8) u106 106)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5586 u126 126),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1815 u100 100),Z6716,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2958 113),Z7604,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4884 u8 8) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1262,Z6060,Z1262,Z1262⟩,⟨Z2191,Z6927,Z2191,Z2191⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5205 u56 56) u84 84) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,Z6244,Z1395,Z1395⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7162 u74 74),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3637⟩,⟨⟨Z717,(R (R Z5354 u38 38) u86 86),Z717,Z717⟩,⟨Z1538,Z6520,Z1538,Z1538⟩,⟨(R (R Z2699 u84 84) u100 100),Z7331,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,(R (R Z4192 u84 84) u86 86)⟩,⟨⟨(R Z966 u84 84),(R (R Z5725 u39 39) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z6749,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z3018,Z7675,Z3018,Z3018⟩,(R Z4542 u56 56)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5074 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1294,(R Z6110 u74 74),Z1294,Z1294⟩,⟨(R u48 Z2243 48),Z6998,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5235 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1432 76),Z6284,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2534 113),Z7187,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3765⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5402 u86 86) u106 106) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),Z6568,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 (R Z2802 u86 86) 118),Z7358,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,(R Z4259 u86 86)⟩,⟨⟨Z1023,(R (R (R Z5820 u39 39) u56 56) u106 106),Z1023,Z1023⟩,⟨Z1922,Z6776,Z1922,Z1922⟩,⟨Z3086,Z7724,Z3086,Z3086⟩,(R (R Z4751 u8 8) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4785 u8 8) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5968,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2084,Z6838,Z2084,Z2084⟩,⟨Z3115,Z7791,Z3115,Z3115⟩⟩,⟨⟨Z286,Z5136,Z286,Z286⟩,⟨Z1323,(R Z6166 u74 74),Z1323,Z1323⟩,⟨Z2339,(R Z7067 u74 74),Z2339,Z2339⟩,Z3420⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R (R (R Z5291 u39 39) u84 84) u126 126),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1495,Z6416,Z1495,Z1495⟩,⟨(R u113 Z2575 113),Z7237,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R Z3978 u8 8)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6680,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2912,Z7476,Z2912,Z2912⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4851 u8 8) u39 39),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6016,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2146,(R Z6889 u74 74),Z2146,Z2146⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z346 79),(R Z5190 u56 56),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,Z6210,Z1369,Z1369⟩,⟨(R u48 Z2361 48),(R Z7123 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3578⟩,⟨⟨Z688,(R (R Z5332 u39 39) u86 86),Z688,Z688⟩,⟨Z1512,Z6476,Z1512,Z1512⟩,⟨Z2645,Z7286,Z2645,Z2645⟩,(R Z4126 u86 86)⟩,⟨⟨Z922,(R Z5599 u38 38),Z922,Z922⟩,⟨(R u36 Z1822 36),Z6722,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2981,Z7637,Z2981,Z2981⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4901 u8 8) u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1280,Z6070,Z1280,Z1280⟩,⟨Z2218,Z6936,Z2218,Z2218⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z449 65),(R Z5209 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,Z6254,Z1401,Z1401⟩,⟨(R u49 Z2515 49),(R Z7169 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3665⟩,⟨⟨Z721,(R (R Z5364 u38 38) u86 86),Z721,Z721⟩,⟨(R (R Z1551 u86 86) u126 126),Z6532,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7338,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,(R Z4210 u84 84)⟩,⟨⟨Z973,(R (R Z5735 u56 56) u106 106),Z973,Z973⟩,⟨Z1871,Z6755,Z1871,Z1871⟩,⟨(R u127 Z3045 127),Z7681,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4592 u38 38) u39 39)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5081 u86 86) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1298,(R Z6124 u74 74),Z1298,Z1298⟩,⟨(R u48 (R u36 Z2253 36) 48),Z7027,(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z551 79),(R Z5245 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u84 84),Z6308,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2538 113),Z7197,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3842⟩,⟨⟨(R u79 Z754 79),(R (R Z5415 u56 56) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u88 Z1643 88),Z6588,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u127 Z2834 127),Z7385,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4264 u86 86)⟩,⟨⟨Z1037,(R Z5838 u106 106),Z1037,Z1037⟩,⟨Z1957,Z6783,Z1957,Z1957⟩,⟨Z3094,Z7731,Z3094,Z3094⟩,(R (R Z4761 u8 8) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4791 u8 8) u39 39) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),Z5982,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z6844,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3119,Z7837,Z3119,Z3119⟩⟩,⟨⟨(R Z296 u86 86),Z5146,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1332,Z6174,Z1332,Z1332⟩,⟨Z2343,(R Z7097 u74 74),Z2343,Z2343⟩,Z3491⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5297 u84 84) u106 106) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z6434,Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z7244,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R (R Z3986 u8 8) u86 86)⟩,⟨⟨Z875,(R Z5557 u38 38),Z875,Z875⟩,⟨(R Z1763 u106 106),Z6692,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2940 113),Z7574,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4858 u8 8) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z6030 u74 74),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2150,Z6907,Z2150,Z2150⟩,(R Z3199 u54 54)⟩,⟨⟨(R u88 Z385 88),(R (R Z5195 u84 84) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1376,Z6218,Z1376,Z1376⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R Z7132 u74 74),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3613⟩,⟨⟨Z694,(R (R Z5339 u86 86) u126 126),Z694,Z694⟩,⟨Z1516,Z6492,Z1516,Z1516⟩,⟨(R u36 Z2667 36),Z7294,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z4146⟩,⟨⟨Z934,(R Z5623 u38 38),Z934,Z934⟩,⟨(R u36 Z1826 36),(R Z6736 u74 74),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2995,Z7643,Z2995,Z2995⟩,(R Z4486 u106 106)⟩⟩,⟨⟨⟨Z139,(R Z5060 u84 84),Z139,Z139⟩,⟨Z1286,Z6088,Z1286,Z1286⟩,⟨Z2229,Z6971,Z2229,Z2229⟩,(R u127 Z3257 127)⟩,⟨⟨Z478,(R Z5223 u84 84),Z478,Z478⟩,⟨Z1409,Z6262,Z1409,Z1409⟩,⟨(R u113 Z2526 113),Z7176,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3722⟩,⟨⟨(R u79 Z742 79),(R Z5368 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6546,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),Z7343,(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R Z4234 u84 84)⟩,⟨⟨Z980,(R Z5752 u126 126),Z980,Z980⟩,⟨Z1900,Z6763,Z1900,Z1900⟩,⟨(R u127 Z3056 127),Z7688,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4648 u39 39) u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5086 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1302,(R Z6132 u74 74),Z1302,Z1302⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z7042 u74 74),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,Z3317⟩,⟨⟨(R u76 Z599 76),(R (R Z5260 u39 39) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1471,Z6326,Z1471,Z1471⟩,⟨(R u49 Z2544 49),Z7216,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3854⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5420,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u88 Z1650 88),Z6610,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 Z2846 127),Z7396,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4270 u86 86)⟩,⟨⟨Z1048,(R (R Z5850 u56 56) u106 106),Z1048,Z1048⟩,⟨Z1968,Z6817,Z1968,Z1968⟩,⟨Z3100,Z7740,Z3100,Z3100⟩,(R (R (R Z4768 u8 8) u84 84) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25367 ok25367)
