import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s18952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351656640566) (lf 57349) (lf 57349)) (node (lf 1405189058732695606) (lf 81366679191560) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 137454927306954) (lf 990893080339775544) (lf 137454927306954) (lf 137454927306954)) (lf 3195245)) (node (node (lf 1206973497100812292) (lf 1117015866312949856) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 128107668906183) (lf 115455969345544) (lf 128107668906183) (lf 128107668906183)) (lf 66528306077753) (lf 112162401181750)) (node (node (lf 48932092846101) (lf 111057050353672) (lf 48932092846101) (lf 48932092846101)) (node (lf 53332287348761) (lf 1044942872669356044) (lf 53332287348761) (lf 53332287348761)) (lf 8657838145) (lf 136347495432208)) (node (node (lf 56628540137479) (lf 860288695038050342) (lf 56628540137479) (lf 56628540137479)) (node (lf 106994141370981130044981282) (lf 882806686598234148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211577) (lf 123155503644696))) (node (node (node (lf 1335443) (lf 13691846720) (lf 1335443) (lf 1335443)) (node (lf 11585104751532957843482) (lf 111055640756232) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7584211053) (lf 990910672525819992) (lf 7584211053) (lf 7584211053)) (lf 3424633)) (node (node (lf 1140957193) (lf 1117015866581385312) (lf 1140957193) (lf 1140957193)) (node (lf 129206375243915) (lf 882786895388639244) (lf 129206375243915) (lf 129206375243915)) (lf 141303956054201) (lf 136347495456832)) (node (node (lf 6107389979) (lf 6375637004) (lf 6107389979) (lf 6107389979)) (node (lf 1117015867454455960) (lf 747678904554389524) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3457287) (lf 1015824)) (node (node (lf 61026049777679) (lf 1044940128856637490) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852630117) (lf 990910671452045348) (lf 7852630117) (lf 7852630117)) (lf 3195205) (lf 12214255644))) (node (node (node (lf 1006706695) (lf 14362001472) (lf 1006706695) (lf 1006706695)) (node (lf 1630403) (lf 120952453414920) (lf 1630403) (lf 1630403)) (lf 16846315731) (lf 3539327)) (node (node (lf 7748434236364146507923) (lf 14362312790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 999912930287337614) (lf 127550328438796) (lf 999912930287337614) (lf 999912930287337614)) (lf 70926889558125) (lf 1335408)) (node (node (lf 1269911) (lf 134148203995148) (lf 1269911) (lf 1269911)) (node (lf 53332555816989) (lf 1098959680723828756) (lf 53332555816989) (lf 53332555816989)) (lf 3375385) (lf 918834389742698520)) (node (node (lf 1466517) (lf 1098989372571549770) (lf 1466517) (lf 1466517)) (node (lf 6912794663) (lf 882796793678037030) (lf 6912794663) (lf 6912794663)) (lf 3342667) (lf 12214255662))) (node (node (node (lf 1188963496839159814) (lf 13826064462) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12027736550504854511682) (lf 101162317971464) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7986667575) (lf 10939760656)) (node (node (lf 84023517546404981246148614) (lf 1117015860944175200) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 981902380672499858) (lf 891810587452260364) (lf 981902380672499858) (lf 981902380672499858)) (lf 2056439) (lf 13422002192)) (node (node (lf 15100813465) (lf 108858027065380) (lf 15100813465) (lf 15100813465)) (node (lf 1827023) (lf 972868784883023908) (lf 1827023) (lf 1827023)) (lf 3162407) (lf 112163609051160)) (node (node (lf 65424633159703) (lf 134153237332076) (lf 65424633159703) (lf 65424633159703)) (node (lf 1621361844068098148) (lf 8560172053591711318066) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3359067) (lf 927841584031465526)))) (node (node (node (node (lf 155659) (lf 9150593966940080570422) (lf 155659) (lf 155659)) (node (lf 12416639129) (lf 909808493555515400) (lf 12416639129) (lf 12416639129)) (node (lf 1639371844329750628) (lf 1098979471933669432) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342701)) (node (node (lf 1140973579) (lf 13826097230) (lf 1140973579) (lf 1140973579)) (node (lf 127556839325892) (lf 118754504278024) (lf 127556839325892) (lf 127556839325892)) (lf 113643749955258445950812216) (lf 10939269178)) (node (node (lf 84628054252200188107210760) (lf 118760074313736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 123709622509769) (lf 108858899480588) (lf 123709622509769) (lf 123709622509769)) (lf 3187075) (lf 123158724870160)) (node (node (lf 15503646887) (lf 972882534013272102) (lf 15503646887) (lf 15503646887)) (node (lf 1925351) (lf 990893079265738788) (lf 1925351) (lf 1925351)) (lf 3440955) (lf 8043744270026546003992))) (node (node (node (lf 1409359877) (lf 123158724870208) (lf 1409359877) (lf 1409359877)) (node (lf 516151) (lf 127550328438792) (lf 516151) (lf 516151)) (node (lf 1990771) (lf 9003056064037875679324) (lf 1990771) (lf 1990771)) (lf 3187075)) (node (node (lf 3422724115) (lf 119860592590926) (lf 3422724115) (lf 3422724115)) (node (lf 121509793849541) (lf 972858889278226444) (lf 121509793849541) (lf 121509793849541)) (lf 9187586568371679461560) (lf 1671331)) (node (node (lf 15944730714125) (lf 107764957872140) (lf 15944730714125) (lf 15944730714125)) (node (lf 104576584825608357357895706) (lf 972858889278357524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449) (lf 83567178907672)) (node (node (lf 11142328850567594819598) (lf 1098979471933562936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852564517) (lf 1044956066809085988) (lf 7852564517) (lf 7852564517)) (lf 3342661) (lf 136347495432220))) (node (node (node (lf 4765048839) (lf 16643981376) (lf 4765048839) (lf 4765048839)) (node (lf 1459221259480481796) (lf 945853783786012680) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2007157) (lf 10938974224)) (node (node (lf 10182728842672787832836) (lf 14630748250) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7584096335) (lf 828753594659684364) (lf 7584096335) (lf 7584096335)) (lf 14020102025499227553884) (lf 1008926174237950042)) (node (node (lf 1564815) (lf 882810540257738772) (lf 1564815) (lf 1564815)) (node (lf 123709890977997) (lf 882786898073387028) (lf 123709890977997) (lf 123709890977997)) (lf 3490077) (lf 819738702581776408)) (node (node (lf 2007225) (lf 115461539594322) (lf 2007225) (lf 2007225)) (node (lf 15638257831) (lf 945857082320945194) (lf 15638257831) (lf 15638257831)) (lf 3260753) (lf 123158724870190))) (node (node (node (lf 2885787659) (lf 14362935382) (lf 2885787659) (lf 2885787659)) (node (lf 118211393167559) (lf 1044942872669356040) (lf 118211393167559) (lf 118211393167559)) (lf 16712130743) (lf 1008895936929988632)) (node (node (lf 14429659287) (lf 6375440392) (lf 14429659287) (lf 14429659287)) (node (lf 48934106587207) (lf 882806686598234124) (lf 48934106587207) (lf 48934106587207)) (lf 1958111) (lf 136347495137296)) (node (node (lf 319523) (lf 118760074313764) (lf 319523) (lf 319523)) (node (lf 1153045214564942040) (lf 101158828195876) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309867) (lf 981894680130830360)) (node (node (lf 135801968418983) (lf 91262015340552) (lf 135801968418983) (lf 135801968418983)) (node (lf 15638241481) (lf 8560199075189475590194) (lf 15638241481) (lf 15638241481)) (lf 3490145) (lf 100063880151094)))) (node (node (node (node (lf 1138821) (lf 136347495432250) (lf 1138821) (lf 1138821)) (node (lf 136901614297241) (lf 1044916484389896200) (lf 136901614297241) (lf 136901614297241)) (node (lf 7584210991) (lf 1098986069003436100) (lf 7584210991) (lf 7584210991)) (lf 3482023)) (node (node (lf 3154239495) (lf 1671280) (lf 3154239495) (lf 3154239495)) (node (lf 12175328519692063694914) (lf 1098999263142838280) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 136905775554793) (lf 10939662394)) (node (node (lf 972865490711134356) (lf 127550328922120) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 119311441666201) (lf 990910671452045324) (lf 119311441666201) (lf 119311441666201)) (lf 3252619) (lf 136353133035536)) (node (node (lf 1908921) (lf 1098983323579875366) (lf 1908921) (lf 1908921)) (node (lf 1990851) (lf 990899676335603748) (lf 1990851) (lf 1990851)) (lf 3350935) (lf 9150566928849641881624))) (node (node (node (lf 2483134469) (lf 1671232) (lf 2483134469) (lf 2483134469)) (node (lf 1441222253865320504) (lf 882796790993436680) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 8255332403) (lf 3416479)) (node (node (lf 5570453523) (lf 13825441870) (lf 5570453523) (lf 5570453523)) (node (lf 14765629642) (lf 1098959680723648524) (lf 14765629642) (lf 14765629642)) (lf 8389615731) (lf 13691543664)) (node (node (lf 10478164982626875817996) (lf 118760074313740) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 121510733373595) (lf 1098959680723779604) (lf 121510733373595) (lf 121510733373595)) (lf 3244301) (lf 981868287690506264)) (node (node (lf 11289920813158002606098) (lf 107759388057668) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443547845) (lf 1099005860212703268) (lf 16443547845) (lf 16443547845)) (lf 3260743) (lf 136352864600092))) (node (node (node (lf 11208417415) (lf 1117015860944044096) (lf 11208417415) (lf 11208417415)) (node (lf 112713432342661) (lf 1098976173398310920) (lf 112713432342661) (lf 112713432342661)) (lf 1675407238955417700) (lf 10939269136)) (node (node (lf 10268876933) (lf 16643981424) (lf 10268876933) (lf 10268876933)) (node (lf 184725470445646) (lf 1044926379994693644) (lf 184725470445646) (lf 184725470445646)) (lf 1007727) (lf 83564762955792)) (node (node (lf 4362346525) (lf 1098959680724262932) (lf 4362346525) (lf 4362346525)) (node (lf 1826911) (lf 1044916484659019796) (lf 1826911) (lf 1826911)) (lf 3490079) (lf 10201022488)) (node (node (lf 31339772796967) (lf 118754504335448) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577781927) (lf 1044942872669356074) (lf 16577781927) (lf 16577781927)) (lf 3227987) (lf 14630469678))) (node (node (node (lf 5033385995) (lf 16644636792) (lf 5033385995) (lf 5033385995)) (node (lf 118210990497927) (lf 990900775847247880) (lf 118210990497927) (lf 118210990497927)) (lf 16577781943) (lf 10939269148)) (node (node (lf 14429642887) (lf 6375637000) (lf 14429642887) (lf 14429642887)) (node (lf 135804116066455) (lf 990893079265738764) (lf 135804116066455) (lf 135804116066455)) (lf 8658067577) (lf 12214255632)) (node (node (lf 1466531) (lf 127556167467044) (lf 1466531) (lf 1466531)) (node (lf 1153045214564909216) (lf 120952453414948) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3506479) (lf 109961364340760)) (node (node (lf 9076653869361651826838) (lf 108856348868616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449976939) (lf 1044932977333436466) (lf 7449976939) (lf 7449976939)) (lf 3260771) (lf 1008916279908368438)))) (node (node (node (node (lf 1204359) (lf 14630469690) (lf 1204359) (lf 1204359)) (node (lf 16711622809) (lf 2818867208) (lf 16711622809) (lf 16711622809)) (node (lf 16040943823) (lf 9003056054142271029322) (lf 16040943823) (lf 16040943823)) (lf 3309941)) (node (node (lf 13892706439) (lf 117661435297878) (lf 13892706439) (lf 13892706439)) (node (lf 129206509478091) (lf 81366276538380) (lf 129206509478091) (lf 129206509478091)) (lf 141303956283625) (lf 13691805760)) (node (node (lf 972878685320454292) (lf 134153237331976) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 136904298930329) (lf 1044956066809085964) (lf 136904298930329) (lf 136904298930329)) (lf 3318163) (lf 14630469648)) (node (node (lf 10994736874783047434250) (lf 118760074313770) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315726437) (lf 990900775847247908) (lf 7315726437) (lf 7315726437)) (lf 3506497) (lf 1116976278525575192))) (node (node (node (lf 4630814725) (lf 136353133035584) (lf 4630814725) (lf 4630814725)) (node (lf 581699) (lf 101158828195848) (lf 581699) (lf 581699)) (lf 16443662547) (lf 3383707)) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (node (lf 61028197556239) (lf 107756703219724) (lf 61028197556239) (lf 61028197556239)) (lf 16846315739) (lf 14631067738)) (node (node (lf 1319067) (lf 127550328922124) (lf 1319067) (lf 1319067)) (node (lf 9224371956933029609626) (lf 945837291111530516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277077) (lf 83571205439512)) (node (node (lf 133602945163411) (lf 108858899685446) (lf 133602945163411) (lf 133602945163411)) (node (lf 7047274567) (lf 9002812839971183280166) (lf 7047274567) (lf 7047274567)) (lf 3195211) (lf 917532))) (node (node (node (lf 13745036271623) (lf 117661436018774) (lf 13745036271623) (lf 13745036271623)) (node (lf 918844288368394372) (lf 945857082320945160) (lf 918844288368394372) (lf 918844288368394372)) (lf 2023543) (lf 119857706909712)) (node (node (lf 5838675991) (lf 981902374027870294) (lf 5838675991) (lf 5838675991)) (node (lf 12470512451469747699730) (lf 127550328487948) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2105595) (lf 10200743952)) (node (node (lf 6509830169) (lf 105015708942372) (lf 6509830169) (lf 6509830169)) (node (lf 778319) (lf 801731996492808228) (lf 778319) (lf 778319)) (lf 3227941) (lf 10201071640)) (node (node (lf 65424767508519) (lf 127556167499880) (lf 65424767508519) (lf 65424767508519)) (node (lf 13282196226605860044900) (lf 118754504278058) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3211609) (lf 1015854))) (node (node (node (lf 111061010333835) (lf 1008926176720978010) (lf 111061010333835) (lf 111061010333835)) (node (lf 8486466154191170060422) (lf 1044946171204288520) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528440393817) (lf 10939662364)) (node (node (lf 31337759301653) (lf 107756703440904) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076798002144061472918) (lf 891820483057057804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658034801) (lf 13422297104)) (node (node (lf 1315106069256880132) (lf 134153237332004) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 876647) (lf 828760191729549348) (lf 876647) (lf 876647)) (lf 3326259) (lf 9150512885654113337368)) (node (node (lf 66524816023607) (lf 127550328242184) (lf 66524816023607) (lf 66524816023607)) (node (lf 8255266891) (lf 8560235107285029503032) (lf 8255266891) (lf 8255266891)) (lf 3228009) (lf 1117004869988712502))))) (node (node (node (node (node (lf 155653) (lf 12214829110) (lf 155653) (lf 155653)) (node (lf 1405189058262908952) (lf 828743699054886920) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68727060930667) (lf 9003002001051137835064) (lf 68727060930667) (lf 68727060930667)) (lf 3244397)) (node (node (lf 1206980094170578948) (lf 123158725099616) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128107668906181) (lf 1098993765584617480) (lf 128107668906181) (lf 128107668906181)) (lf 66528305946681) (lf 1008906383028650038)) (node (node (lf 31338296188937) (lf 115461539381256) (lf 31338296188937) (lf 31338296188937)) (node (lf 66526426882073) (lf 107759387836428) (lf 66526426882073) (lf 66526426882073)) (lf 17249018081) (lf 13691846672)) (node (node (lf 10847144907794593103878) (lf 882810541465698342) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1892581) (lf 891813885987192868) (lf 1892581) (lf 1892581)) (lf 3277113) (lf 10201464856))) (node (node (node (lf 7158066364012550996100) (lf 113263120072768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564735) (lf 115454224138248) (lf 1564735) (lf 1564735)) (node (lf 7584194665) (lf 9003002018643323879512) (lf 7584194665) (lf 7584194665)) (lf 3449251)) (node (node (lf 2214731789) (lf 136353133035632) (lf 2214731789) (lf 2214731789)) (node (lf 129207314800843) (lf 891794094777597964) (lf 129207314800843) (lf 129207314800843)) (lf 9445854497302812360920) (lf 10939760704)) (node (node (lf 14698111123) (lf 105014500835340) (lf 14698111123) (lf 14698111123)) (node (lf 1794139) (lf 81366679322644) (lf 1794139) (lf 1794139)) (lf 3211529) (lf 1117012562409111568)) (node (node (lf 11142112669538808283150) (lf 105015306715186) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7315693637) (lf 1044953867785797668) (lf 7315693637) (lf 7315693637)) (lf 3227973) (lf 13422297116))) (node (node (node (lf 2617319431) (lf 14630469696) (lf 2617319431) (lf 2617319431)) (node (lf 1663171) (lf 134148203560968) (lf 1663171) (lf 1663171)) (lf 16846315699) (lf 10939293712)) (node (node (lf 1220629) (lf 123159932829786) (lf 1220629) (lf 1220629)) (node (lf 1071978770998050958) (lf 7248052236) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 68727329366109) (lf 917571)) (node (node (lf 1269903) (lf 105013292859412) (lf 1269903) (lf 1269903)) (node (lf 68725718605853) (lf 8560090972305744085012) (lf 68725718605853) (lf 68725718605853)) (lf 3424537) (lf 100065759117336)) (node (node (lf 2007219) (lf 1098989367538212938) (lf 2007219) (lf 2007219)) (node (lf 16040927463) (lf 972868786225610790) (lf 16040927463) (lf 16040927463)) (lf 3178833) (lf 475182))) (node (node (node (lf 1188963496839159812) (lf 1008919579651211342) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12027664488512300269574) (lf 1098979471933243400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712130803) (lf 89620398440472)) (node (node (lf 10268893331) (lf 136347764326512) (lf 10268893331) (lf 10268893331)) (node (lf 1089988771729391762) (lf 1044932977064558604) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2056431) (lf 229392)) (node (node (lf 15033704600) (lf 111063492804644) (lf 15033704600) (lf 15033704600)) (node (lf 1843297) (lf 1044926379994693668) (lf 1843297) (lf 1843297)) (lf 3309863) (lf 927851484602286104)) (node (node (lf 93696104730989123407855638) (lf 134148204101727) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16712016103) (lf 882803390747803698) (lf 16712016103) (lf 16712016103)) (lf 3490139) (lf 12214337590)))) (node (node (node (node (lf 548883) (lf 1116992771199991862) (lf 548883) (lf 548883)) (node (lf 16711622839) (lf 945837291111350280) (lf 16711622839) (lf 16711622839)) (node (lf 1639378441600868458) (lf 972885278900027460) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3211631)) (node (node (lf 3154255887) (lf 14362968150) (lf 3154255887) (lf 3154255887)) (node (lf 127557845983430) (lf 1098997064119549960) (lf 127557845983430) (lf 127557845983430)) (lf 113643491687329514818043960) (lf 13691543610)) (node (node (lf 119307280507029) (lf 120952453586952) (lf 119307280507029) (lf 119307280507029)) (node (lf 136904298930391) (lf 1044946171204288524) (lf 136904298930391) (lf 136904298930391)) (lf 3195139) (lf 13422690320)) (node (node (lf 1035927981061849222) (lf 990896932522786854) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1990887) (lf 1044936275599491108) (lf 1990887) (lf 1990887)) (lf 3473723) (lf 963853890657894424))) (node (node (node (lf 2483101701) (lf 13422690368) (lf 2483101701) (lf 2483101701)) (node (lf 516143) (lf 7248052232) (lf 516143) (lf 516143)) (node (lf 7852679251) (lf 1099005860212736104) (lf 7852679251) (lf 7852679251)) (lf 3219847)) (node (node (lf 5570207763) (lf 123159127523406) (lf 5570207763) (lf 5570207763)) (node (lf 120960038027460) (lf 990873288056143884) (lf 120960038027460) (lf 120960038027460)) (lf 9445854497302006923448) (lf 1671363)) (node (node (lf 18143888187405) (lf 107758515421196) (lf 18143888187405) (lf 18143888187405)) (node (lf 121510733439179) (lf 990873288056274964) (lf 121510733439179) (lf 121510733439179)) (lf 3326217) (lf 109961363554328)) (node (node (lf 1466419) (lf 945863686705791044) (lf 1466419) (lf 1466419)) (node (lf 6778560549) (lf 120953527566372) (lf 6778560549) (lf 6778560549)) (lf 3162439) (lf 1638428))) (node (node (node (lf 79187223900077411688054791) (lf 1015872) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1459221259480481796) (lf 990889780730806280) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 68727597867123) (lf 4496523280)) (node (node (lf 1243006692703223812) (lf 15033303136) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 6510206993) (lf 882796790993436684) (lf 6510206993) (lf 6510206993)) (lf 1056887) (lf 119857707188314)) (node (node (lf 8191210140627507527822) (lf 945860935041040404) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15034196186) (lf 972858890620960788) (lf 15034196186) (lf 15034196186)) (lf 3522845) (lf 9150404799263056248856)) (node (node (lf 2007189) (lf 115455969452114) (lf 2007189) (lf 2007189)) (node (lf 16040911047) (lf 972878680487821354) (lf 16040911047) (lf 16040911047)) (lf 3293521) (lf 1671214))) (node (node (node (lf 5033271307) (lf 14631370842) (lf 5033271307) (lf 5033271307)) (node (lf 127007486189767) (lf 107759387836424) (lf 127007486189767) (lf 127007486189767)) (lf 16577880279) (lf 1116982327987077144)) (node (node (lf 12282159251) (lf 105013292728328) (lf 12282159251) (lf 12282159251)) (node (lf 48934106587159) (lf 891813885987192844) (lf 48934106587159) (lf 48934106587159)) (lf 1958079) (lf 376848)) (node (node (lf 352291) (lf 118753631862820) (lf 352291) (lf 352291)) (node (lf 1013431976714764448) (lf 111055640805412) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359023) (lf 1008916277895102488)) (node (node (lf 7010591510958326464662) (lf 97859890413576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16712016073) (lf 972875383295377458) (lf 16712016073) (lf 16712016073)) (lf 3514795) (lf 112163609296950)))) (node (node (node (node (lf 1204357) (lf 1638458) (lf 1204357) (lf 1204357)) (node (lf 1515673) (lf 81371108376584) (lf 1515673) (lf 1515673)) (node (lf 7449960495) (lf 8117513257211776352326) (lf 7449960495) (lf 7449960495)) (lf 3539313)) (node (node (lf 5301723143) (lf 16644669560) (lf 5301723143) (lf 5301723143)) (node (lf 12175256455500754599946) (lf 127550597431304) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 136905775554777) (lf 10939760698)) (node (node (lf 7969822190145161576596) (lf 12818677768) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136903762043033) (lf 1044953867785797644) (lf 136903762043033) (lf 136903762043033)) (lf 3260675) (lf 13825064976)) (node (node (lf 15570763942) (lf 1098969576328912934) (lf 15570763942) (lf 15570763942)) (node (lf 1990819) (lf 1044942872669356068) (lf 1990819) (lf 1990819)) (lf 3375425) (lf 981868289972715544))) (node (node (node (lf 4630618117) (lf 117661435084864) (lf 4630618117) (lf 4630618117)) (node (lf 11806492703664705568800) (lf 972868784883023880) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7718199347) (lf 3506557)) (node (node (lf 10134659219) (lf 8265123242996786741326) (lf 10134659219) (lf 10134659219)) (node (lf 14765629636) (lf 2818867212) (lf 14765629636) (lf 14765629636)) (lf 8389615707) (lf 13691543676)) (node (node (lf 778273) (lf 120959097602060) (lf 778273) (lf 778273)) (node (lf 138003407855819) (lf 747678909252026388) (lf 138003407855819) (lf 138003407855819)) (lf 3293453) (lf 1008889885857382424)) (node (node (lf 11289920815357025861650) (lf 1098986074036666436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134155989721284) (lf 134148204101668) (lf 134155989721284) (lf 134155989721284)) (lf 3293511) (lf 1671196))) (node (node (node (lf 13355901063) (lf 136347495825472) (lf 13355901063) (lf 13355901063)) (node (lf 125907571875973) (lf 882806686598234120) (lf 125907571875973) (lf 125907571875973)) (lf 16712114419) (lf 13691543568)) (node (node (lf 83572884127876) (lf 1015920) (lf 83572884127876) (lf 83572884127876)) (node (lf 184724396556304) (lf 91266713174028) (lf 184724396556304) (lf 184724396556304)) (lf 1007711) (lf 819738698689216528)) (node (node (lf 6509830173) (lf 105014500835364) (lf 6509830173) (lf 6509830173)) (node (lf 794719) (lf 9003056024455457079316) (lf 794719) (lf 794719)) (lf 3522847) (lf 1116976278525132824)) (node (node (lf 31339772796951) (lf 1044956072647655516) (lf 31339772796951) (lf 31339772796951)) (node (lf 15503777959) (lf 107759387836458) (lf 15503777959) (lf 15503777959)) (lf 3277139) (lf 15033172014))) (node (node (node (lf 5033517067) (lf 1638524) (lf 5033517067) (lf 5033517067)) (node (lf 127008023109831) (lf 108858899480584) (lf 127008023109831) (lf 127008023109831)) (lf 16577650871) (lf 13691543580)) (node (node (lf 14429905047) (lf 105014500835336) (lf 14429905047) (lf 14429905047)) (node (lf 9076798002144061571270) (lf 1044936275599491084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658067569) (lf 1116992771199516688)) (node (node (lf 160531180961796) (lf 127550328922148) (lf 160531180961796) (lf 160531180961796)) (node (lf 843877) (lf 127550328487972) (lf 843877) (lf 843877)) (lf 3522863) (lf 13691453464)) (node (node (lf 9076653868811560468630) (lf 115454223941640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8255283307) (lf 9003056040948131495986) (lf 8255283307) (lf 8255283307)) (lf 3309923) (lf 1117002670965456950)))) (node (node (node (node (lf 1335431) (lf 15033172026) (lf 1335431) (lf 1335431)) (node (lf 32439015923739) (lf 101158828146696) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911055) (lf 8560280157574954451026) (lf 16040911055) (lf 16040911055)) (lf 3342709)) (node (node (lf 113259295359110) (lf 117661435396182) (lf 113259295359110) (lf 113259295359110)) (node (lf 113813212455051) (lf 747678904554258444) (lf 113813212455051) (lf 113813212455051)) (lf 141303956283609) (lf 119857706909760)) (node (node (lf 3959660571) (lf 134148203995144) (lf 3959660571) (lf 3959660571)) (node (lf 136903761928345) (lf 127550597431308) (lf 136903761928345) (lf 136903761928345)) (lf 3326211) (lf 15033171984)) (node (node (lf 10994736881380117200906) (lf 127556167467050) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852597349) (lf 108858899480612) (lf 7852597349) (lf 7852597349)) (lf 3522881) (lf 1116976278794076184))) (node (node (node (lf 13221666949) (lf 13691224128) (lf 13221666949) (lf 13221666949)) (node (lf 614467) (lf 107756703268872) (lf 614467) (lf 614467)) (lf 16443662515) (lf 3408255)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (node (lf 131405532717255) (lf 115454224138252) (lf 131405532717255) (lf 131405532717255)) (lf 16846250203) (lf 15033720928)) (node (node (lf 1319063) (lf 12818677772) (lf 1319063) (lf 1319063)) (node (lf 9224371956382669815962) (lf 972858889278406676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293461) (lf 109961363701784)) (node (node (lf 1089971177395601554) (lf 1098987168514957382) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7047274535) (lf 7231952430489609371686) (lf 7047274535) (lf 7047274535)) (lf 3244363) (lf 16643981340))) (node (node (node (lf 9739988966106397196292) (lf 123158994157664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026930679425286276) (lf 972878680487821320) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8121147507) (lf 123156241842192)) (node (node (lf 3691175943) (lf 9150566962934502342742) (lf 3691175943) (lf 3691175943)) (node (lf 12470512453668770955282) (lf 7248101388) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2105591) (lf 1008889885857349648)) (node (node (lf 4362346513) (lf 107764957872164) (lf 4362346513) (lf 4362346513)) (node (lf 1843423) (lf 828753594659684388) (lf 1843423) (lf 1843423)) (lf 3260709) (lf 1008889885857677336)) (node (node (lf 65424767508503) (lf 127550597431391) (lf 65424767508503) (lf 65424767508503)) (node (lf 1621357445551800420) (lf 127550597431338) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3227993) (lf 109963377066038))) (node (node (node (lf 15944059559947) (lf 119860190117978) (lf 15944059559947) (lf 15944059559947)) (node (lf 8486466157489704943750) (lf 111057922768904) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66528440393785) (lf 10939760668)) (node (node (lf 31338296188949) (lf 107758515421192) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076798001593970114710) (lf 945863679390810124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034785) (lf 524304)) (node (node (lf 1315106069256880132) (lf 134148203995172) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 942183) (lf 1044932977064558628) (lf 942183) (lf 942183)) (lf 3359031) (lf 927825094444171288)) (node (node (lf 66524279136281) (lf 7247855624) (lf 66524279136281) (lf 66524279136281)) (node (lf 7181262891) (lf 8117540271112959230008) (lf 7181262891) (lf 7181262891)) (lf 3309929) (lf 9150512902146787754038))))) (node (node (node (node (node (lf 90119) (lf 8043744286519220420662) (lf 90119) (lf 90119)) (node (lf 1405189058732695576) (lf 882786895388639240) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 68727060930661) (lf 1044936275868319800) (lf 68727060930661) (lf 68727060930661)) (lf 3260781)) (node (node (lf 1206980094371930116) (lf 136352864600176) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1044953874296258756) (lf 990910671452045320) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 66527500640313) (lf 100066497790006)) (node (node (lf 48932092846089) (lf 115455096930312) (lf 48932092846089) (lf 48932092846089)) (node (lf 66526963769369) (lf 1098986069003108364) (lf 66526963769369) (lf 66526963769369)) (lf 17249009888) (lf 113263120072720)) (node (node (lf 10847144912192639614982) (lf 909832139229970470) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1925349) (lf 945857082320945188) (lf 1925349) (lf 1925349)) (lf 3359035) (lf 136349643374616))) (node (node (node (lf 1089541) (lf 1638464) (lf 1089541) (lf 1089541)) (node (lf 532543) (lf 118753161674760) (lf 532543) (lf 532543)) (node (lf 8657969261) (lf 1044953868054364248) (lf 8657969261) (lf 8657969261)) (lf 3506553)) (node (node (lf 1204243) (lf 13691224176) (lf 1204243) (lf 1204243)) (node (lf 129206509461643) (lf 909808493555515404) (lf 129206509461643) (lf 129206509461643)) (lf 9445854497302812360888) (lf 1638435)) (node (node (lf 14698111115) (lf 12818137100) (lf 14698111115) (lf 14698111115)) (node (lf 104575551798932480008470554) (lf 828743699055018004) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3227913) (lf 1117015860944044048)) (node (node (lf 11142328850567594852390) (lf 882810542673657912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7315693605) (lf 118754504278052) (lf 7315693605) (lf 7315693605)) (lf 3260741) (lf 524316))) (node (node (node (lf 4764803079) (lf 15033172032) (lf 4764803079) (lf 4764803079)) (node (lf 1728707) (lf 828760191729549320) (lf 1728707) (lf 1728707)) (lf 16309182643) (lf 10939293760)) (node (node (lf 15944596496403) (lf 14630649946) (lf 15944596496403) (lf 15944596496403)) (node (lf 1071978770998018190) (lf 134148203511820) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 14020102025499227619436) (lf 16643981347)) (node (node (lf 1237135) (lf 860278798225293332) (lf 1237135) (lf 1237135)) (node (lf 68725987057693) (lf 828743702544842772) (lf 68725987057693) (lf 68725987057693)) (lf 3490073) (lf 7896026202248525037592)) (node (node (lf 16443138197) (lf 990907379560972370) (lf 16443138197) (lf 16443138197)) (node (lf 16577798375) (lf 1098969576329019430) (lf 16577798375) (lf 16577798375)) (lf 3211601) (lf 524334))) (node (node (node (lf 1138699) (lf 113263120351310) (lf 1138699) (lf 1138699)) (node (lf 12027736546106338197510) (lf 891820483057057800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712130791) (lf 819744752580083736)) (node (node (lf 10268893319) (lf 107764958093380) (lf 10268893319) (lf 10268893319)) (node (lf 1089990970752647314) (lf 97863783038988) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2023663) (lf 123151744991248)) (node (node (lf 1335331) (lf 111057050353700) (lf 1335331) (lf 1335331)) (node (lf 106390194929471084095537184) (lf 91266713174052) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326247) (lf 13423018008)) (node (node (lf 93696104730989123407757334) (lf 81365202731016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15638257865) (lf 9002893911361545863218) (lf 15638257865) (lf 15638257865)) (lf 3277149) (lf 1008906378532094006)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422297146) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416639129) (lf 972858889278226440) (lf 12416639129) (lf 12416639129)) (node (lf 1639378441399517284) (lf 1044942872938086468) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3285391)) (node (node (lf 3154239499) (lf 14631403610) (lf 3154239499) (lf 3154239499)) (node (lf 127557845983428) (lf 1044956066809085960) (lf 127557845983428) (lf 127557845983428)) (lf 113643749955258445145505848) (lf 119857706909754)) (node (node (lf 119307817394325) (lf 120959097602056) (lf 119307817394325) (lf 119307817394325)) (node (lf 123709622509721) (lf 115455969345548) (lf 123709622509721) (lf 123709622509721)) (lf 3219847) (lf 136352864600080)) (node (node (lf 1515687) (lf 1044940128051331110) (lf 1515687) (lf 1515687)) (node (lf 1892515) (lf 101162317971492) (lf 1892515) (lf 1892515)) (lf 3506491) (lf 9150548914451132366872))) (node (node (node (lf 4630585349) (lf 136352864600128) (lf 4630585349) (lf 4630585349)) (node (lf 1564855) (lf 134148203511816) (lf 1564855) (lf 1564855)) (lf 7852679219) (lf 3375485)) (node (node (lf 3422740499) (lf 13825343566) (lf 3422740499) (lf 3422740499)) (node (lf 120960038027460) (lf 1044916484389896204) (lf 120960038027460) (lf 120960038027460)) (lf 9445854496202495295672) (lf 123158993854560)) (node (node (lf 51129237020685) (lf 108864469516300) (lf 51129237020685) (lf 51129237020685)) (node (lf 121510733439131) (lf 1044916484390027284) (lf 121510733439131) (lf 121510733439131)) (lf 3178765) (lf 927825091356753944)) (node (node (lf 32439284424723) (lf 1044942878508122180) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443580645) (lf 1098999263142838308) (lf 16443580645) (lf 16443580645)) (lf 3211591) (lf 123158724870172))) (node (node (node (lf 11208351879) (lf 981902372551442496) (lf 11208351879) (lf 11208351879)) (node (lf 1459221259480481796) (lf 1044932977064558600) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13724936103172250681444) (lf 100066497314832)) (node (node (lf 1243008891726479364) (lf 136354475212896) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7583948817) (lf 891803990382395404) (lf 7583948817) (lf 7583948817)) (lf 1056863) (lf 123156242071648)) (node (node (lf 2214830105) (lf 1044940126843371540) (lf 2214830105) (lf 2214830105)) (node (lf 14832845004) (lf 8560280123490093989908) (lf 14832845004) (lf 14832845004)) (lf 3359007) (lf 109961363800088)) (node (node (lf 134152768077972) (lf 1098993770618060882) (lf 134152768077972) (lf 134152768077972)) (node (lf 16040911015) (lf 101162317971498) (lf 16040911015) (lf 16040911015)) (lf 3342673) (lf 13825065006))) (node (node (node (lf 2885804043) (lf 15034024032) (lf 2885804043) (lf 2885804043)) (node (lf 113812943986823) (lf 1098986069003108360) (lf 113812943986823) (lf 113812943986823)) (lf 16577880247) (lf 100066497314844)) (node (node (lf 14429642899) (lf 81370235961352) (lf 14429642899) (lf 14429642899)) (node (lf 119311441748167) (lf 945857082320945164) (lf 119311441748167) (lf 119311441748167)) (lf 9445859000902036996286) (lf 100059853537296)) (node (node (lf 417827) (lf 120959097602084) (lf 417827) (lf 417827)) (node (lf 9445746397716005191840) (lf 115454224187428) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3408175) (lf 109961364242456)) (node (node (lf 9076653869361651925158) (lf 101158827950088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117020816129425608) (lf 9002983983354093436978) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162467) (lf 927851486615552054)))) (node (node (node (node (lf 1335429) (lf 123158724870202) (lf 1335429) (lf 1335429)) (node (lf 2039993) (lf 1098959680723648520) (lf 2039993) (lf 2039993)) (node (lf 7449731119) (lf 9003002008747719229510) (lf 7449731119) (lf 7449731119)) (lf 3178869)) (node (node (lf 5301985295) (lf 1671292) (lf 5301985295) (lf 5301985295)) (node (lf 12175328513094792527882) (lf 1099005860212703240) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 136905775456473) (lf 13422321728)) (node (node (lf 972878684850667668) (lf 7248535560) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 136904298930377) (lf 118754504278028) (lf 136904298930377) (lf 136904298930377)) (lf 3285391) (lf 1117005965339246608)) (node (node (lf 32438747488267) (lf 105015708942378) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929278100447367282850) (lf 107759387836452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193) (lf 9150593950447406153752))) (node (node (node (lf 2483200005) (lf 123158993305664) (lf 2483200005) (lf 2483200005)) (node (lf 1441222253865320480) (lf 91266713174024) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16577896691) (lf 3539325)) (node (node (lf 10403094675) (lf 9150593980134220103758) (lf 10403094675) (lf 10403094675)) (node (lf 1695823) (lf 97859890610188) (lf 1695823) (lf 1695823)) (lf 8389615675) (lf 13825761358)) (node (node (lf 221199) (lf 127550328659980) (lf 221199) (lf 221199)) (node (lf 9224371956933029675210) (lf 828743699055067156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326221) (lf 83570400133144)) (node (node (lf 12282388627) (lf 1098986069003329604) (lf 12282388627) (lf 12282388627)) (node (lf 1892455) (lf 945847186716180518) (lf 1892455) (lf 1892455)) (lf 3342663) (lf 14630469660))) (node (node (node (lf 13356032135) (lf 136347764326464) (lf 13356032135) (lf 13356032135)) (node (lf 125907840311429) (lf 891813885987192840) (lf 125907840311429) (lf 125907840311429)) (lf 16712114405) (lf 1335312)) (node (node (lf 1237015) (lf 16644014200) (lf 1237015) (lf 1237015)) (node (lf 1728595) (lf 101158828195852) (lf 1728595) (lf 1728595)) (lf 974943) (lf 83567178874896)) (node (node (lf 2214797329) (lf 12818137124) (lf 2214797329) (lf 2214797329)) (node (lf 778331) (lf 1098959680724369428) (lf 778331) (lf 778331)) (lf 3178789) (lf 109961363849240)) (node (node (lf 65424767508531) (lf 120959097733212) (lf 65424767508531) (lf 65424767508531)) (node (lf 1908841) (lf 115455969345578) (lf 1908841) (lf 1908841)) (lf 3293523) (lf 917550))) (node (node (node (lf 13624270987) (lf 981902379933450326) (lf 13624270987) (lf 13624270987)) (node (lf 7896134315035445444742) (lf 1098987168514752520) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2039929) (lf 119857706909724)) (node (node (lf 1253401) (lf 12818137096) (lf 1253401) (lf 1253401)) (node (lf 8191327264458147414166) (lf 101162317971468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658067553) (lf 4295442448)) (node (node (lf 160535408844834) (lf 12818677796) (lf 160535408844834) (lf 160535408844834)) (node (lf 876645) (lf 7248101412) (lf 876645) (lf 876645)) (lf 3162419) (lf 1117004867975446552)) (node (node (lf 1515577) (lf 118753161478152) (lf 1515577) (lf 1515577)) (node (lf 7315742795) (lf 1098976173398786098) (lf 7315742795) (lf 7315742795)) (lf 3342691) (lf 13691699254)))) (node (node (node (node (lf 1204363) (lf 917562) (lf 1204363) (lf 1204363)) (node (lf 67623924949035) (lf 107756703219720) (lf 67623924949035) (lf 67623924949035)) (node (lf 131407344877774) (lf 1098993765584830546) (lf 131407344877774) (lf 131407344877774)) (lf 3252619)) (node (node (lf 1140973581) (lf 1008926176989413466) (lf 1140973581) (lf 1140973581)) (node (lf 129207314784459) (lf 81366679191564) (lf 129207314784459) (lf 129207314784459)) (lf 136905641238745) (lf 123156241842240)) (node (node (lf 6107144219) (lf 105013292728332) (lf 6107144219) (lf 6107144219)) (node (lf 1117015867454570648) (lf 1099005860212703244) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3350935) (lf 917520)) (node (node (lf 25841409253391) (lf 882810542271004722) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047258181) (lf 115455969345572) (lf 7047258181) (lf 7047258181)) (lf 3547567) (lf 376860))) (node (node (node (lf 13154549893) (lf 13825065024) (lf 13154549893) (lf 13154549893)) (node (lf 680003) (lf 115454224187400) (lf 680003) (lf 680003)) (lf 16577880275) (lf 3473791)) (node (node (lf 12013756563) (lf 14362214486) (lf 12013756563) (lf 12013756563)) (node (lf 113813078204559) (lf 118753161674764) (lf 113813078204559) (lf 113813078204559)) (lf 138004951548122) (lf 15033983072)) (node (node (lf 1319055) (lf 7248535564) (lf 1319055) (lf 1319055)) (node (lf 1810525) (lf 990873288056324116) (lf 1810525) (lf 1810525)) (lf 3326229) (lf 10200924184)) (node (node (lf 1515699) (lf 1044946177043005514) (lf 1515699) (lf 1515699)) (node (lf 7986798663) (lf 828753598149492774) (lf 7986798663) (lf 7986798663)) (lf 3260747) (lf 1015836))) (node (node (node (lf 1188959098322862084) (lf 13691846768) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1026932878448541828) (lf 990893079265738760) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8121147479) (lf 10939662352)) (node (node (lf 5838659591) (lf 1008926170815397978) (lf 5838659591) (lf 5838659591)) (node (lf 133605361377491) (lf 828760191729549324) (lf 133605361377491) (lf 133605361377491)) (lf 2105583) (lf 1116976278524854288)) (node (node (lf 6509830161) (lf 107758515421220) (lf 6509830161) (lf 6509830161)) (node (lf 1827035) (lf 891803990382395428) (lf 1827035) (lf 1827035)) (lf 3309861) (lf 83570400428056)) (node (node (lf 30239992635415) (lf 1099005865245966440) (lf 30239992635415) (lf 30239992635415)) (node (lf 1621361843598311524) (lf 134148204101674) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3277145) (lf 109963377115190))) (node (node (node (lf 15944059559941) (lf 1117012567778066522) (lf 15944059559941) (lf 15944059559941)) (node (lf 119310502125765) (lf 1098989367538040840) (lf 119310502125765) (lf 119310502125765)) (lf 70926621122665) (lf 1335342)) (node (node (lf 31337759285257) (lf 108864469516296) (lf 31337759285257) (lf 31337759285257)) (node (lf 1777753) (lf 972885277557686284) (lf 1777753) (lf 1777753)) (lf 8658034753) (lf 119852807749648)) (node (node (lf 1368103) (lf 105014500868134) (lf 1368103) (lf 1368103)) (node (lf 942187) (lf 97863783039012) (lf 942187) (lf 942187)) (lf 3424567) (lf 117657945423896)) (node (node (lf 66524816023577) (lf 134148203315208) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040943819) (lf 972878681830260792) (lf 16040943819) (lf 16040943819)) (lf 3342697) (lf 123157516910646))))) (node (node (node (node (node (lf 155655) (lf 8265123229802647207990) (lf 155655) (lf 155655)) (node (lf 1515703) (lf 891794094777597960) (lf 1515703) (lf 1515703)) (node (lf 13429788193594314408036) (lf 9003056044246666379320) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309933)) (node (node (lf 1171471) (lf 136352864632952) (lf 1171471) (lf 1171471)) (node (lf 118760746303684) (lf 1044953867785797640) (lf 118760746303684) (lf 118760746303684)) (lf 113643749955258445950943288) (lf 100066497888310)) (node (node (lf 84628054252200188107210772) (lf 118753161895944) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1549304248956297302) (lf 1044943972181000204) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3162371) (lf 1638416)) (node (node (lf 12282290311) (lf 945860936248999974) (lf 12282290311) (lf 12282290311)) (node (lf 1990885) (lf 972878680487821348) (lf 1990885) (lf 1990885)) (lf 3391803) (lf 10201563160))) (node (node (node (lf 872488965) (lf 119860189937728) (lf 872488965) (lf 872488965)) (node (lf 516155) (lf 120952453365768) (lf 516155) (lf 516155)) (node (lf 13577380161132323242088) (lf 1098997064119713880) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3539321)) (node (node (lf 1543675923) (lf 117661569302606) (lf 1543675923) (lf 1543675923)) (node (lf 8634058124478159274122) (lf 945837291111350284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 9445854497302812229816) (lf 123158725419104)) (node (node (lf 119857170497674) (lf 105015708942348) (lf 119857170497674) (lf 119857170497674)) (node (lf 104576584825608357357961242) (lf 882786895388770324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681) (lf 136347495825424)) (node (node (lf 11142328850567594852366) (lf 101162318291000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852564549) (lf 1098997064119549988) (lf 7852564549) (lf 7852564549)) (lf 3293509) (lf 123151745286172))) (node (node (node (lf 2617434119) (lf 917568) (lf 2617434119) (lf 2617434119)) (node (lf 178127595151426) (lf 882803388063301640) (lf 178127595151426) (lf 178127595151426)) (lf 9224480056519836713138) (lf 89620398407696)) (node (node (lf 10182728842672787832836) (lf 136354072559706) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8781650092016033906830) (lf 801731996492808204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14020102025499227619420) (lf 1008923975214694486)) (node (node (lf 1564823) (lf 105013292908564) (lf 1564823) (lf 1564823)) (node (lf 1567320846489067610) (lf 8560172037099036901396) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3375389) (lf 8264961083723387158552)) (node (node (lf 1515669) (lf 1044950575089516626) (lf 1515669) (lf 1515669)) (node (lf 15638257863) (lf 97863783039018) (lf 15638257863) (lf 15638257863)) (lf 3244369) (lf 1638446))) (node (node (node (lf 1006739467) (lf 1117005970708299854) (lf 1006739467) (lf 1006739467)) (node (lf 12027736550504384708614) (lf 972885277557686280) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712130775) (lf 89620398735384)) (node (node (lf 12282175639) (lf 12817891336) (lf 12282175639) (lf 12282175639)) (node (lf 1761367) (lf 1098976173398310924) (lf 1761367) (lf 1761367)) (lf 2023615) (lf 7516422160)) (node (node (lf 303139) (lf 115461539381284) (lf 303139) (lf 303139)) (node (lf 141302345474265) (lf 1098969576328445988) (lf 141302345474265) (lf 141302345474265)) (lf 3162411) (lf 963880281621315608)) (node (node (lf 100617327796375) (lf 2416017416) (lf 100617327796375) (lf 100617327796375)) (node (lf 16712016101) (lf 9002902918560800620594) (lf 16712016101) (lf 16712016101)) (lf 3318163) (lf 100063074844726)))) (node (node (node (node (lf 1106053) (lf 524346) (lf 1106053) (lf 1106053)) (node (lf 16711622839) (lf 990873288056143880) (lf 16711622839) (lf 16711622839)) (node (lf 1639378441600868452) (lf 9003056050843736145988) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375473)) (node (node (lf 5301723147) (lf 15034056800) (lf 5301723147) (lf 5301723147)) (node (lf 1663051) (lf 120953527566344) (lf 1663051) (lf 1663051)) (lf 113643749955257345633878072) (lf 123156241842234)) (node (node (lf 828750302635278484) (lf 127556167467016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136903762043081) (lf 1098993765584617484) (lf 136903762043081) (lf 136903762043081)) (lf 3227907) (lf 1671184)) (node (node (lf 1908903) (lf 105014501408806) (lf 1908903) (lf 1908903)) (node (lf 1990891) (lf 1098979471933243428) (lf 1990891) (lf 1990891)) (lf 3522875) (lf 8265123213309972791320))) (node (node (node (lf 1409392645) (lf 13422788672) (lf 1409392645) (lf 1409392645)) (node (lf 1441187619047669792) (lf 828753594659684360) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 7986896947) (lf 3391869)) (node (node (lf 5570224147) (lf 136353267253326) (lf 5570224147) (lf 5570224147)) (node (lf 13758972100) (lf 81371108376588) (lf 13758972100) (lf 13758972100)) (lf 2056315) (lf 123158994116704)) (node (node (lf 10478164982626875818004) (lf 115461539381260) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138003542139083) (lf 81371108507668) (lf 138003542139083) (lf 138003542139083)) (lf 3195149) (lf 10200776728)) (node (node (lf 63225878470707) (lf 107764958199876) (lf 63225878470707) (lf 63225878470707)) (node (lf 15638241477) (lf 127550597431332) (lf 15638241477) (lf 15638241477)) (lf 3227975) (lf 13422690332))) (node (node (node (lf 13355835527) (lf 1008926169741606976) (lf 13355835527) (lf 13355835527)) (node (lf 125907840344261) (lf 97863783038984) (lf 125907840344261) (lf 125907840344261)) (lf 1675405039932162148) (lf 10939219984)) (node (node (lf 10268876947) (lf 15033401440) (lf 10268876947) (lf 10268876947)) (node (lf 7584096273) (lf 945847186716147724) (lf 7584096273) (lf 7584096273)) (lf 1007735) (lf 10939760752)) (node (node (lf 2214830097) (lf 105013293449236) (lf 2214830097) (lf 2214830097)) (node (lf 15034196172) (lf 990873289130475540) (lf 15034196172) (lf 15034196172)) (lf 3473695) (lf 927825091356999704)) (node (node (lf 1499191) (lf 118760074477656) (lf 1499191) (lf 1499191)) (node (lf 16577781959) (lf 1098979471933243434) (lf 16577781959) (lf 16577781959)) (lf 3162451) (lf 14362001454))) (node (node (node (lf 2885902347) (lf 1638512) (lf 2885902347) (lf 2885902347)) (node (lf 127008023060679) (lf 972886377069330440) (lf 127008023060679) (lf 127008023060679)) (lf 16577781975) (lf 10939219996)) (node (node (lf 12282159239) (lf 12818087944) (lf 12282159239) (lf 12282159239)) (node (lf 135804116164807) (lf 972878680487821324) (lf 135804116164807) (lf 135804116164807)) (lf 2105473) (lf 109963377033232)) (node (node (lf 1368227) (lf 120952655151140) (lf 1368227) (lf 1368227)) (node (lf 1153045214564941984) (lf 118753161723940) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457327) (lf 1117002668952191000)) (node (node (lf 9076653869361651925142) (lf 107756703023112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925227) (lf 8560280139982768406578) (lf 1925227) (lf 1925227)) (lf 3228003) (lf 963880283634581558)))) (node (node (node (node (lf 1138823) (lf 1671226) (lf 1138823) (lf 1138823)) (node (lf 16711622809) (lf 91262015537160) (lf 16711622809) (lf 16711622809)) (node (lf 110620845065368920025317422) (lf 972888577434910794) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3277173)) (node (node (lf 13892706443) (lf 1008923977966157910) (lf 13892706443) (lf 13892706443)) (node (lf 120410416455883) (lf 134148204101640) (lf 120410416455883) (lf 120410416455883)) (lf 136905775325369) (lf 13691543616)) (node (node (lf 972878685320454294) (lf 134148203733000) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 123709622395033) (lf 1098997064119549964) (lf 123709622395033) (lf 123709622395033)) (lf 3293443) (lf 14362001424)) (node (node (lf 58827831894059) (lf 107764957872170) (lf 58827831894059) (lf 58827831894059)) (node (lf 1876069) (lf 1098986069003108388) (lf 1876069) (lf 1876069)) (lf 3440961) (lf 1008889887736987672))) (node (node (node (lf 4630683653) (lf 13691125824) (lf 4630683653) (lf 4630683653)) (node (lf 565315) (lf 1098969576328445960) (lf 565315) (lf 565315)) (lf 16846332147) (lf 3359103)) (node (node (lf 12013707411) (lf 1117005965339525198) (lf 12013707411) (lf 12013707411)) (node (lf 5302214727) (lf 101158828146700) (lf 5302214727) (lf 5302214727)) (lf 8255135803) (lf 113260637323342)) (node (node (lf 86441664369572614215221262) (lf 127556167467020) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9224371956933029675162) (lf 909808493555695636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178773) (lf 1116976278524887064)) (node (node (lf 16308953267) (lf 108864469827654) (lf 16308953267) (lf 16308953267)) (node (lf 7449944167) (lf 1098969576328478758) (lf 7449944167) (lf 7449944167)) (lf 3162443) (lf 15033171996))) (node (node (node (lf 891803995751956615) (lf 1671368) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1026932878649893058) (lf 909828284765110280) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136355885498596) (lf 548880)) (node (node (lf 3691192343) (lf 8265123247394833252438) (lf 3691192343) (lf 3691192343)) (node (lf 12470512453668972421186) (lf 107756703268876) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 115457138689183988937637950) (lf 109961363521552)) (node (node (lf 4362346521) (lf 105015306240036) (lf 4362346521) (lf 4362346521)) (node (lf 778327) (lf 91262283989028) (lf 778327) (lf 778327)) (lf 3195173) (lf 112160387104792)) (node (node (lf 31339772698647) (lf 1098999268176199772) (lf 31339772698647) (lf 31339772698647)) (node (lf 66528037642343) (lf 1098993765584617514) (lf 66528037642343) (lf 66528037642343)) (lf 3342675) (lf 16643981358))) (node (node (node (lf 13624369291) (lf 1008923977697722454) (lf 13624369291) (lf 13624369291)) (node (lf 8486430125394151096454) (lf 972888576092618760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528440393833) (lf 123156241842204)) (node (node (lf 13745439023113) (lf 105015708942344) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076798002144061571222) (lf 1098979471933243404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658067521) (lf 13422247952)) (node (node (lf 1315106069256880132) (lf 7248535588) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 942181) (lf 134148203560996) (lf 942181) (lf 942181)) (lf 3277107) (lf 113259898847256)) (node (node (lf 35737953558553) (lf 120952453169160) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315742763) (lf 882806689282687032) (lf 7315742763) (lf 7315742763)) (lf 3211625) (lf 1008918478931623990)))) (node (node (node (node (lf 1335435) (lf 1117012562409111610) (lf 1335435) (lf 1335435)) (node (lf 11585104751532957909018) (lf 108856349065224) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 62129856946281) (lf 8560280160873489334360) (lf 62129856946281) (lf 62129856946281)) (lf 3375481)) (node (node (lf 18143082815497) (lf 123158993436768) (lf 18143082815497) (lf 18143082815497)) (node (lf 120410282221707) (lf 828743699054886924) (lf 120410282221707) (lf 120410282221707)) (lf 141303956185305) (lf 10939662400)) (node (node (lf 3959644179) (lf 12818087948) (lf 3959644179) (lf 3959644179)) (node (lf 1117012018962432152) (lf 134148204101644) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3408135) (lf 16643981328)) (node (node (lf 61026049810471) (lf 990896933328093234) (lf 61026049810471) (lf 61026049810471)) (node (lf 7047258149) (lf 1098993765584617508) (lf 7047258149) (lf 7047258149)) (lf 3178821) (lf 100059853537308))) (node (node (node (lf 1105927) (lf 1117005965339246656) (lf 1105927) (lf 1105927)) (node (lf 1614019) (lf 118753161723912) (lf 1614019) (lf 1614019)) (lf 16577880243) (lf 3506559)) (node (node (lf 14161436819) (lf 136353804124246) (lf 14161436819) (lf 14161436819)) (node (lf 1071978770998051014) (lf 120952453365772) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 68727732084845) (lf 917539)) (node (node (lf 1564833) (lf 134153237331980) (lf 1564833) (lf 1564833)) (node (lf 68725987057755) (lf 81371108556820) (lf 68725987057755) (lf 68725987057755)) (lf 3227927) (lf 900819991233216536)) (node (node (lf 16443187379) (lf 111063493083210) (lf 16443187379) (lf 16443187379)) (node (lf 7986798631) (lf 8560172046994641551398) (lf 7986798631) (lf 7986798631)) (lf 3293515) (lf 136347495825436))) (node (node (node (lf 1188963496369373188) (lf 136353133691000) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 56630687883271) (lf 1044936275599491080) (lf 56630687883271) (lf 56630687883271)) (lf 8121147447) (lf 136350381572112)) (node (node (lf 5838921751) (lf 9150593986731289870426) (lf 5838921751) (lf 5838921751)) (node (lf 133605092909203) (lf 882803388063301644) (lf 133605092909203) (lf 133605092909203)) (lf 2105535) (lf 4295196688)) (node (node (lf 6510092321) (lf 108864469516324) (lf 6510092321) (lf 6510092321)) (node (lf 1827031) (lf 945847186716147748) (lf 1827031) (lf 1827031)) (lf 3326245) (lf 1116976278525181976)) (node (node (lf 65424633258023) (lf 1099005860212703327) (lf 65424633258023) (lf 65424633258023)) (node (lf 1621361844068098150) (lf 9002839868166017318962) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3342681) (lf 112162400370742))) (node (node (node (lf 9887580933094851559428) (lf 123158725001312) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 128106595147973) (lf 990907372917112840) (lf 128106595147973) (lf 128106595147973)) (lf 66528306077785) (lf 100066497396790)) (node (node (lf 48929945329673) (lf 111063492804616) (lf 48929945329673) (lf 48929945329673)) (node (lf 66526963769431) (lf 990899676335603724) (lf 66526963769431) (lf 66526963769431)) (lf 8657969217) (lf 123151745286160)) (node (node (lf 56628003266567) (lf 860285396503117862) (lf 56628003266567) (lf 56628003266567)) (node (lf 942147) (lf 1098976173398310948) (lf 942147) (lf 942147)) (lf 3473719) (lf 119856968712216)) (node (node (lf 1405158271937331224) (lf 81366276538376) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16846250187) (lf 8560280143281303289912) (lf 16846250187) (lf 16846250187)) (lf 3178861) (lf 12214730806))))))
set_option maxRecDepth 524288 in
private def p18952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8dc641460d806e325a2fbc3fb172d17ae1aa8c7c8bcf08e42fb45e3806a313a0bcc16702f1167601b8c7682e7059c0b941a78456069a0cdc16b033506660b5819884c308e413042678472099a0f2c22903c906160b48184830705a40c141a9845606a20d1c22b03450a5611d8294834b08ac0d241b382da06ca119c225046508c61128230845f08941174247846e091a16cc23d05b1098e11c826284cb08e413242d7847a0b5a192c35506490ca61aa83288a431674290459b8b3a166a2c7c59d0b1d15ce2ce8572826f17ac09b45498bd615222c8c5eb0bc515162f58544801b1644006455f8b22157a29ac5910a6914ae2c8852a8af316442bc45178bce145a2e5c5e70b9514ce2f385328bab179c2ea451b8c22146a2b7c6110add182e318862e8b0f18c42c345ed8c7217b228fc6390a3d178631c85e08b0b18e42c2457b8c7215ea2fac60d0c2d179630685e48bbb18342ee45838c1a160a2e3c61d0b8d16ee30e85ba8a63187429844178c56105a2ecc62b0bb1171631585c48b0318ac2c045518c521542283c6290a0d173e31485ce89af18f426b45f38c82135a2f8c63b09ad17be31f84d68bdb18dc26b44178c16105a1c0c5f10701154e2f783808aa317b41c0454f8bea0e022a6c5f3070104de2a881368a7f153c09b45218aa604da28fc54d026d038629f80e08097147c025451b8a42012a006c51b0019145e28b800c8a27144c006450f8a1e0032285c50b0019141e283800c999700ec621421f844e087a110c22704410c9e1aa8326852708ec149429184760a4216dc23d05b50d961a98364997f057c65f456986be15a2658c2451961314e11b8c5298f30e940bd4c75844e31e21aec23918e9096e1d7825a858f0d84163433586ba0cd212bc23f04ad0a9e12182a685830d8416042bf86c20afa162c361058907b611681ec83e308b40f841f3845a07ca0c5c16f03150b8612282e084f3090413c42fb86be0bea17cc35f05f10bde1af82f683d708b40f541ef845a07ba0ddc171037509ee120827a84ef090413b4275848209d2172c24505c90bce1af82f285eb0d7c17a436d86b60db219dc35d06750cde1ae833686730d7419c436b86b60daa1b4c35b06d10dbe1ad836e998709046614cc184223302626c35f189916de11685b68c4700ec61f45438c46150a2bec6230af93326227824b0b4e1862663c0a9196d331629d861887930f441e484a4998701541e9827a849708dc1254cc1845a11a407381ee997f0d4c280836485c709141714cbd82a232ee08d812e8a9716742a54c7b82be31ea65cc22d01ce07aa310c6230c4132de11b80370196325412542e3888a0b8a65ac35f08de09bc17c42e3817e0b8a63dc3530a020d9463d8234996704e40a0810e84bb0aa412e4cb181720b92657c3d1079a13b20d8c16d036132b612280b905c532ae12282e299530ee402283dd00be329e2fd85298bce14a228ec08b03510efe1df842f03be0e040c2851d0be932961ce83dc994705ac034819a97972f2c08280ff153d2f2e57780fd15512cd651c8b3501fe2f2a650c4e109b212aa64fc4f3098d15a607482f68acf08ec1fd85690acd092601982488acf05ac039819a849b0e8c1fb823702d601a4019819b0ace09322d3c5e70b4d327609c8141022d326e0558035189e326662480ca8a77179c29d4c97846e04b46298c77192b16a429ec5910a79324e1c4838b09793246208822b0116069a647c4f70465323611b824987460922645c06918c932261d283f702d601a40bd819918821552643c0ff01952e5e03981988aeb18a42ba411982320ea41d28c1082332e541d08b96822b045409d811883c708a40f14c858a461682641c02d049106e60118c39037207ba640c5930ad718e42b54c7f87fa107263ec11d065131ee2cc85e98bd617a263cc4b70242087a63bc0a9019905e61cf817898eb0f04024826698e705dc638c05d18df155c291c62b0a4512b6191834c895312b426d84a898db0f6c1bc840898d705dc1ba8c698c061562288c5590a2214c46324c6789861032632c02701420202631c3810bfe18a42f64c61898611420bac16702e905ee0b3803102f5317e1fa840898bb0fdc20445a38b46180e30e860298af108c1ed456798ae159a28cc5a70a32316e2ae81768a2b145430b84508b6f11cc07981ee8a1316dc2848c598aaa05da62bc6290b3d3156211840898a70e9c01b824c98a302ac0664c4f875205ea626c47301e60bda625c0cd1893156c29cc60d0a71127e0968084881f08a406b845f03ca12342bd86390c3d0dc61ad83708817125424f84ec86eb103c1ba840a988f0fd4206425b847e0a0c12d45b386f20f6a05ac0b50166052a12cc23f04b115960738209021d0b0e1b082c28a3b14742b245638ac6179c2d94c458c5216da621c23f04b916ae28485aa987f08fc61f4c418c52159a2e9c5150ba517de1dc82648a1b14342fb45778a2a15da2d6c50d0b5916fe11f825a8ad30a542df8568987f0ec412e45bf8a3216fa61ecb27038e2e022b0c6290ac130ee1dd83dc81e303b40788022987303bc0758022986f03940718022986b0d7414b82c28c5b161431c862c846b089411a4c3381ce045a0bbc16702ed30c642d82cf0e0530be0268051029530b66168c2f004e00ac54c4c2f985a27fc01889e4985b00a4017803513cd) (ReplayFast.packedGroup 6 0x6be4db898f1af614441cf81770aae14340d789458772315a0d7cd7b131e14441cf81af02ee15742998529128a23f44968ca798ca0284002805c936f263c6bd8511073e06bc4a2893b136e244c0228c73814231ca4cdc05d194e0f6a4c7cd7b006200ac4734511931e27644c78d7b126e0e94487802b133605dc03485109aff14cc6324d7d87ee266a6bdc975131e25c40d7894512be25546bcc3f707320ee421183db19b610226bbc00f0b7d179e02283b90bcd35d66378d289ae710e46554d718fba07ec4164d6f893a0fb26b6c0a90156255c6a689669ad701a44cb4d69805a092c642805c9acf359c1cf839d12b5359e4d683ab12e1355e6ab85fc9acb02c42834d63808a017a6b0c03501fa347a6afc55d0b4e18426aec0690101179e2f3805d059a0f6a6a4c02b02f134be2ac86030811339e697862a93230fdc2a8498f831e06ba4c6c3fb05291dd63ba88398ff207dc0fd8838930302a44c08cc50c5d26061cd89808b63174c2d8498b873e339c0bc498586b2025409b46d38da607e436a4981885a354a4a9c3a913b917562ea855c8a2f145c2ae4945845a248e1e98055031506be4c789231a92254c4c0898b035e251463c85590c0618a44c249838abe05da4c0c953130235544c14985839626424c0c1af128a263c4c28981131a108c6a48ccb072e254c6adc4090c12355e2af8174930b254c6ab89830552263c4c28923074a35240188c7900d635662aa855d0ab231142998603052a020416684089aaf254c6aac3ab0a31323e676812e930f041402f4981875e332a4bfc06b11e71574299808284c30ee4130440f80d631920d7c98712a600d46ab85550aba156c2ba853b0bea0334065840f035e23cc4c841af835e05446478451089e13dc0fe82331302165c0de857d12fe2c440d8440f881e254a479c98712a600d44798d570aba14ec06580fd1aa9355e69489529aab07244c04d5388fe113a4bec1770ab2180c62a41af92a606bc4c6839f12fa00d40bb85590c06263c6a48c5492fb25140e381af0325203e29c855b1a5106be4a981af081f0e944c741af881e26444be822d101e1f8c0d781c312fd262621c845692fb103c4c8895312fa00d40bb855d0a7615542ba8987019607240e1898112fe04040d8898903f61274424440f991e254c4be803502ee156c2fa855d0a76103c2284c8f885a323c4bf440f92fa261c116840f0fc5261e05580a9130e35344bf4d518506353e1d78256881f254c01a83d5089e032c278840f01fe23ca6a6c22d1a9702fc22281ba991f08b4214842b037602fc4c3497d924625144c78d4912a6072c4c883a9038225fc63c8c8f0ab2130c301840912fa31e42ae85330aaa31040188c89194601a46a1821b082202040a7851d025e15242b8425b8076096a647cd49191e254a6a4c3f712f9351e0b98d3f9a7e02023f3c85303f61f9a6a2c0cb198a113a6a1c069010535061fb8ca29a7f14c42ac4d3d825a03321ecc40906f20f62133c3b9008a099a696c147027e34b414181169a7700d40658c4902ed34b61d78147027e34b2656c2ed195934e617682811a6f0f1c13c4d35886602c416c4d33828e04fc08b4d3182ee113c697c5f50ab534b62df803b021d219611384b50bd91c2e2cd85f28e0b1c2c3828863059a1c22382c2cf05921c12385c70b10ca0b2c43f451980721464123444385be0bea21fc443087d34ae25a84c89a5300d40b94d2789ba0dc2692c5070a6e032a691c1410675348603a82ae9a3f017c68ecc6f02ed346e28184a69a33046c25a821e83cb118406f81e49a2f0d140984d159872008c0da81ee9a270d0c4674b1183f6035c22f81e491c3238460284831855238623f8485181122de18188ba916b03cc17d4739867e1ce2433c70d110a0b344334727862e16fa392cb1115091c5638a88e10e4e0b2c45b47158e2a0b3c16688b48e2b1c941648714990f025c6434d0981be3422688c2cf1101343e1108cd38b0e1652451c4b719a51c4638888a1059e228a686c15b192213fc2b585930465342e02181849a0334040974d0988c2078a682c2971a09341e06f84610c79341626c84dd1a070ce40a182c29a0315242c64cff8b0e15b266ac11b096a33540984cfd80860eec2a64cfb81d218e267cc2270b0a147c10f80d5035607ba67bc0810a6b14d42d44cf58a1a1682588c0a1162133ce1e7827885d7164408e84b3026e0bac1934cf181ce044a142c269050933be11a813119db15242cc4ce38236338a675c5350c1133a623584ec887f10fc2764ce787ba3396286855698b3141c62c4ce3896a0882670c3b10b7d337e11a84c919bb182c2ca4cdb8a1a180266cc145021d335e07381ee99ab13242a5863499a704841944cd181ce07c2667c4f7046933361e98278999304741a18c9b89660ca264bc3a5191f31e4634cc690819321e14d8078990709a416284e505f131f60a88c7789fe08d2309c59b0c25319e0b0831706e115162a2859898c310540d44c4f8ba616925cbc4b3064d19060a281168c7f0acc15782970695153628b854c8c7b04dc2f7463b874e332231cc26905f118de26383a1099106e611681b8877f05a41df4631805631ca317c029190d127e017849e881f07ec207462b87423182314c3a118cd159e039856684bb090c12e451d8456147230ec225191d185e0b38c9a8c23)) (q (ReplayFast.packedGroup 6 0x78a50cc18703e1285e0ab81068da305440ad81570da1284620c839494130d2414b8d0506de04e409e833909c60b0a503c43b08ad26460fc81f70f2925f621681b0922f02ac69d443188621eda2e9c8ad0ba6232a485c03502ed241e05481b0916f00dc125859f0aea02a40d88b11196d16d629585b48f2f00ac0218d1e8f2705ac1cc89908e730d144614733846e263c2d182488e63009c6544619808618c230ac2b70bb114d612585350105181e1cc8c568c0b0eec1ed45f7808602846b445eb873e05ea2ecc0490782099229fc42b0a7e31422ebc50f0bab16ec14a45d1860a22da1b0c3b50aa10d6e1ad83610ba222ac46582cd0e3517462e882c90ba70b2c38e45d186c222b416787128b7b00ac68e8d628aa714542d240938f021ddc1648782811f023c04985068a7f3314228453983de07c40db852583120e5212fc25f0a4a1e3c1a287928a4b0d041a187968a3717642d045098a621492256c4ff046111de66e84c6889b347403142e181720b82218c7bd067e1ed21c0c4f70966337a16cc3a31b050ae621884b5036509d602a8ccc84bf1cc439c873282ff08340f8409199ea0f6a025c55100d205ac6208ca3033208f42e7850705b60b6406e809102fe097c63a8587009509560bb810980d60fd46ac40c9819228b412a8109004a09d415c8a7c84eb01ac0648025145a09d41bb837d07022a5a1f9c3c704ed09d6064827514850e066ac8c7884eb03241c08a7d122e246c5168255004a2a5c1d283fb00d6059c055823d18f209d46448555025604a42e785070aa20fcc16c80dd0122097c28d853e87e70fec62085070aa205fc2fb4381819228b412a8109004a0ae61548a9715220e9415c83758a66316a15cc12d1a86290a13acc4b18f1032612a842b0156042411e80c9076a0ae451583a104ea0b642e885d30b9e16ec30a862b144e0aa451083f5052a0e0415b8169143e0f4c50b4275885602ac1288025001e0b9c1ba86150c32311429d8c51025a289c154827486eb0b9c1d08251004a003c3158375144e14dc1548c4504eb288414a82b5056e09d450f437585ce113c0658475060603d428442b9876a10ac0558251004a08f40b383a90572369463c8da10aaa15742ad85cf0aa214ec2fa82d905b60fc41fa83f318a218ac228844f06ae17ac260830308ba164448385ee85730ea40b38251004a0dd415c40c984aa04241288025019228ac1d483750ab605da1bac42b015617d429c85d3089e032c16c8475060603d4173831f1511032612a842b015604241288025074211dc0648da518f236842aa855b0ab2173c2fa860305b218ac2278303150e2a141548dab14ed032623b8a29004a0e8412a810904a2003c21184ad0552289c09684c3019218141ba40c9885602ac2fa85390ba6032422682d901ea11d423f82e70a130c7c51244ad874228842ea8dad052911de1d08255085602ac0848251004a003c11e84770a1212b451382a9144201ac2ea82950b8216f42dd85d305b20b9c13c86a5143e003412f8552895b12b431445d5856a0adc13b8a1e8a13042423b83f7143112b60968da70c0d11de1d0842b04a2094c63c855b0bea113c23a83ec84ab0424128803b004a003c11e89ff142a059c1d4842b04aa284423b82a9142628242568509052a0ad415b8277140d12b61fa83b5078e154c50385bb056e0a5223bc03b142a27fc0128a0f142611dc1fb8a0088ef0ea4288862884ab00ec509803b142a042401d89ff08560ea40b38025047a108c12a847707ea28241548a0f098631aa12ac3a906f225f2084c03b0212284c12a89b7142111de6318c5484ab00ec129825705aa0a0c13f8a0d04aa281a191c47f060d04261298257004a0b54084828304fe0c8c545825514e90c8e055842b08ee059c1918a8914e60ba42ea4323875210ac0558c791b4215542ad85cf0bea0b6416d862b089e0c8c1818da888ef0b545128a1f04ab0ba444582f305ea136c233813b01d2224c1b88773060a223a084c02504aa042451589b71451042621580ab02122a4c63c85550ab6173c2fa82db0c560c8c1a68a8c821310ac055810908ee2a3c0bc85550b9e12b416d447782ce04b462885390573156c2f14109875210ac0558c791b42175c2aa855d0ab60b6416d8c450a7617d41ab80d9064631446a9862b08a2113c0958129098212fc240847702120d342a0890b0bc217b428f832905720a524a2c399128a33940bb4255952a26dc54b425384aa094c42b4db1842a0c82042c0a1010936be035808098e731cc0028c649b5b31142ff8dab87ea31520c1c3bb0086060a14ac06b07ea0a524dbc4231121175e4db85d69b530d345424da78a763142685c3bb1a15368e065844f05b203d46d14da5885602ac0b386170bc603d42aa855b0b9e17d416c844f1b470b9c23a831e9b43326463c45d585b217542f148b588e622d26cfc031005627ba6cec9291aaa247a6cdcccf0a3e164a677c15119dd36661d5803902ed365e0e882029b2b03fc02f4d93875600e41254d918b36189a6c7c4fd1b1b1224313859b0465362e27e82329b130e141c784569b0f0fdc2064d85814a06c2642c24b190a017a6c1c24b0b4610224c1c1fb03fa1f8a02dc04301fa016a30dc9830c3535ee6bd81ae9b03010c02f4d7b82fa064a4dbc55f02f1263e1fb86288c131024288c9830c11) (ReplayFast.packedGroup 6 0xe42dc8901120a0cac65885e311d90e5e2d085c506b20d4c16980a112420e5c28c487b872e184448a88f100723232434c5a50bca21a41a38d5512dd21a66aa897685af0d541ab842b05ad0d1e1aa8353068d16e61aa8357085616e4646434789860d1a2dccc4f05ad16b60508e1e823f246c2d689a9023e25442dc89df12f635d407e802900be010c0c789928b7316b44d4811f12a203f444f85cd0a56018405089408b5b16b42dc429186b20d541fa82908b73064444f89de8b5b16b40c689928b5b06444ef85cb0bf60eec30389e284c30d641ab826085270bb4434426380d60a4a08fc9e3023e26d444689df075e21ec4e1803b06b20d541ab83f5052216e42d682630b7d223643d89c3111a170c44fc35906a6278c21182d0911b0d641aa8c4505220fd44f1487b823e26d443d82a913c637e4711897b0aae31e44a0487b823e26d401d835906aa0d4c4f1887b1bf2310c1d789df08460b442e185ab115a227c44648ad86ae09f448d82671375227e1a98da1113d21ee1ac835310f60a5c45688aa99cb08fc1278ce4915b278c08f89b50076368412d89df08460d644564da186d2386c1b584d91016368243dc11f136a00ec1aa83571c4a21ec1b48e1b06d6136c405813b05ee22e243dc9e3023e26d412d89df084638941aa835711b2278c08f89b504b6277c211830910f538961aa8353118521ee1aa887a9c47047c4da835906ae0d4c2d685c505a2108c4ef826384fe246c4dd804504c5047e6aa897a80df3104037819b023e141a710c4330361387e013805c80c70c4c0314e1d845a11a42764e1b82c20daa70cc4dd058930be617818a8a7f04b429f4e1788de0be2698c58f044111061d48d30887b110421e84ec9c2b10dc21a84ec98c302546304e1388ca118c1ca4cd188ba0c0c246421184223342708c4671c1f09a431c8e0d828a0b122a2c5451bb9018e23382f880c3018c00080609c17140c18a83689c130ebc2df4e07879e13b2702c31706d50db6281831906d9380e0ad82349c03039c0874c49806a05dc62480c69bf737ec15f4dff87160fb26fec3c707d937ee13c804f058532de65b82329bf300ec12c4df782c20c646fac50306e137ce0b380430a2f145c0b9405b8052016a6f6c3ab1bd91b7e0aa86de9b3f07ec6cf448f88da123a689c4731a25110e076844285d70d541754d4789f60d92292c0311a8d0c062928301119935666ac88ca8c27184c6ee4d599ab21e0a3bec3cd0839184e309877c931b01cc4c64c6f98de05ca5aec043008a2d726f8c3bb0c0d37be1cf8c2a9bdb0e8c1ce8bae9bd70e7c1d283ab18192926215842d1491114621584509bd30e943184b29965203f45c34de7857631fa6f2cc37022d2b3602280431599111601b863a817f111405f4d4780d2351a6f1c035140937861d281769bbf0ea466f4cfb874604624c8c11b19dd1f860fd87e0901313f467d82328e8f264440481fd0e8d377627f82328e8307e40fe87408efb13fc2134301917e0c043c245d18776262a29cc4fd08ea117c4c88d8c8a4b17443be87808997081c6e1853881e7081c6e180f31a26132c2924ddb896604741a18326901326444044cfb9b22122a0c2c049030918b63168ce299cb32d41ca46df82ae053436f46f3862233ea05fc0bf05c91bb606181cc8dbb33941b846d38dba1b4c0fe81fb0dd91b7638086dd03ee1bca182c30510d9376609d81f09b5b138c2728dac901702e406947498e9207e43ae47e790161f9a6ebc3a51ac131c60158c7102e5345602884e89433286468a47ef81b2035c3f741b9943206e240fc11d0236207a6eac3a31ad113a627584e309d213746ea4277809e09da6eaccaf03151df617f877c9ba700740694c238902308a6e8cdc30cfd18b63168d2a9b9f03540f94dcd827607ba6e5c2130229123e104848e9b930e2c1c7841c9b8f04ec17b4dc58b1a087a6e1c16f02e207b2680cd19023634021e1c3c307d937060158c711a91284620d8a109b7f08542298d1a9b7b1374272821508a612926ddc24504820bca15cc2b908a136e61f584aa9b6f010402e44cb836e07ba247c1b719ad122e24784cb091536d626e84e508aa085c2524db382a61b7a6d6c33b02820bea651c215194536ae00e8019013536a607981f28b6b011413385b500b9369e0dd81cc9b4304e419b480b83fa07dc4054d9f81ae078a285c05d0a46142a19ac339066a048c6554569996215a26c1ccc30511356e1dc898a9ab30c0445e4d5388be07ec246444d8056113268ec4bf0bd9345e0158d49008a31c2689c0f303e1341618584aa99eb00ac01889fa99cb04ec17c461d82a2187266fc03106ea3572667c0a90c5d33363b0882103fa217a662c8d1108e07e43ff4cb79b221232182c3050ec932a622f80d70c79328e26e84e508aa0f9c2524c6b80522872631c481184d316e21680a903650246048824a819b112c2a84083819a00240414c57815225f230fc61f09110e461d28d5a83730e440dc427188d609c2042c027010931561cc8c549897054c68b4a878066092a542c3991b552616115898494fb0d046894305860a21c250cc0ef143105fe073817e94ef00e46cf444388d6110a539c151199d092611b82488bc7059c2f14a43873a18420ccc3f7033128861d3824a84e30e4c1c880f1004609c417c4a1f8536025c16041e388be))) (q (q (ReplayFast.packedGroup 6 0x10e4177829706ae0d4c1318285112d0bbe15f830705850a16131833d06ae282444d8899023e11242698133099a0d5c419823519ba327a131c245023e10e426e84d909b60984134830705860a5c42b42618b8e0b12122c11f06a6180444e82450872098444f85ca84c318041aa835304c2230a122c89d0c020d4c4568245050a1aec1778a110a320a8c14b839508de0bec13142ef86a6180445682ef052e223a177c11f07620d4c157888e850b2274300811f06a60bbc1d883ad050a21b2177c89d115a0914300835106a61aec1774245848a090c120848c85df28441c686c906460e5415182c302920bbc27648ad8c02389244fc26910d9098614b860104c1227630085c490ef34a401a80a91931180643b860106120d544358a090b7118061b8813b027a320c1aa860110d521de1aa8357072e22e23c4c35506ae21340fe87888c6b18d42cd8234900f04fc1b746bd86aa0d5c43a463988ce0c3c31c46ad84660cce6c8848685df1384177830685f705240a2835109da0bec13486bc85f70bec19982be8a37216c356851b07291aa61d882568a370ec41d6828885a30eb422b429183fa209a131c41b04e60b1208fc87705a2047c4038371027e04f409d829106d20d2428d826306a21aac354838d113a139450882dd05ed227619184ed058611ac151839490ef0b44148811f100e22341b448078a360b44148811f04c60d6426d84d91b76201c43b889d06d604e409d8339066e32d416e86b5072a0a74444489d85220b44403888d86b221ee1a4888890ef201c434c35910c1201e08f851b100e218e26e84db1c1d0e361c5838d04e61b22403c2d10522180650488568a370d641ab88a705220b441cbca09072d0b4628d82d106ae0d4c40388630a36047c1ab83530c01218e28d8291023e098c1ab8353048a218c28d82d106ae0d4c403486391760b7435d86c88c03180445d480784d222ea3bfc2690de6139415f41238246008a353c3591155177610b811485a30d641a988630522047c13183530bba091416882dd0d4e2844364827306460e5415184008d93284415f82c50546051470b83948bbb0d5c1a988bb0522047c30085dd09ca138c15d8d2305ed17762ee8291028a0b0c14b86bd86a6216a2eec11f0c0209cc120829104c60d4c17b84e108d60c1c16182a30d4e0e52183c143057a0cea148c11f06b20d541ab83530522177446b88b3060e180617a82f3028a139416245dd86ae0d542ee88b88bf737d42338dc68bbb177408f829105e60d542ef826910d5177608f835906aa136c2728371027a177416188a88bbb047c14884db06e204ec17a824106d211bc23582630bb9179667682328bbb0d542ef834d0d721772148c293023e0a441e1835906aa179413488a88bcb0d641aa85e5027604f417c84e5058a22a22f2c37109b6137417c8e0d0bbf0d641aa88a885230d4c1aa887906a60d5408f8263113a0d4c1aa835911660a441ab88d70d92091450f85df01e2094414345df9c2e18e4272846b057e177614c83948b970afc16084e50b8f051417d42d186ae0d4c43b411f84c60b4408f85c70b96176e1a9886c8b970d641aa835311561aec46186bd04d214646d682dd1421171e08f85c586ae0d4c45d411f86b20d5c08f85c5114e282444545c5823e0a4a28cc2bf05860bb4139814306460cea246cdad057d0c8e25c84bb0729047e08f82fd06120c34185848c85a30c8c28c82d10b89123643884d5026613343b2848d1049171619182608a330e5c191c35906ae171428c83228b8b0c8c14b83590a360c24430451b86b20d4c4554323823e0a4c28d8323061a0bf426a835502661334463877f108612360fe8cb686470d541a9851b11be0a4c17e811f06460c443c7835306aa237442784d5026613340fe848d1b2237722e1c03b0b7d146e1a98293061e0d54185887887870d54435432b87860fb41e382c486470d541a98878860f0a4443c42d789ca0aec17d42d383f616dc40342d18612215a133c0111ba509861a9888e848f0284318411f823e091c211839b06b20d4c16885c50b9618042fd8c6c848f047c1838267073626c419589d106ae0d4c123859f0b56173c13082d71372272c17682930a360d2445d429386aa0d5c45c4267927a0c8c4e8811f06b20d5c1a9891501420b4c2e185ab0b9e099c16b89b9139609f41494323823e0d641a983230bb6171c169888d1279173628183688b930a2c12b43078b92047c1ab835308fe0c1c2e682630bbe157c621802502f225da2e6c9b1023e0e6c19585c993a216e61a985b885230d641aa835706a6235c13488b284c70a4408f826310d10d1e00c80d286470d5c1a9832284c70d641a985cd12ee248421182d10b8617242d58c450bba1794130826312c2259443d885d05520d1c4b7487b86ae0d4c13e832312d5173643d893d08460d641a982d10b9a157c6a488e890f721ec1ac83530bd615742e582d3111b028448a487b86b20d4c211887b05a121a614883af12720ebc4b989db18f20ebc1ac83530aba172c16980a112210a4614889b112562574434835906a60b4c43dc5cd0abe31e2434c0a111f516e61cb88570612223a28dc35906ae0e5c1558519852e229a1cbc35711150cae1ab835308fe091c28d830684c70d641aa82628523047c1c3887b0b3e16a44348c450abe0e5c48a88f10522) (ReplayFast.packedGroup 6 0x824334485b990206a242cc689023619c2427c11f026d2136015898a906b164c2b585990456022c0ad851d1067078409b482789ee380c5398648900b0f540c9469d859e1a721dfc21f077e08823fbc02b1be51fa622e85ec877f065c1df406381d2018a10ec21d03ba077c31e479f88b207ca3c7c15b1bb91e261a184c68de7053468c83450b1a34042f4810106c91b6e1d586188d93124c24d84ec88ef13dc23b82308867292452884331505054e0a98151029e1bfa264c345099115160ab8545142d16062c085568d7b140c18a8db88d77089408e8d9a8d5f11a40f8436589ea0d92355c02d190908fe11f86aa8d5b161468c81ab0399090e0ab8ddc847f08fc12182ae8d4f05f463046998432123234bcc8f1c050bae11282eb0b3229ca30dc151023a04ba263c4b309ee131a304ccd31a31180623481ec8bbf059c018806b18b1176e1d286088b8f062c0c945c589c213642534185878206122dcc0e905e90db60b0836c8ad3126c282453988aa12a2290c4e509ba12aa28cc0970a310f3e6f58ded172a0e645c942f7974612045d342df98c63092076c0ed05ed09be1e7846704f50906120826f01da0b7a0d9c42d03650b7e17b82df0729146e5c5847f171d146615282c284a70964129825689ab11cc6d444d3820a358a266c043130d13161e9818d0b6e062a246c31b022908360b080e7041a045a108c4690421122608d813088a3273c4cc8969126231e42ae8533191624220c0c57502d210b405485510a0e06044be435f86be33a221fc43f037510be21580ab1a89101e3f38798878708a406b8520872f13dc08e834319dd0e3663e811b1a1d0dfe23484aa833b0e940ce4353817e22d21a8c6990d2e008a183c5b7063d02c60588e2084ab0e7c0ba422d9636120458f422387c60f9c1ca419d806209520cdc77311160c0c44940fb88d207ba03fc1b503d5012e18b8114801708b411181af11ca256c4cb8929135e35ac1fb8c790ab2180c07d89b30096002c4d2819118aa26b2005c3f718f21554620819b0ab2180c2ad85830aba14cc2ba8c89033a067c1d280310015012e07d89b312b624a44d78c790aaa0e944cb83f7006235ac0d78169045a26746a58307135608f42158df30095002e1fb821b043a10b40e881b10016001c05683bf06a201fc0a8814d03fd01fe03f815b0f3d03ee4cb89af07ee24a46b5895b18f21554620819b0ab2180c2ad85830aea06bc644819d033e0e94018816911ca088c11681c3039607244ce8949134a086c10e80a903a206c41bf842f0a0e011c1a8812b01f631221a8c1370b3217bc1a887e918ee101a1a8c4f709e20802190cd411882155463c4307845a352c0e089ab0156252217dc169008603f469242ef874a34bc63c42db82ae056c36d42d38f6622541a2888e852705ac03485068523028466f428599ee1842131c3a90c361142122c0ab08560b6a099c46705e5047e08f824502660d641ab8263026621a2131c309114d047e122811f04c60a44142812587620dac1b481390a06262409242918266177a131c13306b20d544548133023e0d6413183ad051a2182142c1331119098e099835906ae098c453811f086a10e421b824502660d6417b814110f60cda131c359023e04cc12284570a0621ec1b44125866e13641b44123824a048a122c35302661a9a0dfc635098904ce0998245037e218c14285da837f0a142e24133850a06fc12284dd09b20d5c1a98133052e0afc17782ed117504ce08f824509360bf414281bf09ba136c224813306ae0d4c44b86af11420a4417682bf0546098c41a885b062214e407987f684c7091426e835706a60a1444b829105da06fc15f82a3023e1abc13183830a350a461a98285023e091426d84dd09360d5c44b82910de6216a148c321063a09a41304285850a047c12281bf0a060e5c186830905fa282422484d50266133442f8821199a3632142c1bf141209142818263023e0d5c142845707620eb41468858850b09140df8a0910c6215a0dfc245050a06fc0fa829308ea098c26d811f06aa115c169830705f60c2414843078f120c5c35e42d3823e0eb41d88245050a06fc149826306aa0b4c14686bc85a707d426d82fb10c60a461488768850b0d4c1aa8245052606fc43c835506a60d5c46b81f509ba136c13486f304c21e3c05f82d2837f0a4c122811f089213541aa8133099a0d5c1a981bf11ae21e443182fd0912189c2cd8233109d06fe1aa8357071a21d41498357048a0d541c688d9109a0d4423a811f08920c1c17e8285037e269a183c11f060e0ec41d6828c871b0a4c08f844909aa0d54266838d05fa0c2424486270b36209c09984cd04650e36122835510c621aa1a8c11f0892135409984cd08461ab2183c29308ea098c22b811e85f70c3407481610ad2044a149c24505260d541ab835311ae140c46d42938526091426e811f06aa0d4c46f849b1c2221e2149c24506aa140c149886310f90a4e122850306aa0c2443e428589b613541aa8133099a0d5c42688db1b1a0d5c1aa884d03ea0bec3c4426384c60a1414942fb83f2335c4024285848a098c08f843909ba136c13082690785098e142824509b2137408f843905de0a5c131833702860b141ab8353112e09a442d4285848a136426e811f08720bbc14b8263066e04e42dc836a84c7091408f84d909ba)) (q (ReplayFast.packedGroup 6 0x1d5e3f8876b03ee20a205ec0bd02951d266d78ceb18bd0d7e1af84ec8e8b054411947418ad63182378c4fd04611b3e06880cf00451b361278288896f00c425b4567835e159a365c39b0cc11b260a0807911191b061a287aa8d73005c13d46b78b62115a35acaed01622b72359c039156d1ac61c1838b08ad048601481208d5f35dc1f946a38d461dbc39f81f90ea91a8e6b881f703fa1fca0fdc77503f61d043ab41fb83f620e2344c101020a2802343c67f03dd110e33f8cd684e31a24343424184e2090422143ab874e0eac67d8bb28d3b11cc2f5469b89c21a6a1e4c3c9094a11a40c5469b880219fa232c465031510f621e8caa8d270a6c161468f9626120458b454d808a0ee42a6468d8df61b640fb86f086bf0d7c23783948d171bec38f81f90de10bc63f282f110a105660ac86d485931c4c164871a8ce319c4509810115110b7e47082de8d132f2c4f2810113e91a1e5e589ec8c9b2bbc23f8af283f719340fd87de8d07211c3c181f70ffd1a0646688d5068a1eea33fc47108da0e5233ec123067119ee22f874487ff0ffc27644fb82ca0732250c4f909f621fa24bc497094213b2178c1fb0eb5014e02982f08cef042c086814a8ceb19c45fe467388d21292338c10501fa2d2a337ca3f01fa2cea336c4e109b21292048c39d0121198602183bb1335197e56084811589197632e8ac307322b0232ec39f074a2c6a32dc0770295020e017853b0a66020a32cc8f302e5101e3f38749080d195641f81f70ff50f1635781f1078a0fb21bac3a507522d5217ac03106ea194a078c0f105e9194e0188dae8ca3208c166882a8c9f3574149852c854f0ffc153429f82460a7c03c42f185e233ca326c1f703fa1fe2324c13d19b1191e0b08c3280a30144026814a859700b41654645805e04b46284643873630ea30acd1305c516762ce8c951441083e491820f0b6d17ae10388988bcb119c18784aa8bab17542f2810501fe2c922f2ca1b020227fa2eacb2914490d6e6ff8456847f0d6c11f45c186b61b22205c35b081510fe1ad843e887b0d6c21e45b186b638522d7c35b185d15e61ad8e1c8acf0d6c65740b586b602d2276c35b09d9052e1ad814a801305442f28cbc80070024001808089ab00c40178b248993108c62e44b79a7e17aa1e0c3c10aa1129e30a82b70baa16ba244c3a7198d0f961f28394885f00ac6c041d183a20612202c0a901950e360e880b086b30f1c13d42e985d20d442d88d3486a30ba41ae42cb81420a1214ac7b70f720b3c371421f859620f20f9c0351315060616688aa82e3139426e841b0832129c0b2c45508a60e52090c0fd085d0086010866100420d6435186930cf61b3c08d815b0cfa022c115817102de104427f8c7d0b32164c359856b0b0a147464881210d960d5463a84b7026e08742f680d50f3e1a1a090ca09059e1b32010c67d02e20084321865d09e6194432488270c9e05442cb85990b26165425a811b0afa15242c2860b071a087c0ca819702ca10143298121193e26440978449018600bc0e68d5d042a084c103852d0cbe191c3268181162104861ac83450686048432d4165896a0d642648d2b0cb60d0c329812194121962010c6c106b2008415a867d024219bc3448c7d059e16642c9868f0b2215ac5048c910d1a159c664412189e619f4208835901160ad4115817102de12d41a8816502b631dc2cc85930b3615ac28e82950cea0d5409081370bda1ad406a845903e619b214ac67d0822056c63b85930ad6147404586b9023631dc2ca860b0b2616142cc8591096a13cc33e841104560d541a186bb199217b431b804704760efa0b2c4f30cfa022c115817102ca05bc322867110b21a6c0a78355068613542a48591026e122465d8cc9172e029c03d807d052a17042bc855f001a05cc02380db01622d6214ac98d052a18b226ac4b509e619f4208822b0ae216342f7851d1a3211640ef867f040e37421a8c3590042282434083510b3231dc34e435186b2008450486810cfa1044045869d18ee216c1ac802114121a0425a84f30cfa1044045822b18ee166c16786770236047c09b86b509aa1a0a010c67d0116008400d801f002a1ac420884f30ce60d44345814f18fa046c2cc85930b3615ac28e811f096a19f4115817102de219409b86550d6b20cc2f9469f8a5a350a348c467094d1a1655b80a114351a060ae814f0ced19e614b82b0882b140c16182bf027a0dc418a830b04f10d6620a86b70d3e19e43678691096a046c1ac465588b2373c34044158caa0b3435a43598cba19e40a7867d082a0d64115817102de13dc41385990b2626142f680d508b220d40f98684914302a41ef45178132008a104c20919e10006000800701950f8627284dd09490f7e0b3851686e70f841b983de913f00a46ca423f8796381a111c23f04450c8e11f8322824708fc091489d847e384a44dc23f1bc9132e11f84ca81e708fc0794899847e286244bc23f1421223611f8c3890f708fc61b40f1847e03c2011c23f00450e5611f839490f305847024441885a110243ac1ad0a0d21a60b8816f041232e242fc4f71c05131602a84c485b70c3c70841b9872606e2106c317041903ae0af82da80ff03ac03f45fb861617ea28cc4190a311b1e1148ca88cd30ea46d241b988da06e2231c4631b7d13560b8816f09aa1b1c06a80d903d6) (ReplayFast.packedGroup 6 0x8722ecc897114d0e4e6e18940853f005c14f424187260902136c00f04d906160c285d889572adc6aa8ae888cb140c255837f08c90f961f483e4934f13e427988868dab05340a781510da9220629c85be8a031dac36b82cf0ed9128625088810a0220b2415c829059e20aa452c1f70a8920ee4358873104a0d543d54837906e13fc27b88a4906f20dc279883a86eb285455880a116620dd466f8b40934b35244cec5570a1a16ca142cd69000a0a124cdcceb18b916ce1cf84230b660bba4cccbe1181e316c5a346cb81421b2a285c0690a15265e6148b1d025a2d4a4c9c16d1ac903be07781ea93230e8c355480789be201a4c5cd550015261e6be89d89137008444d465b806235720b7c423171502ee5b48b8d1af22e0a011c16f0176079c32d80228e1710ac227443d89fe08940fc845f0e161e3a1afc43d18850bce1af82f2822704f40a28112800f001c02c8c488d931b2405e81f0930b131413a497f875a35ba4bdc5570a1a181a36dc0a10db525be4b78bb914a2010c5bf802b12f60174291855717ea31e4573497b94a2028457349778142194e32985330aba34a2217cc6f085d25ce0228e1e80c3028403045bd873e16f24b7c18d17be294457380a116fe063c5f98d490aba169c2948d1717ce25bc5f6810500c125be5bf818f17e60e7c262827504fa25ba105ccff0a3903ee10580fa8a13028464585091c3d1986050866092df2a1c5f243db87320f6c66d8c5c9203211416786fa90c700c44bf817a8dbb350c6758d86826304d404e81308a37146c24284831761139627286dc8ca3194437c430382ae0c0c22e81fd1b1d1b76184826910c6240416244e584d2137427283090db90ab614b82ad1a0609ac12783228eef1ddc14642a7854e0abc63f84ec8c131824539435b875a0d6a4b6cd370ff523b60158d1e84e7248c476818a828709cc17c40c1828603024b5c86f12d32184166870692cb28a407f8b2c87970f2c6f347ef8f6220b443e8397110d198621186608a1708e4022850a8e7f1fbc3b380df0e7d09e65d18423174908fe11f827892c30e0c2e145a387ee168a1a9c3530b6d0eae3fa889303f220c208cc3ab023125760b780550045256e6de8ca3112d25461d885c2929305f40d78e01196616ba2d1c3a1081a168c6294553874e154a459c4851845171e1c5838707da171a3fdc27503251d6e3948baf07422ec2394c39f07360e645d946ff82ee37843fd4159883e3472075c0eb02b119ee075867b02aa1bfa060c1450182145a33dc0eb02b21d6a0aec45d0cf505660ae81588da31b4439447e1993a190403c45678ace062a3bcc5b708860c723bbc359050d1b4e281831509551aee294800700bd0f761cf8d5707b91abe1f584a88d271ddc3c182cd0db102d613380b501a5174e13e86ae899f140c45943bf899e0efa10ec227043909061c3824085d708a435d42df82a20baa164c1f505bd06062e98181059119fe0c98923051519561368692899719fc26544078caa1b4c20382cd0eee07f43f046558da6101c16686550ef109b6136890484f71a4c13d465980621962178c2f10da60b3c20349418d9207ba49ec18f1b0514d6019853489971b24265493982ba36ca073c0e7126319fc265492b98062fec23f8bfe9253063c68949218512246e491819288370284638426b84d6106c15f491585860b0420d827889d3145c44b82c2809b0afc160804d09d124460b08317022103c605c80f0921325b40968942920b145c162412382462352349c0230a2e1a4a480c13d06e123ee09e836e91e700b401b89fe8b6b16d451348f1842636c22dacb990b6a2ea23fbc0ab047a1fda2f7c4110bdd107620e84ec8a2f025c28b48ed809a0b12474cc3110b910762b3841c8fef01a43fb48e58142186246fc0a111dd2376468871f059a22ba2b1c8730f560d0c435435f89b60d7a270ca2701422afa1afc4e109ca0d7a0c2c5630309236e0358b6a91b321bc38382cf10d9235e6aa8a6891ab0c8c19d48bb805a010c64248b58906121458e47fd908a1ff40fc88cc915b22b448948b388ce341221ec01308791ae628c86b8915b226447a4801900207dc42448a785860cbc04c8278837f13dc0df436582ba0d9244cc3f70bb51d96438876503fa2092447c3f705b11b260a286c8837702ac17d40ed8376352c076458187460b2a05ac09b0169014600c8050840b08142c0817690b70ec44c4405383da014c0f548598b860aba028c017024e01421a3c00f068d214633f81ec8c2b18546a5483f817606ea41cc03b1c1119363268af6906b29742618a60865f225c15f42a785660abc19782a690671c5c36c83030e3d087e37d821f1089209e420884906061d623fdc3a918551fe62118b928d3709ac14c83948947139c26f84a2817b139434d40bb817602f21bfc50306fd1fce6e485b087ff0ff41ff447188e211cc33f829904f51fc6162844789ca138c22388968fcf223c38782cf1121060616781808fcb225c16247df86920d9c649856688db07b423684568f3f02a42ef44c987321322320c13d0c810d560a883548b3b00dc2ce4775874a361a079c47301e51d1e01080228acf05f42b346bb86ae341a34bc14f0d2d0bae1a182ea85f700a417d4285805a0a122efc23b0bbd0d561aa86ba80df05ac03741f3877607ca343c68702de07aa178c74705e1)))) (q (q (q (ReplayFast.packedGroup 6 0x13c44b482cd1412158c435811d104a20ec63e839707021a5c2cc859300fa029c2c8856b1936147402382ca827f1c4c3908a090e3212cc09f871709ca1c1a09fc71d0dd6104411587211bee1c7c27886e3023e11742f6859314e61bea088c42b0156368a066c22b0bdd020e28d82f7170d01ae03589830e8607e43ac406b90021e12005c1af02fa020c0058192804b12041ba400d8ab617d4385400b83920444005891913c2020c4ee8d490aae14346f881ae80170444035802501060334487802b13b2261c0bb806b001a002c12c85590c06157429980830016103426189d3055224dc20789bc819b044406688e7122600c421188ac819b044409f82fd005606bc02183bb00d607d4006816902ee18c42e887970aaa155c23e81550ac2143468581830c0a051c0f18d9f0afe15ec2b785931922090c4068695032e033441741e3835e15840c184110116342c2ba8043001a05a40548c5b03c6343449286950f4601ec28341e3835e052608f821a828f035c0aa800d035e05a42a28107101a1a542a0856b0af632440f1819510e904fe0d783bb08a211fc4264111923e25e40418971035e23bc4ba8027028d01ae041839f12a50096005803b004a020c0d7816902220be40a48d4d027e092c48f88ef128625d44b1897912e21d6c6b68957047601ac1fa842d19f9092e09f8d4d004a06bc13682e50496246449f89c112de010c11d806b11410b9604181af1276276448989a3137e1ca4021879e827f002c26f813f05520dba125c5e30ab2180c2ad85f5075235340058013010606bc172862b049624dc48789a113a6010c05482a90bbe26f2172cd4d06fa10a4216840d05ca130c1a4899e8497002c40382a9049509b6005803b004a020c0d7894d129e0eec4bd81788293002c01d8025010606bc0a4894d1296250c1ba894f077605e411e842b0aaa1e4c4a341498222002c17c808309be04fc18282a906e20cac0a48937049624ea0a4c26d001a05244bb866913810cae0128083123e23bc4ba896312e21d6c3a44305900e044217cc00b001a094a136c025010606bc4e489c7120624bc4e6814788461b2a088c111001a23c2088c00b0076020c0068147027e114408884a3060908a61d484cc829309b40054083801608a4041814911ce244c17c82a9033a23fa17cc00b001a353a136c0c91205052617c826d123a08a40a483a5035e010c6b08191124d0be61148149074a23940d74149927608a4041826d001602840a482a9129e194c4df4149801a1c0a041c00b001a353c09f826d09be0dbc1148c2d0042002c1d7800d09d605243828191058a0b0c1958299078e11d40b28173039a15742ac8d4d0a7614a4299860306f60e9417c88e711d6020c47b42f985f2322c3ba8933098624fa1bdc9c913aa24ec322894e85f306bc4928947132a0ade050805a8107020c096890d138a04844eb426d801a20e4005422992ea002c1d7800d035e05a4275814909be04fc114837104b616fc1368943185a247c477800f0586258c6b6804307e60b2c15b895e859708ec03585d6845305242758229058609b600583af001a06bc2e18d4f123e237c4778955128630b415480431ada2424325864e84531c14006c229001a06bc49d826d126e0eec30385fd0abe352448f426d8452003400581af050611440c88927020a247c1d28796845300340d78043004e08a40c880a100ba14ac29185fd0aae09b44ec8c7912e109b60d78043077637043038974845308a4005814709ce35ec13f828307d60be42288d330601003600581af001a09fc48783bb1226108c1ed88f4801b23f447a800b001a0a0c4878d79122500360a384e708a20be4145822903220fac0068300849706bc1dd83990c0e17f42fc855f0c0605d454289628453137c005813f06e20a0c0d7817d0326137c09f8371038e002c13e8283185a08a40b985570a1a092c136890f0b66244a136c1af0086106a125c93b126e25144964229835e23bc48f89550343010c28440c58daa1b7c368400d9a5a002e006800b1aaa23ba006cd9d001606846b3824b04da06bc021802d046e05a4114897512aa37540348a430d5614d42d4800d018a071c4a1424b849606ba136c1a11af5092e36d89708343002c6aa81a084531b6c0d741a18342002c48f88df11de25541148069074e0b2a114c033035e23bc4aa8979008601a46ae8191038a14b4297895912ae148c237826d12e6259c228895f087232b20d0c98b0322002c0d7894311de256402180fd132225d20b6c4ff0e89010628b82c080530e8421680290aa6314c22284c1097e167c2d485a10a7a01020a6c2ff1a8d023e01b855280db092c2d0850d0b4a17d4227837b194901062ce8489029a15d462d811b18ae10b4054816d006e08dc317808f04420fdc2a8804107860edc3634041808201b4283408f88be08a406b80a902da00dc11b85890b1a161c2be8621026e17c445b8d53011e0edc20f83f10342105a316c11b1a56335431686330526010409b4749884602843a4400d80f6016400643c38786189c6a946bb82a2362a2a9c55314410f0611c83c08cf710440d445d380d21602266c0350bc634ec35d855c853f007c14f4241871e0902237c23d132509b601684cc81cf21a4073401b803609b210ec3af0ba5050e237814281d719ec1b180ea82bf057c49c421b8436) (ReplayFast.packedGroup 6 0xe261c48481152603f45a8438986ea03f454b40f187121ae200ec01d01e103860708c2888d73274104444b999609fc50f441585360aba164c8e1059212c21e0c4c30a7d0e1e10c86ae869b0e9462e40e581ca043a19dc16907810a7e008829e848311ac12040c789fe031a131c3c7082900e601c82628037006400d40b5868e02d216cc02d05b104c60a78130864f05bc5c6426f8892073212cc56b0d4d095e07f84448273095c1f582570fce0c5470586d30a06133c6fa84a91942148429c85c9069a008444e8327027230fc19d800f054609ba12bc8e904b2004c12b83871a9e1aa428184a508d237e46d3401588960054008800f0d9e131a278c23518ee031a26ac7bf03fa1cd2263c831112607f43b9444b8186112c17e84c709aa0c5418c830b035d135601d81f5098e135449088e889ab0fac47483eb08960c2c18c84c705fa030c0d744c783ea131c0c781c10c01131e0fa8469098e072c25244c78a061f9a225c1cb089512261f5828c889707d43578856887f20343a681f70fb510f62818672808300840204027887e29dc50e80271571052e22284d5006a2ada03bcd2100ee052a168c49d05a110362258550811f10b401982370c1a02a40478c530b3a10f4244859f025613c407b8575081a316a242c4f70c6a131a21cc2bf008202dc2234393827a386205ec0bd0725030619782c1087210ec060439b85320cba006c00d0bc50cb62428d5a85db03fc1cd404f85da0b841968d39009e0b941a344ef893a0a0c276c6b112fd13ae688888489cf057c0a987a6896312c452d44df9bee1c12258cb8715de05ec5fe445b804e0e64330444b88b612c422584f1076e187a26bc2970efd133628c818089670fac1bf44a3807223ca01bc037006a31aa063c4fd09ee238a03dc0351aea017a017c02f101e031c03d83de892f339c2f140bb81762e2a237caf115da2bdc1228ab684a709f41294461933a31e202bc87b0c82015a228c0bd03d9088608d884f0b1a0882227c15d0e9611843c64445953e280c5a2817b164910fe019802d0072279a21ec42d08891056140897e82f702841d2817b0c6215740028d7e81df061c07740998586026420a439b87361332165c579059610c62b3819287730ee453840ed989a03b220ec0ff10ed106e2ad837d0a29098e0158de2848b00d42f1855d0a7615542e78263048a0d0c628441781e6039c18f411f987e004c6b940cd823e0332014c11f0051103608f862c8817047c31e43ff823e21921fac11f19f10fce08f851e87e3047c26b43db823e17ca1e1c11f0be10ede08f85ec874f30042118bfe872f21b43608872827f04b409f438181fa245a179c27d19c104ce17981331b1101b61d3806c86f70c2c281869086e3294c1abcd55143503865488bad0b7a3052004c3570f8e07d4070873d00121f140fb87c108d21af41b843578f8a1f1c1b886eb01c21cf40aa822f0b32164400483150f3a0d5c2e685fb0f960d2416a87d11bb61f621abc3710dd6038439e8155045e16642a48593044a038439e87cf01b20d5c00483150dd605542e6879d067a04c428f811d0fa20d243e543718dd61f4c16787d482b3088c65040e18f8e00241f5800906361a6410c86af0516246c0e28cc080131e741b880090fb21f543e286eb0f1e164c0ad80e10fae13e43e382cf0fa61f2c1bd82cd0f9a139450487cf0fa20d5c22e8303068605641c0437b8faa1f14375878f0b2e18843eb84f90f8e0b3466887cd09ca1f3a004c73d0faa0dc43e387d709f2084c3e2879d0f861bac16787d3009621e4061833d00110dc63e387c50faa1f5c37581fd03f21cf43e0820d059e1f4a199c4fd06661aea1b7c83d059a1bea1afc3a518d205da0bcc1790dfd0d5647d87e48657003c48a400b801620fa011c00b00450c9e005835e854f002c15342f380160bca11fc00b047d02d600580b4860b002c20e40518016014217cc00b07fd0bde00587f285d7002c35b42e5801619da165c00b092d09b600585c08497002c2054243801610fa10dc00b0b61082600585ae83c7002c276414b8016052a0d7c73f10ba20843f588a50ec1069e2188a7d0e7223220cbc0450d55051e0b08564827f0a4c34f413788fe0dd2097c3a31abe3662057c3af1885029e0fe8808812b2184166886e808f02bc37187210e3a195c375813f08220ad404a896910f21bec19e834914e61c642cc859306aa0e5c2a4856b0c36069c0d4802f014e011c32740af9bee047c0a38879067a0d2405787bb0f721e943ce87bd0f6a1044259843d041a1e82057c0e1023e02bc42588d30fb223241668c7d11621394460811d0116053c2cc813701be083440140af98ce13bc6fb811f015e231442187d1118e0b3453984111152164c27288b908ba219440c40af81c2319c277811d015e1f54423808b0d2e0d5406180d512210386112822b0f8902be16684b3029e319c2778df7023e02bc3eb87cd0f8a139453983810f9e164c21087e8815f022c08e814f015e22bc362884909ca31f41cb83810d2e0d5445f859900fa029c06e85910596326a057c411011612cc08e814f062e058407a80af0a8e164c0978a73018620f4272820910820bac3f140af8822022c259856b0bc2147c2f68c910a3a326c193845d08be263402380af0b7603820a3cdf710e61f1c3d588710d4a21bc0458411029e)) (q (ReplayFast.packedGroup 6 0x12ac05080e90e3d03ae1cd83e4814f036405383170301029e2778107093a0bf41d6844907aa03ac053871481d70acc1b382f708ad029e10f80eb014e024a093c15b02a21b9a08bc2970e0900de01b8b2682270b94067812681d3122c40486250dfa1bd42c888a281bb281c23640db812e298406e82830502294c52a83a301b6167c0c78a2f14720fdc19d842905a1037625880dd06e1037e0cd84b081bb025c13f8a550092188c2228a61031e28bc50d83a5121615542d5835d06a20b9c08f8a5881b7364c50d409780921aa41b8404980920dc44a88445012e29744f6812d0f55036624e84ec812f0dc404b8049809209fc1b84049809202b60e584448093070c52280ad14ba295411c80a9031e28bc02480c313da052c09f8a38815b0d5c5298a5514c20aa452b89ed094e063c517409793da353c1548a6114ae067450d4095819216fa03ec7b71036211400d871b18fa164c2c288cf1a3206ac2cc8549096a1654305815b00fa0cf465d8c9f042a030c137407d908a206c3db801b18fa233c08385950c16008410a807d012e025422484550f12230c1918181052e09ac46c4097839619b42e2825b056501f603e801b108a206c10a87b718fa164c2c288cf1a3206ac08385950c16008404a84490f12230c0c0845308aa0a5c44b8339066a10041368141028613ea04acc7d0d5a164a03ec8450e36206c3db801b18fa16642a4815b018632ec0d3871b0036041c16686791155018e18d83868037211c031801b01ba1c7429f868280c7006c03180dc80371c7400d88bd015a234404b85990bd2025428f807c812b1c743dc814f11960bfc0a6833d035901f605688d1012e166400d88bd012a089438e87b9029e21bc10687ff01be01f442740ad812a018e10c8062812b02544688215012a018c46840958f06089404a87b8803708943dc80db0f06006c4688095812e166446980ad0e3a1ee40a7807d040e1ffc06b80d9109d006e46984670036232c04a82150d79025610a871d0036232c18585030f7218742ca860b08ce00841bd84cf08c611241118789118a05640f184190129036e06d801b1bee232a00dc01b0f71036e46880970b32036c0b080e881b7234404b859901b62344074c8cb01d223140ca810681d31c743dc814f068204740d181bf10dd036e18680e90426045a04bc6bb0f71006e46984f50e3a006c2cc8e0280370d142f48cbf10de0d8c0c080210036036c6ac401b868a17a465f82fd0e3a041c4378363030200840fc8217117a05c4098801b118a096404b86cf022504c62f48549197e04c416f41f981d218e20dfc5e90b2232fc0a682fd117a09a43bf85b9051e0b541924195832a06020d6c8cb0302041c0d68679118906b638e833f11a5068e1b18180832b135c43740db87d6256c16d40d98a3e1c72056c5990e3a056c112807d015a1ffc28f884f01b222f42398543103902b62c9815b044a035c28f83f280fb046c40e40638e3a0024045822b0d86211c469815b015a13dc40e8233037e068c2cc85930ffe1e0c2a485850f72182408d8ce30aa606ac0d6884f032a01f406d80df03ba0f7c45e8b5b098a018a0d1c15b11a613dc1198593044a06fc3ff80d703460fca0dfc4b502b613dc119859308d20fd40d1c11b0f7102b638e80090116056c0fa80dd0f72234c0568a730d06164c234881d096a046c1fa40ad8e3a002404581f501ba02b43ff8541103902b638e81cf042202b400440dd8f7207d44688cc503fa07e43c1871d0012234c0568cb903561512056c8d314e6164c2b585990a92022c0ad82250d7e1b0c0be81a303521344209881d0c12046c0ca83f5109e11cc05688bd01ba154c03e82930a2617fc2bb81b112fa0ddc20481be8aa7041c08d8c4b008e232a2a2c609103914fe29f851f0a8914fe29f87b88a8b07d4341878303fa234423487b9103a046c469854382b612d442f83f50b25096661a82588a8329cc2c98151044a182408d81d307e514fe660881d0356182446944e596c228945d186cb174d12ce23f864287571d54304874c86070ebc13f8dfc84b337dc0c041078e1e00240458891020e07d4418878f0b2615ac33d85970afa343420884ff02b6084c10a82070ee6224c3fa83031b3d041e00488310e1e056c12c8891082237742c9856b0a3a05f408388050c25041e4188259020e1dcc387815b10ae22446ee859b09fe08944db87e71bee083444987b30fea225422f84eb0665096608387730fce079642b820d062e05846fa83aa820f20c43f3815710ae224427f810704b21fd40fb82330b2e164c2be856b09660fac28185e50e1e222c0f28d09001210440458303192112ce42b889101ea066c2728889059a1c3a181c149102d096608382fd02ae03d442b84b31126066c0fe8d8b09ca344c2c9888904b20022083c85702ae14fc44981fd0962362c18485970b26222c2a1858501b20c0c0838449018607343d988170356346444a453f90ae0fac18a837f096207dc3fa44eb884212fc1ed436589d61c3219fc33f06c914f6422878103fa2332296c52b0d260b3446e81fd107914ae38f86d903fa1bea28fc08b001112ee25d87fd00d6011c1d544bb8d160b3c66242a5802e0a943bb44b986920da20acc4b90976056228dc11b096a102a28bc3a51bdd145618084b0898f0c441714477896a11da252c1911251) (ReplayFast.packedGroup 6 0xcdc154821880eb01d404d419d9336322a0bfc251049e0aa416d416d803619440fb817e806700cc359415f8986057a06dc9ed1436298451c83f702da067406d8a63106a325a0ceca1b14c228e41fb8a5f08460bba0b6c9ed06ae294c5308a1b033a05b452b430d851637e2168c00f002e0d1c0b0889a848b091400d42cb827e2cd206dc19101b50076009801c83b30e140ec424b84960b2a110c22704410aee0228d6083b30e3c168415f874a31e420d8c96803f08ac0ec81db003d054e15d82408073054c0af803909cd0bfe086816285ef193445a868e85cb24ac4598c290906307a049c71503fa024a122c2cf00f906fe41586f882b7094401e4025804a1112089cbff180e11145fc8245171501760df81d700b9042e1dc8a8c80ef0b94086810b055e0acc03b8331022500e60ad86e4806f128c01c803685bf00d40d6402180421de216dc02109950076010801c817b008405e42d5804210e213dc02104f5030601080c085a300841cd42c780421142162c02106a90b0e01087f0855b008427d428780420f92137c0210d9d098e01086c884b7008415642598042111a12ac0210d390926010867c8483008432a42378042214211ac021126108c60108904844b008427441238042048a111c0210d35086601088d4842f00841974211804211c2107c0210fc907e6010844283eb008467241ed80420c8a0f2c0210bd5075e0108896838b008444641bf80420e520d6c5110ee9068e396877b0c121d3a0b2c16506f506565a78a0f169a2aac4d28b2a82ff1bbc16687ec82af09242cf8033073a08dc0b5888f0b460f5c0ab4171805631ca0b6c2a9020d059600884ce82bb00440c94157883e055a0accaf508462bca002c005096d055e201840c804f009c395415188460f620a6c6e1059e1eba0a5c423003502461bc8090823b03e408e84bb02961c1c167801a82971284384881510fe1f24208814b0b2615ac28e817d02fe11641ff8882829731f43d6411d81f204740fe8364823b140407cc225029603e40fe84fd0ee21b5c3a684b510be164c39d856b097607d4045876d082219ec1db817d08ba344c3b340f98e1a052c3b78ccd10ce282443e888709ee055c11a8593044a1ec43f7811d0686027434b80f907e5052e02381e482870b343b1414181160f6c205857303ae1472018cd9902e609540188b008267131466140b7863a1452031c219016e0fac05b831b00c6330433f40b780c602dc007803b0266330408a864902820c4c26f896d0589050627184dd086104ce05b803b022a018c02481cc816f38240318cc10b7e33841c183e109be09cc0c94063816e04cc0e28062816f04cc01d8217016e00842e188390a7236d418984df0ff62412006c3a9001904ce2ee831b02660db446c413b8752145a099c21902760fac099413b82660c6c2548521076204ec01d81c504ba0a2c32082c30326083c661413b891a04ce099813b0952254408a413b82660ebc2e1811482670c4c099825b0c9238240078d4f0552245426f41338626137c09d8649028204cc16282a904a505061f086a919c20aa4195413b8b8637e44a8838305520f846fd4133858637ec4b08648824b048460d40e993022eca06fc6a3094a0c7a06ec37f08d2004468d40d98792064a063c1cf124502be1d783ec815b041410140a7839e07fa04bc475040901ae1b4839306d501961b4836b09b6373202bc021001e005c02b405d85320b1a013c3ab0ee100461d68097031e0644074801101ba01aa00fc84f0ae219ea008c3d5089203a404b8191075a063c00f8d13009212c406d81cb088a03fc01380c70022115c0538241060600f2013c6630cce19ac02e8664803f064406d80490962007c07f80ac803f025c07480490892007c3cc87370f361d7c0b685950c161e243c8875308ee0cf41a287730f2a0494159401f8092064425880970386063c074844907aa007c27c8027090e189c2cd86f1104d009e22c81ed02b9007e39a878b01b21d72008c09700ca03a41d68191003e281c0c78d8910a2009c0088049018e0a1c0578a1f080d031e04b835a80cb01240c880e901b612c4013801f012e0eb422483d504ce11140538a071b1203fc0c7882710a2031c22782310b2e18842438784804f064404b8303078e01941d6802707da09a40748049082a037a032c097075a0f1c01380e90322007c28c818f072a10ec4288303082a07ea02ec45f0665009e04b801706b212940c7830301d2064420380db00ca009c25580a1010214bc291805d00862eec2c08bbc81330da41b584db1bb1025e0e5813307d603a40c880490baa025c33883a502ea156409f8603027602641a6413b893212441f1802102ca0be4229818f07d6064402483ad094a0f142ec813b1bea1c1204cc49909220f8c010816505f20fac0c8804901321d5c167868c813302644b4413f8d1219ba04bc1910092025a099c13306c60fac0748500826703a41f5876b07d603a402485cd067a03142248773069204ca04cc021013104ce3b88769090a1d5204cc1710131025e04b8257096104c6015842e81d3072c07440eb867a115c4c48437066e21e40d340e98322012408a40d988ba0cca053c989026501260c881cb075a041c010826301b2029c07584ef093a287c01e863f03720c5c15982af052e0a3c19e82fd08920f5406284bb0092))) (q (q (ReplayFast.packedGroup 6 0x6240c3811100460b4c05c80fd0329008e0ad8241056201d40114111869e0d2c0ad824f0552048a080c873020218240a641018036205416786f681f3104410084ff09e2164c2b5867b0a3a069409a86e90a4a33ba05bc2f1016d03de33683e10a060d1c12540cd94fe358c60940898382070c0de8088819727bc16d8a6a811335540448a05154205ec5a44089803600dc08c81ab01120ccc0bd8b0515d203f41144089823205dc2ad85830aba14cc2aa8c4101b623e44f78a6b14da28ec2128421035a14946a08d43011212fc0a78d190c12046c2c3820108f60f0a064c0f90ca1026618c84648127124c13682f9097902461f08503087a090a03fc22f095a049a02cc08b082208ac279805900fe15c42c68633019a06a431b83be80ff152442780f7197501ee06d80a102b1015e25a82d90892327a017c2450db1007601781910506007408a803b04fe0ebc0c7805705ba09bc12e844b1c36060200ec19100220ebc017827f05060fac0c7801d039a06ac03d84bb039e02440db828707de025403f80990602024c06482170546097c392407f80f602541f781cf067a01fc064877304a20aa413140c984e2175433880a1072228cc1928a6e812b1b6416582710a4a175203fc83300f630b4062807f012a032424180af02020b2c2ea8671064201a4195835e819328b451b8a9714ea061416685da815f1d7c39b879b0c121d4a04ac27113fa27a44f88483030a0b343cc407f80b60284566805f0a4e148c2c18557040605cc2418ac480f712c406d844500b61b640508acd00f62ada00ec03b038201fc25d84b101b6034c405801d1066028456e8aed15920ba4575407f807601fa035c0a102f62f346ef8c08806b01ac15482c1057e04f4693402f8022064441c802f022a00d404a805b013f07340d58026812b20e40e681ab005e045401a80db10e6031401385d5020209c41ba8a13065e280201ac02f031e20e404a8a251516283401a89f5032207340d58a3f02522a2204ac02f1072064408a81cd0356009c0e681ab0962175407e802b06ea2cec5a5809f1551016e0828256805f20e40c88049039a063c30a80af06ea03240178ac515ee27f458783a5070100be0c78049107206440e68615015e0dd4616802f145a2d9c5bb8b9f02d2010c034823d0156143c2988c8a805f063c02488390322073430a80af06ea30b41d781730aba14cc0178a8319162f5a017c1730aba14cc2948555012a00bc6458bb6805f02ac11e804305262f3c07e802f00b5032654b8b1f17662f7460e87f7178902be41c8c2d031e064402481cd0c2a02bc1d481770ab617d42ae85290a7615542e781ab075e16fc6a780cb02420324088812917922ed415b8a3c82530ea40bb855d0a66155462082df113232246a08d430cb612fc260822b0822182468c81290256022c2c6858b0b0e213c2b783c301aa147422c81f103c21f72064cc2d0192282c04f8b3881930ea40bb855d0a66032404f812d02be2cf2096c2a9081e2cda04fc3a902ee1564301855d0a66155462081ad0a4a35046a1898f013d04860658d4f107230b40c781910092073430a80af075205dc2aa8c4502422a6c54e8aa7035a0fdc21584c306762aac55182a9043a07dc5524121875205dc2ad85f50aba14ec2aa85cf02222b3c57689f30086375a065c839185a063c0c88049039a185405783a902ee156c2fa855d0a7615542e780cb155e044458640cb8322012441c818f039a185405783a90196284c1488b3e819706440248839031e30b40e68615015e0ea40bb855b0bea157429d85550b9e0444540829117a902be0c88839031e02bc5c68a2b15862d945978b75173a01a411e81ba815f01241d780af13ce025451140af874220e46168191025a2adc54c8ab31576048407e816b07ee08f421580ab08ea032c05783610a6d04b641c8c2d0322063c0968b2103422c8a096c3a1025a0bec5b681a116bd0bee11e80ab05f605ac034830316b6010c050864e860702ac11e812101fa11d406583030a6e2d7428342fb96d22d5c5b882fb1aa20aa446d412d8742130c09683c10dba2db2185c6f9059e20a215ec2cf0e4109de13b82bd055d09d625d80da847f0c64185831504ea140c10a834702ba34dc336823e86672f4c1488b028557028416a4249869212e415584d904a20922123c247160500a60e481c7037a2ec4596802916f50bae28282ea8437086c229850485bb1f841374269849e02f2113cac3161233d46ad420b87fa1df20edcdf70975045e08b88e883b30c7414b826903b2172c15f82dd03ae0a1c36641d5994200442e241d38416346208dc4b50236089c0e981db03aa213c6e241d3896a089c1ed83330b1e074c68c4333829e146a15dcb0915ea2b0c4fd82bb155d05061b7801a803f1044045822b003e0502198c54b07b50cbe034832109860cae6808658808f06040238106864b0b340c243238ff22e5218dc67b0a3a36da189c4c3006a125c1be835e85df059c0b58b74843f062c0ae40938126087a16ccd19197606ac3764017801e005c44d42079bee0472048c2071a2500b6016809105b105360a687ac85b7118453442d59452108c51542198086227a04fc09f1a0107de15a898c833307140f54089811602240cc40b9941e289c53f800d152101fe03f80d28083010405c82d483db14b400d409b83da) (ReplayFast.packedGroup 6 0xac0ae81730ab6160c2aa857502fa0024083885b08ae36241288429086a013407e8d61097611340e781e5017a039c003814f120e080c0ff829b022501361d2802b02e615542ba8003001601340e7817b0d690136001804c806f000c00581cd0092004e01581730aae14340138012801b000c00581cd19c2003c1d884571b12105c2e340058976362420b40039aaa000c0028a6b032200ac1e781770aba14a40c68bc1008616b45814005838e000c0c8800511ae000c01b8de10aba169c1d28611039206440388003006e37842aa8575001626645f08c0f18ae064400181c9181e002c5f0818d177e2c046f0855d0a660e94109800917a2031400681ad0982019a038c003006e37842ae85a7074a18445a34005800600dc0028de0804735242ae8533073e05c200ccd49000b155c28680268007000c0e4801d038e30b40bc813b000a2a4c4fc8a9502be2a340848107055229e2002c003039200740e38c2d02f2157429d85550aea157c09d818d0016059c0a58a97146a27ec5098a4f077602a462b8c5b085a34f40ee8a8f020e0aa453d823b05ea218c2a780a3013a0fec1fc82208007072400e81c7185a05e42ae853b0016000c0028019184a2fc46678b508033001400181c9003a071c61681790aae14342ae85330a5214ec2aa85750ac204ec0c6821300322f141ba8219184d0066616800b00320bb45e18b1517d6010c68581830152316c2ef800d1a7a305c61082a917b2031441b8066800b000c0e4801d038e30b40bc85570a1a1574299813b004e00140b88b13083a2ab2002c00b02e22b8a001c01d0046000c0e481c7185a05e42ab850d0aba14a42aa85750ac204ec0028b1b00d70a445ed400580d6028400285ac80d707240e3818d163e2abc5698c5718b607cc0c181310c0a186423e81550822022c0a48ada8007041c011800300d5019e0cf81488007072400e81c7185a05e42ae85330276084c4d2810901420a44632808500061b6403386d500e23064154899680e3156c2fa85550aea10b40d9897d01ae0ae4110406b8046072400e81c7185a05e42ab850d0ab2180c2aa857502760634616801d004e2b445568b1d126a010c62b8c5b062602a40ef8b1905522c2c11d8c5f188e0f7c27984bf09d601cc0388d30804f108c30383790721008e0e4801d0276002c0118ae505222f1a011c1c9003a071c61681790aae14342ae85290aaa16ac09d818d0046094c0bd800b15c6179c5704023839200740e38c2d02f2155c286855d0a6604ec01180270552002c4d2810917d1009e00e800b134a02845a1849f17dd008e00e800b15c637c45634019966612cc5a54013955a05ec5a8400d81160234040400b811200740de81930386070400584a9022a004c006892305161a8a009c1150112007425481ab00250036005800d011200740de819303ce061c0db80090032008c05f82e3020e092414e81f48047022400e81bd032607a40db80ed0312061c0da81c10516008c1b484dd020e056c13d4023811200740de81c1022a070c25480f8803306f40e0800b022a00246168089003a064c0e1813b02ea1574299817d0356009c00d8873027e19c413884110642337c0e98d42801b06f40e08115011200740e184a903560034009c0db0962016c36c80af01420bda006c089003a070c0de84a90382045429e801b059e14aa005c1c1011200740de8193038604ec0ba855d0a76008c00680f50016058400980db088a0004476400b8c9225241c5800a802707040de8013091a12ea009c0f5038230b40e18089003a04ec0d58101012e12ea006c0231a9602240de81c103860244006801d0326111406d813b009a369c009801903160e0c62187df00d611ba026c0db003a064c0ba85590c061574294838b031600fc31885ad00f62b5462e8af4801b02246a5801d001a02dc0c081931246013405c80cd07a2098205ccd1505ad0036222847507c203341da83dd180e00345fc40918046022400e81bd0326070c048807f0975024617881ab0122058c6a58089003a06f40e1813b038211d41f080cd07060e2c1da8da700160f740098dab188609ac1548297034e065405c8125185103360c98273030102460138873087e1d5c379814c80ff024428180190791008e0e081ab0046051c03f801b02020c2a03fc1c1028e03d4044801d037a064c0c481e7030e06d461681c3027605d42ae8529098e09f4088812105a6033407086170329008e044801d037a064c0f381b7036a00240e08c2d038604ec0ba855d0a5205f40d580c50046046c06d8123020e036c00e8193030e30b409d81750aba14a40be815b049e048412e8225028201fc2c9856b0036049e208831a8247006c4398411134e0c6c2b6856b0b0e164c119880d1a321e8a08dc1bd0382070c0da8023011200740c981e7030e1d9408d81070243056c12782b10e8e0a8411a411b801203e6083833d018a06dc0da81cf0382022400e81bd0326070c09d81750ab6160c0be81ab02b6093c0bf82a9044a0fbc07c811303fe0e242968390822713c40fe85930e82068a07cc0c501f2006a03ac1d90301008e044801d032606240c3813b02ea155c286847507c210f40b1807511b20c3c17181110046044c16983a706e501d6044801d087a0f8423a81cf027605d42ad85830356080c1008101061e0b8c044801d0326)) (q (ReplayFast.packedGroup 6 0x2c0c78011023205dc2aa8561003235545238a6d00260a04533848308810066083800b00060034008801d00320f1c13b818f00a6073400080db003e008c1688d3702ca09d2011c23f00ee1a8a00fc00d003a0abc1598117069500660068011003a063c53b811902ee15542b08d550027000c00080db001628c452381d114c900360098003032600640138623027605d42aa85750076003401183d300aa00040c581cf003e02c4018802f01a6202c052897d150500c62548711069e0b4c1724027803200ec006800303260f4c02a800b03162614099824f017a088c14d81b8803300c40018193185a05cc2aa8575001607341d8800d00460f4c02a8001031613140e7811f0032119422b8429004e007a00cc0190063000c00581cd001a008c0c9802b87620f4c02a818b130a04cc12880bd0552088c1e580650435008e001819300160132006c00d004629dc018855d0b4e364c001800101b6299c532832d14d1008e006802b00460c32017c64702c2310c1c1846a804700ac0068003000200ec06d828b1102047401186508057000c005802b039a0ec400685c88057000c004800d022a064c0be828b012a006c439808b0cf613cc2b58593059a380c4118023806a06fa006c00d002700046aa80ca801b041c00981cb001a000c61681730aaa15d400983b10002036c00f8023062a12ec42d8457039e10a4013c0b1120e282a011c00d04a230b40b985550b56004c1d8802301820602011c5690006064c00580230926114c17c82ad079a024c14b818080470aa42b483b10006064c000800b05d63624271820b00420ad414b8567034e00fc538810b04c9003600983b1001a126c22980230036009c10b8968804f006c15482c512d1008e22983b109361c1410b81d7022e024a009c0130016000c0e68df9003e04ec0ba85550aea00ec00080db00320c5418b81fb1016034c0e784331b09007e000800b149a27ac2308a4e803300041a782d3151a27dc2308a8e8027000c09d81750ab6160c009824f001607342ac86030aaa15d401d800101b6006439383151016034c25d8433014a02cc0e780bd046a06c415483ef12de293c3148a4a8033002c001813b02ea156c2c18013049e073401d80190082060200cc0030016073417f8193027605d42ad85830026093c2ac8603007600041548019101602d412c825b034e290454784c9151900660c08007943e0a5c00340138006000406d88d9002603d40ed8207014d004e0058003039a000406d80f7063e16dc351400780a209ba000c0070056000c00580010032004c0c78011023205dc2ae855b0b4e160c6c98bf717c62f04605802f182100660008007003201240c781191aaa2f04021824680330004009c00700560f3c0bb8d550aba2c0c2948533194d000600081cb000e000c00c801d059200ac0c981730ab6160c2ae85330a52004c49181cf194e2c540568af48027004c00c801d05150066015801d02e6155c286855d0a6614a42aa85ab000200ec003801905e6329c58d8b090cba179a00cc01d000e04ec009827d0032008c035401980062c6c57a822d044d004e0058003003a04ec004802b032605cc2ab850d0aba14a42aa85ab02fa001c4c28873003613cc20881270ad6183c21380230bce2c22003c00103960064003817b1aaa00ac6f085570a1a1564301855b0b060e9400184ab006e2bf40c788b502a2004a00cc00103960004003801902f6063c6aa802b1bc2155c286802680333554015817b0006064c6f085550aea0e940058b0515be2b5c00f8acb085a0fdc19d8018806f002c5828acb15d22b7c57e802f890604146cb401f874a2c1456b8aff098606b200ccacb15d22b7c57c838d009e2bea003c001000e0064001801d032600ac6f081cb02f6004e2ad85830aba14a45798b1305ee134c0828b07018e080a003c001003200740158de10aba14a40bd8071000e09f45838239008a358c6f480f5020600740058ae303962c7401d8de10aaa15d41d280d300122b6405283f7113206b4037897d084a12fc00f4007803a072c0bd8b1d00361084212801b00162b8c21689350006064c0be802b1bc215742948555074a059c4398009130a100c25f8127160e15bc11c83f1077a1542000c003001607340098007000235540088c0c800f000c0038013005e00ac00581730aba14ec00e800117e210145a840018006001c0098001005f016c33a4001800200ac0b9855d00260e7c2998171155d004e0038013000600bc000c02b02e61574294805f0a760002017c05b01fa12c2009c3a5005605cc2ae85a70c2200640098003001607340ae818f168d004e00e8012800f00ac0b9855d0b4e364c001800b039a001c0178049181a008c581402f805e001c001800b039a012401581730aba14a401b8c05163603f403040378006002c0e6815d000e0e7c011804d057500be001800b039a001c0248aaf00462d42003c12f000e000c00581cd009200ac0b985570a1a05ec013c0271601001e001800b039a0e940248007092600dc03386d30d3201c407e802e80e300ac0b985570a1a000c0bd802715e5019e001800b039a11d40248873003613cc001802b001607340ae81730aba14a40be8009024e15ac2c9806701fa1134701820480cf006c00184ad00f61be2026c27d1309001e01b800d0006002c0e683b1074a) (q (ReplayFast.packedGroup 6 0xc062800d0186072c0e08119002200d42588033006200ac0168023005201a439984bf085a14d4126863b197611e41984011803610440088764802b047441640118396030c062801b10e613cc06e8d1b087e11641ff85470b26173463b833d19761e8a000c0110016000c003800101be0132000c00100350046023800d047e030c00181650a060bf40058007039607041a3826701b20f8c0c783e7092a180439f81af05660d2415382e10586021c41d400d803600540088001879e0034000804301420a1200ac00710e6000c0e681ab104a204c30487aa801700e40058063002a37dc00383e711d20acc1a5811710b1005600580390006064c00a8003000e00f4022401582c20c6400b8098801700e406180f50006072c0e0800b003a063c08c8cb90976036c01388bb006d002e001800700320bf400a80070072041c0e080030326261400f818704de002c50f80c8803300e40e58003000e00fc1b280390006001c0b080f5193a064c323820912c20062023c00711b100661e781931246006201cc003000e00e408a82fd0632005200cc4bb003100e60018dcb0072001c01ec2fd002b006c00a830a8073000c0b080e5000e051c08785c701c6369c358821e802b00e400d8873072e053463b8c7b0b32164c2ca88150a9216143058056800706440014007800e0044003801d023200f402483eb0382011c1f4818f002a0a0402584bb046e07ac1c78145041e07b200ac007003a01241f5803d031e0fa40e0804f097603bc2db8237058e01440cc801505321dda028c5b70549013e08c804b81b600d401885f7004d011e01e804901ea0704003801d02320fac0c78cb90976036c01a88bb004d00f60038011008e01240e6800707d20fac00e818f007a013425d81b7036a098c14383fd00960a0411881ec809707340d5803b0eb21d443c386090e5d011e0248007003a012c083863f008d013606d802d006a00ac2e98030809306440034045838e072c254400180020c8a021c00105a901060008326807f0004041403b8002175201bc001187900d60008b808063000455b402d80022e32015c00116d100a60008b78804f00045ad402380022e3a010c0011659002e00080db17162e345b48ab702de0e640ce4007800e002c17e831500fa0a5400d890118f60d1415e400b800e122400186af0386064c145802b0271001e01080070396000c0118029004e0034295800b0035003600089e715822b0c0068ab880530004001819300960c4449e863f069e0b4c5138bab175200345c840238386072c0c98107076209f412884570052008c25d80bd03720a6c0f6402380021ac46c4885b0762012c65981f901d6026c0c5834b007e289c5b88509157d00861468001000e072c00185d5022a070c0c9828b00561dca009c0010baa1a1436c40078002004c001819302fa002401181c1000e031401083b3068e248414485b702660c740138107055e0acc504828f04220f2c19e836703de078c06a84af005a00c43d488550ebe214c35087011022207c02c82d4806313c42cc85930b2200c409a808b06521c8a018c56b04560fcc33d881f09a900b6000865f005e028429540278002036c5c58b8d001a2e02010c007038209f401d8267005212ec0e28107049e02f4343829903d9001e0e08193062e0c4406880cf000e0ecc4908289004203c44ae40198002036c5c181971701001e000810d062e03d43ad827d0032093c0c080d1000e0102011c0090456004c17e8003185a008c013831d006200f41d9802d0976095426680f280630c74173827d005200c425d807506a500c60008c2d069e0b4c27085b4805f00045148481145900b60008b8b171a2da45c78ab7088a2e040ab806c804f000c0098023039a064c18482e3004e07a4083815b03ca00b420a893c805b09f40148a1f03d900a600080ba804f0004616875b124612ec06d8b8b171a2da45c78ab7088a2e145c1816b07ee01a411e80ab08561532011c1cd0326012c3248cb30a0a007c24781e90fce056c0f28079190e0a7c15084bd0609007e000801b09760c9a00cc001069e0b4c5d68ba91712120401140138002000c04180190382007c00986810cfe16dc1808ba1069e0a34154803b04d1004e00080030eb6020c00c81c1003e19fc2db828d0076004c127806504ba02f2009c00103362e945128abd16de004c0ce401f83260344067801f0516257409987e102a61c42011c001144e2afc5d487311731007e106867e8033045400085d5039a06ac0574013800209e2001c001000606340098ac31456028438340138036108c0008ac114522d8c0d08b72801b108c01640038002000c004822b031a06f40e381c90036004c16a800d08460062009c001185a09f416a801f15862cbc1778b7516fa2e6c0058012803f00042118ac1000228a45b98b5d0a1100660008ac3165e2ecc5be808f1729004e054850a8007071c001400b80020aaa001c001037a07240018c2d042608540c6801f002600644b28023000203fc005845b1641006600086d905561e62009c00100261b6405080191451004e000801300470b5400d401f800209e427240038002000c4f3401988fe28b2009c00112ca03fc09b400d80022ebc0148b92801700045d28b7d01d22cba001c00115322b1455a8ac113022af2000c00d003a29dc001800101b6) (ReplayFast.packedGroup 3 0x38003008e00040028009003a006c0058951007e1c3400a807a8017001c001804700020014004800b00761d5408e80128013007428180dd03aa22040078430800b000400e80470016000c003800512a2170c0e083470706064c0c5843d060d0016000801d0036000c0208001000e002400683b1000900360038009000200740058003013e005401780fd004a0082004c00b0002007400380470036000c28180090d520ec467081c308a6057400789850022062c3ef82c502da0032008c98501f606240a2805d12d500360a186d68013011c00181cd00fe064a000c001000e006c023887309e60024208822b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18952 : (runProg 6 (evenMask 217) (s18952,get4 s18952 0) p18952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h42 h68 h84 h86 h88 h90 h94 h104 h106
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5636 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z6733 u68 68) u85 85),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z7683 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3811⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5784 u36 36),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1852,(R (R Z6872 u68 68) u118 118),Z1852,Z1852⟩,Z3086,(R Z4434 u38 38)⟩,⟨⟨Z581,(R Z5999 u68 68),Z581,Z581⟩,⟨Z2249,(R Z6998 u70 70),Z2249,Z2249⟩,(R u63 Z3274 63),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨Z937,Z6246,Z937,Z937⟩,⟨(R u49 Z2524 49),(R Z7228 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3582,(R (R Z5038 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1471 u30 30),(R (R Z6756 u68 68) u82 82),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u40 Z2862 40),(R Z7844 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3860⟩,⟨⟨(R u40 Z366 40),(R Z5812 u38 38),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1907,(R Z6891 u70 70),Z1907,Z1907⟩,Z3116,(R Z4547 u96 96)⟩,⟨⟨(R u15 Z634 15),(R (R Z6035 u70 70) u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2294 u106 106),(R Z7037 u82 82),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3345,(R (R (R (R Z4888 u42 42) u72 72) u106 106) u126 126)⟩,⟨⟨Z1148,Z6438,Z1148,Z1148⟩,⟨(R u49 Z2546 49),(R Z7283 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3633,(R (R (R Z5120 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5732 u42 42) u96 96) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6789 u68 68) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2955 113),Z3886⟩,⟨⟨Z455,(R (R (R Z5842 u42 42) u106 106) u126 126),Z455,Z455⟩,⟨(R Z2025 u104 104),(R (R Z6914 u70 70) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3188,(R (R (R Z4662 u42 42) u106 106) u120 120)⟩,⟨⟨(R u79 Z747 79),(R Z6099 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2352,(R Z7081 u85 85),Z2352,Z2352⟩,Z3432,(R Z4982 u38 38)⟩,⟨⟨(R u94 (R u90 Z1320 90) 94),Z6626,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2610 49),(R Z7360 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3670,(R (R (R Z5436 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z5761 u36 36) u42 42) u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1786 u36 36),(R (R Z6827 u68 68) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u63 Z3037 63),(R (R Z4046 u72 72) u126 126)⟩,⟨⟨Z536,(R Z5869 u120 120),Z536,Z536⟩,⟨(R Z2131 u106 106),(R Z6962 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3253 127),(R (R (R Z4758 u36 36) u72 72) u78 78)⟩,⟨⟨(R u79 Z791 79),(R Z6199 u82 82),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7183 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3498,(R (R Z5012 u36 36) u38 38)⟩,⟨⟨Z1361,(R Z6710 u118 118),Z1361,Z1361⟩,⟨(R (R Z2673 u20 20) u36 36),Z7594,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3733,(R Z5600 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5648,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1423 90),(R Z6740 u68 68),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7687 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3817⟩,⟨⟨(R u15 Z302 15),(R (R (R Z5789 u38 38) u42 42) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6876 u68 68) u118 118),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z3094,(R (R Z4470 u93 93) u96 96)⟩,⟨⟨Z590,(R Z6010 u68 68),Z590,Z590⟩,⟨Z2273,(R (R Z7007 u70 70) u118 118),Z2273,Z2273⟩,Z3318,(R (R Z4864 u36 36) u72 72)⟩,⟨⟨(R u84 Z952 84),Z6274,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u113 Z2530 113),(R Z7234 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3593,Z5042⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5713 u36 36) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6761 u68 68) u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2912,Z7850,Z2912,Z2912⟩,Z3866⟩,⟨⟨(R u1 Z414 1),(R (R Z5818 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1955,(R Z6896 u70 70),Z1955,Z1955⟩,Z3121,(R (R (R Z4594 u38 38) u42 42) u106 106)⟩,⟨⟨Z676,(R Z6062 u70 70),Z676,Z676⟩,⟨Z2319,(R Z7048 u82 82),Z2319,Z2319⟩,Z3357,(R (R Z4910 u78 78) u96 96)⟩,⟨⟨(R Z1154 u24 24),Z6491,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2550 49),(R Z7287 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3641,(R (R Z5146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6812 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2965,(R (R Z3978 u72 72) u78 78)⟩,⟨⟨(R Z481 u42 42),(R (R (R Z5846 u42 42) u106 106) u126 126),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u40 Z2038 40),(R Z6920 u70 70),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R Z3201 u30 30),Z4694⟩,⟨⟨(R u79 Z754 79),Z6130,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2376,(R Z7135 u118 118),Z2376,Z2376⟩,Z3456,(R Z4988 u120 120)⟩,⟨⟨(R u94 (R u90 Z1327 90) 94),(R Z6666 u118 118),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2624 113),(R Z7428 u85 85),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3692,(R (R Z5469 u36 36) u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5768 u36 36) u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1796,(R Z6845 u68 68),Z1796,Z1796⟩,(R u127 Z3051 127),Z4106⟩,⟨⟨(R u79 Z545 79),(R (R Z5955 u68 68) u70 70),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2191,(R Z6972 u70 70),Z2191,Z2191⟩,(R u127 Z3260 127),(R (R Z4766 u72 72) u78 78)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6214 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2501 u104 104),(R (R Z7190 u82 82) u85 85),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3524,(R Z5016 u36 36)⟩,⟨⟨Z1382,(R (R Z6715 u68 68) u70 70),Z1382,Z1382⟩,⟨(R u84 Z2689 84),Z7609,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3762,(R (R Z5607 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5661 u93 93) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1430,(R Z6745 u68 68),Z1430,Z1430⟩,⟨(R u63 Z2815 63),(R Z7768 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3830⟩,⟨⟨(R u15 Z317 15),(R (R (R (R Z5799 u38 38) u42 42) u106 106) u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1892 u38 38),(R Z6880 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3099,(R (R Z4502 u93 93) u120 120)⟩,⟨⟨(R Z613 u68 68),(R Z6019 u68 68),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z2277,(R Z7027 u70 70),Z2277,Z2277⟩,Z3322,(R (R Z4874 u38 38) u72 72)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z6290,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u113 Z2537 113),(R Z7253 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3613,Z5049⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5718 u38 38) u42 42) u96 96) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6769 u68 68),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u49 Z2930 49),Z3875⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5822 u42 42) u106 106) u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6900 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R u63 Z3125 63),(R (R Z4610 u38 38) u120 120)⟩,⟨⟨(R Z695 u30 30),(R Z6082 u70 70),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2330,(R Z7052 u82 82),Z2330,Z2330⟩,Z3375,(R Z4916 u78 78)⟩,⟨⟨(R Z1259 u26 26),(R Z6563 u118 118),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2575 113),(R Z7291 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3647,(R (R Z5155 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5748 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1751,(R Z6817 u68 68),Z1751,Z1751⟩,(R (R Z2990 u26 26) u42 42),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u90 Z499 90),(R (R (R Z5850 u42 42) u106 106) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z6929 u70 70),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,(R u63 Z3238 63),(R (R Z4733 u72 72) u78 78)⟩,⟨⟨(R u15 Z761 15),Z6167,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2401,(R Z7170 u118 118),Z2401,Z2401⟩,Z3465,(R (R (R Z4995 u42 42) u93 93) u106 106)⟩,⟨⟨Z1343,(R Z6683 u118 118),Z1343,Z1343⟩,⟨(R u113 Z2635 113),(R Z7450 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3701,(R (R (R Z5489 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z5772 u36 36) u42 42) u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1800,(R Z6852 u68 68),Z1800,Z1800⟩,(R u127 Z3062 127),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u79 Z556 79),(R (R Z5963 u68 68) u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2235,(R Z6978 u70 70),Z2235,Z2235⟩,(R u63 Z3265 63),(R (R (R Z4831 u42 42) u72 72) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6222 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2505 u104 104),(R (R Z7198 u82 82) u85 85),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3542,(R (R Z5020 u36 36) u126 126)⟩,⟨⟨Z1392,(R (R Z6722 u68 68) u70 70),Z1392,Z1392⟩,⟨(R u49 Z2701 49),(R Z7630 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3771,(R Z5613 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5688 u42 42) u93 93) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1440 84),(R (R (R Z6749 u68 68) u82 82) u85 85),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 Z2846 127),Z7816,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3848⟩,⟨⟨(R u79 Z344 79),(R (R Z5804 u38 38) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1900,(R (R Z6884 u70 70) u82 82),Z1900,Z1900⟩,Z3108,(R (R Z4520 u38 38) u96 96)⟩,⟨⟨(R Z617 u68 68),(R Z6026 u68 68),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z2287,(R Z7031 u70 70),Z2287,Z2287⟩,Z3326,(R (R (R Z4884 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1046 u22 22),(R Z6330 u85 85),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u49 Z2542 49),(R Z7261 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3618,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5723 u38 38) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6781 u68 68) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2946 113),Z3881⟩,⟨⟨(R u65 Z441 65),(R (R Z5838 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1993,(R (R Z6907 u70 70) u82 82),Z1993,Z1993⟩,(R u127 Z3162 127),(R (R Z4654 u42 42) u106 106)⟩,⟨⟨(R u79 Z742 79),(R Z6091 u70 70),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2345,(R Z7076 u85 85),Z2345,Z2345⟩,Z3417,(R (R Z4920 u78 78) u126 126)⟩,⟨⟨Z1277,(R Z6595 u118 118),Z1277,Z1277⟩,⟨(R u49 Z2597 49),Z7331,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3663,(R (R (R (R Z5175 u42 42) u78 78) u106 106) u120 120)⟩⟩,⟨⟨⟨Z146,(R (R Z5755 u36 36) u38 38),Z146,Z146⟩,⟨(R Z1760 u106 106),(R Z6823 u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z3018,(R Z4030 u72 72)⟩,⟨⟨(R u15 Z519 15),(R Z5854 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z2107 u42 42),(R (R Z6943 u70 70) u85 85),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3248 127),(R (R (R Z4744 u42 42) u72 72) u106 106)⟩,⟨⟨(R u15 Z765 15),(R Z6186 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7175 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3491,(R (R (R Z5005 u42 42) u96 96) u106 106)⟩,⟨⟨Z1350,(R Z6702 u118 118),Z1350,Z1350⟩,⟨(R Z2669 u20 20),(R (R Z7481 u85 85) u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3726,(R (R (R (R Z5493 u42 42) u87 87) u106 106) u126 126)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5779 u36 36),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1815,(R Z6860 u68 68),Z1815,Z1815⟩,Z3074,(R (R Z4178 u78 78) u120 120)⟩,⟨⟨Z568,(R Z5989 u68 68),Z568,Z568⟩,⟨Z2240,(R Z6992 u70 70),Z2240,Z2240⟩,(R u63 Z3269 63),(R (R (R Z4849 u36 36) u72 72) u96 96)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z6230 u82 82),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u49 Z2514 49),(R Z7215 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3561,Z5034⟩,⟨⟨Z1401,(R (R Z6728 u68 68) u70 70),Z1401,Z1401⟩,⟨(R u49 Z2717 49),Z7675,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3795,(R Z5623 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5637 u42 42) u106 106) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z6736 u68 68),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2755,Z7684,Z2755,Z2755⟩,Z3813⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5785 u36 36) u126 126),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1858,(R Z6873 u68 68),Z1858,Z1858⟩,Z3087,Z4454⟩,⟨⟨Z582,(R Z6006 u68 68),Z582,Z582⟩,⟨Z2252,(R (R Z6999 u70 70) u118 118),Z2252,Z2252⟩,(R u127 Z3296 127),(R (R (R Z4859 u36 36) u38 38) u72 72)⟩,⟨⟨(R Z940 u20 20),Z6254,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u113 Z2525 113),(R Z7229 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3585,(R (R (R Z5039 u42 42) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5709 u36 36) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1553,(R (R Z6758 u68 68) u82 82),Z1553,Z1553⟩,⟨(R u40 Z2871 40),Z7845,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3861⟩,⟨⟨(R u40 Z368 40),(R (R Z5814 u38 38) u120 120),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1911,(R Z6892 u70 70),Z1911,Z1911⟩,Z3118,(R (R Z4550 u96 96) u126 126)⟩,⟨⟨(R u79 Z657 79),(R Z6038 u70 70),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2295,(R (R Z7038 u82 82) u85 85),Z2295,Z2295⟩,Z3352,(R Z4896 u72 72)⟩,⟨⟨(R Z1150 u24 24),(R Z6442 u118 118),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2547 49),(R Z7284 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3635,(R (R (R Z5138 u36 36) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6792 u68 68) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2956 113),(R Z3895 u72 72)⟩,⟨⟨Z459,(R (R Z5843 u42 42) u106 106),Z459,Z459⟩,⟨(R Z2027 u104 104),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3194,(R (R (R Z4663 u42 42) u106 106) u120 120)⟩,⟨⟨(R u79 Z748 79),(R Z6102 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2358,Z7104,Z2358,Z2358⟩,Z3434,(R (R Z4984 u42 42) u106 106)⟩,⟨⟨(R u94 (R u90 Z1321 90) 94),Z6627,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2621 113),(R Z7390 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3689,(R (R (R (R Z5447 u42 42) u87 87) u93 93) u106 106)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z5764 u36 36),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1787 u36 36),(R Z6828 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z3045 127),(R Z4050 u78 78)⟩,⟨⟨(R u79 Z539 79),(R (R Z5872 u120 120) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z2133 u106 106),(R Z6968 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3254 127),(R (R (R (R Z4761 u42 42) u72 72) u78 78) u106 106)⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R Z6202 u82 82),(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨Z2454,(R Z7185 u82 82),Z2454,Z2454⟩,Z3505,(R Z5013 u36 36)⟩,⟨⟨Z1364,(R Z6711 u118 118),Z1364,Z1364⟩,⟨(R u84 Z2682 84),(R Z7595 u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3739,(R (R (R Z5601 u42 42) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5650 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z1424 90),(R Z6742 u68 68),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7761 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3820⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5796 u38 38) u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z6877 u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,Z3095,(R (R Z4478 u38 38) u93 93)⟩,⟨⟨Z595,(R Z6013 u68 68),Z595,Z595⟩,⟨Z2274,(R Z7013 u70 70),Z2274,Z2274⟩,Z3319,(R (R (R Z4865 u36 36) u72 72) u120 120)⟩,⟨⟨(R Z969 u87 87),Z6278,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u113 Z2531 113),(R Z7235 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3594,(R Z5044 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2920 49),(R Z7852 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3868⟩,⟨⟨(R u1 Z415 1),(R (R Z5819 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6897 u70 70),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3122,(R (R (R Z4596 u38 38) u42 42) u106 106)⟩,⟨⟨Z682,(R Z6063 u70 70),Z682,Z682⟩,⟨Z2326,(R Z7049 u82 82),Z2326,Z2326⟩,Z3359,(R (R Z4911 u36 36) u78 78)⟩,⟨⟨Z1235,Z6546,Z1235,Z1235⟩,⟨(R u49 Z2551 49),(R (R Z7288 u82 82) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3642,(R (R (R (R Z5150 u36 36) u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨Z113,(R (R (R (R Z5737 u42 42) u96 96) u106 106) u126 126),Z113,Z113⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6814 u68 68),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z2966,(R (R Z3979 u72 72) u78 78)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R (R Z5847 u42 42) u106 106) u120 120),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u40 Z2039 40),(R Z6922 u70 70),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u63 Z3233 63),(R Z4706 u126 126)⟩,⟨⟨(R u79 Z757 79),Z6146,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z7165 u118 118),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,Z3458,Z4989⟩,⟨⟨(R u94 (R u90 Z1333 90) 94),(R Z6667 u118 118),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2632 113),(R Z7429 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3694,(R (R (R (R Z5474 u38 38) u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5769 u36 36) u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1797,(R (R Z6846 u68 68) u118 118),Z1797,Z1797⟩,(R u127 Z3056 127),Z4114⟩,⟨⟨(R u79 Z550 79),(R Z5958 u68 68),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2193,(R Z6973 u70 70),Z2193,Z2193⟩,(R u127 Z3261 127),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6215 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2502 u104 104),(R (R Z7194 u82 82) u85 85),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3536,(R Z5017 u36 36)⟩,⟨⟨Z1388,(R (R Z6718 u68 68) u70 70),Z1388,Z1388⟩,⟨(R u84 Z2693 84),(R Z7625 u118 118),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3763,(R (R Z5608 u36 36) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5665 u36 36) u42 42) u93 93) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z6746 u68 68) u118 118),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u63 Z2821 63),Z7783,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3832⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5800 u38 38) u42 42) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1893 u38 38),(R (R Z6881 u68 68) u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3100,(R (R Z4510 u93 93) u126 126)⟩,⟨⟨Z614,(R (R Z6022 u68 68) u118 118),Z614,Z614⟩,⟨Z2278,(R Z7028 u70 70),Z2278,Z2278⟩,Z3323,(R (R (R Z4876 u42 42) u72 72) u106 106)⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z6291,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u113 Z2538 113),(R Z7254 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3614,(R Z5050 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5719 u38 38) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1629 u30 30),(R Z6774 u68 68),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u49 Z2932 49),Z3878⟩,⟨⟨(R u65 Z434 65),Z5828,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z6902 u70 70) u82 82) u85 85),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R u63 Z3127 63),(R (R Z4618 u38 38) u126 126)⟩,⟨⟨(R u15 Z730 15),(R Z6086 u70 70),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2338,(R Z7066 u118 118),Z2338,Z2338⟩,Z3378,(R Z4917 u78 78)⟩,⟨⟨(R Z1260 u26 26),Z6566,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7292 u82 82) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3649,(R (R (R (R Z5158 u38 38) u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5750 u96 96) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1754,(R Z6819 u68 68),Z1754,Z1754⟩,(R u90 Z2995 90),(R (R Z4014 u38 38) u72 72)⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R (R (R Z5851 u42 42) u106 106) u120 120) u126 126),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z6930 u70 70) u118 118),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,(R u63 Z3239 63),(R Z4738 u72 72)⟩,⟨⟨(R u15 Z762 15),(R Z6170 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7171,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3467,(R Z5000 u93 93)⟩,⟨⟨Z1344,Z6690,Z1344,Z1344⟩,⟨(R u113 Z2636 113),(R (R Z7451 u85 85) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3703,(R (R (R Z5490 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z5773 u36 36) u42 42) u106 106) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1808,(R (R Z6854 u68 68) u118 118),Z1808,Z1808⟩,(R u127 Z3063 127),(R (R Z4154 u38 38) u78 78)⟩,⟨⟨(R u79 Z557 79),(R Z5966 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2236,(R Z6979 u70 70),Z2236,Z2236⟩,(R u63 Z3266 63),(R Z4836 u72 72)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z6223 u82 82),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u49 Z2509 49),(R (R Z7199 u82 82) u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3543,(R (R (R Z5022 u38 38) u42 42) u106 106)⟩,⟨⟨Z1393,(R (R Z6725 u68 68) u70 70),Z1393,Z1393⟩,⟨(R u49 Z2705 49),Z7631,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3773,(R Z5615 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5689 u42 42) u93 93) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1464,(R (R Z6752 u68 68) u82 82),Z1464,Z1464⟩,⟨(R u127 Z2849 127),Z7837,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3849⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5806 u38 38) u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1901,(R Z6885 u70 70),Z1901,Z1901⟩,Z3109,(R Z4534 u96 96)⟩,⟨⟨(R u15 Z621 15),(R Z6027 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2288,(R (R Z7034 u70 70) u118 118),Z2288,Z2288⟩,Z3327,(R (R (R Z4885 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1048 u22 22),(R Z6338 u85 85),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u49 Z2543 49),(R (R Z7263 u82 82) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3619,(R Z5056 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5724 u38 38) u96 96) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6783 u68 68) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2947 113),Z3882⟩,⟨⟨(R u65 Z446 65),(R (R Z5839 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z2015,(R (R Z6911 u70 70) u82 82),Z2015,Z2015⟩,(R u127 Z3164 127),(R (R Z4658 u42 42) u106 106)⟩,⟨⟨(R u79 Z743 79),(R (R Z6094 u70 70) u118 118),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2347,(R Z7077 u85 85),Z2347,Z2347⟩,Z3418,(R (R Z4956 u36 36) u87 87)⟩,⟨⟨(R Z1287 u93 93),Z6599,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u49 Z2598 49),Z7333,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3665,(R (R (R Z5176 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5757 u36 36) u38 38),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1762 u106 106),(R Z6824 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u63 Z3019 63),(R Z4034 u72 72)⟩,⟨⟨(R u15 Z529 15),Z5855,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z2108 u42 42),(R (R (R Z6944 u70 70) u85 85) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3249 127),(R Z4747 u72 72)⟩,⟨⟨(R u15 Z766 15),(R Z6194 u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7176 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3493,(R Z5008 u96 96)⟩,⟨⟨Z1351,(R Z6703 u118 118),Z1351,Z1351⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7486 u85 85) u118 118),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3727,(R (R Z5588 u36 36) u93 93)⟩⟩,⟨⟨⟨Z249,(R (R Z5780 u36 36) u120 120),Z249,Z249⟩,⟨Z1817,(R (R Z6861 u68 68) u118 118),Z1817,Z1817⟩,Z3075,(R (R Z4186 u78 78) u126 126)⟩,⟨⟨Z577,(R Z5991 u68 68),Z577,Z577⟩,⟨Z2241,(R Z6995 u70 70),Z2241,Z2241⟩,(R u63 Z3270 63),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z6231 u82 82),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),(R Z7224 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3572,(R Z5035 u126 126)⟩,⟨⟨Z1404,(R (R (R Z6729 u68 68) u70 70) u118 118),Z1404,Z1404⟩,⟨(R u49 Z2719 49),Z7678,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3799,Z5630⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5638,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z6738 u68 68),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2764,(R Z7685 u118 118),Z2764,Z2764⟩,Z3814⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5786 u36 36) u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1865 u104 104),(R Z6874 u68 68),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z3091,(R Z4458 u120 120)⟩,⟨⟨Z585,(R Z6007 u68 68),Z585,Z585⟩,⟨Z2261,(R Z7000 u70 70),Z2261,Z2261⟩,(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R Z4860 u36 36) u72 72)⟩,⟨⟨(R Z941 u20 20),Z6262,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u113 Z2526 113),(R Z7232 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3589,(R (R Z5040 u42 42) u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z5710 u36 36) u42 42) u96 96) u106 106),Z35,Z35⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6759 u68 68) u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u40 Z2873 40),(R Z7846 u118 118),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3863⟩,⟨⟨Z406,(R (R (R Z5815 u38 38) u120 120) u126 126),Z406,Z406⟩,⟨Z1913,(R Z6893 u70 70),Z1913,Z1913⟩,Z3119,(R (R (R Z4561 u36 36) u42 42) u106 106)⟩,⟨⟨(R u79 Z659 79),(R (R Z6042 u70 70) u85 85),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2317,(R Z7041 u82 82),Z2317,Z2317⟩,Z3353,(R Z4899 u72 72)⟩,⟨⟨(R Z1151 u24 24),Z6454,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u49 Z2548 49),(R (R Z7285 u82 82) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3637,(R (R (R (R Z5141 u42 42) u78 78) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6806 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2958 113),(R Z3931 u96 96)⟩,⟨⟨Z460,(R (R (R Z5844 u42 42) u106 106) u120 120),Z460,Z460⟩,⟨(R Z2028 u104 104),(R (R Z6916 u70 70) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R Z3199 u30 30),(R (R Z4665 u42 42) u106 106)⟩,⟨⟨(R u79 Z751 79),Z6106,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2364,(R Z7116 u118 118),Z2364,Z2364⟩,Z3437,Z4985⟩,⟨⟨(R u90 Z1324 90),Z6658,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2622 113),(R Z7397 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3690,(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z5765 u36 36) u120 120),Z194,Z194⟩,⟨(R Z1788 u36 36),(R Z6839 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3049 127),Z4070⟩,⟨⟨(R u79 Z543 79),Z5915,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z2134 u106 106),(R (R Z6969 u70 70) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3257 127),(R (R Z4764 u72 72) u78 78)⟩,⟨⟨Z811,(R Z6203 u82 82),Z811,Z811⟩,⟨Z2477,(R (R Z7186 u82 82) u118 118),Z2477,Z2477⟩,Z3506,(R (R (R Z5014 u36 36) u42 42) u106 106)⟩,⟨⟨Z1366,(R (R Z6713 u68 68) u70 70),Z1366,Z1366⟩,⟨(R u84 Z2683 84),Z7596,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3746,(R Z5604 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5653 u36 36) u93 93) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1428 84),(R Z6743 u68 68),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7766 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3823⟩,⟨⟨(R u15 Z314 15),(R (R (R Z5797 u38 38) u42 42) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6878 u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,Z3096,(R Z4494 u93 93)⟩,⟨⟨Z604,(R Z6014 u68 68),Z604,Z604⟩,⟨Z2275,(R (R Z7025 u70 70) u118 118),Z2275,Z2275⟩,Z3320,(R (R Z4866 u36 36) u72 72)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6282,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u113 Z2533 113),(R (R Z7236 u82 82) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3595,Z5045⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5715 u36 36) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6763 u68 68) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2921 49),Z3873⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5820 u42 42) u106 106) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6898 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z3123,(R Z4606 u38 38)⟩,⟨⟨Z689,(R Z6066 u70 70),Z689,Z689⟩,⟨Z2328,(R Z7050 u82 82),Z2328,Z2328⟩,Z3372,(R Z4913 u78 78)⟩,⟨⟨Z1247,Z6558,Z1247,Z1247⟩,⟨(R u113 Z2569 113),(R Z7289 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3644,(R (R Z5153 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5738 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6815 u68 68),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R Z2986 u42 42),(R Z3998 u72 72)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5848 u42 42) u106 106),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u40 Z2040 40),(R Z6923 u70 70),(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u63 Z3235 63),(R Z4718 u126 126)⟩,⟨⟨(R u15 Z759 15),Z6158,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7167,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3460,(R (R Z4992 u36 36) u93 93)⟩,⟨⟨(R u90 (R Z1338 u82 82) 90),Z6670,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2633 113),(R (R Z7432 u85 85) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3696,(R (R (R Z5481 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5770 u36 36) u42 42) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1798,(R Z6847 u68 68),Z1798,Z1798⟩,(R u127 Z3057 127),(R Z4138 u78 78)⟩,⟨⟨(R u79 Z551 79),(R Z5959 u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2217,(R Z6976 u70 70),Z2217,Z2217⟩,(R u127 Z3263 127),(R (R Z4827 u72 72) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6218 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2503,(R (R Z7196 u82 82) u85 85),Z2503,Z2503⟩,Z3538,(R (R Z5018 u36 36) u120 120)⟩,⟨⟨Z1389,(R (R Z6719 u68 68) u70 70),Z1389,Z1389⟩,⟨(R Z2694 u120 120),Z7626,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3765,(R Z5609 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5668 u36 36) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z6747 u68 68),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u63 Z2826 63),Z7793,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3842⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z5801 u38 38) u42 42) u106 106) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1894 u38 38),(R Z6882 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3105,(R (R Z4515 u36 36) u96 96)⟩,⟨⟨(R Z615 u68 68),(R (R Z6023 u68 68) u118 118),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z2285,(R (R Z7029 u70 70) u118 118),Z2285,Z2285⟩,Z3324,(R Z4881 u72 72)⟩,⟨⟨Z1037,(R Z6302 u85 85),Z1037,Z1037⟩,⟨(R u113 Z2540 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3615,Z5052⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5721 u38 38) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6777 u68 68) u118 118),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u113 Z2940 113),Z3879⟩,⟨⟨(R u65 Z437 65),Z5833,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1977,(R (R Z6904 u70 70) u82 82),Z1977,Z1977⟩,(R u63 Z3128 63),(R (R Z4622 u42 42) u106 106)⟩,⟨⟨(R u15 Z732 15),(R Z6089 u70 70),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2342,(R Z7070 u85 85),Z2342,Z2342⟩,Z3380,(R (R Z4918 u78 78) u120 120)⟩,⟨⟨(R u90 Z1264 90),Z6567,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2594,(R Z7301 u85 85),Z2594,Z2594⟩,Z3651,(R (R (R Z5173 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5752 u96 96) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1757,(R Z6820 u68 68),Z1757,Z1757⟩,(R u90 Z3006 90),(R (R (R Z4022 u42 42) u72 72) u106 106)⟩,⟨⟨Z512,(R (R (R Z5852 u42 42) u106 106) u126 126),Z512,Z512⟩,⟨Z2083,(R (R Z6934 u70 70) u85 85),Z2083,Z2083⟩,(R u63 Z3242 63),(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R u15 Z763 15),(R (R Z6174 u82 82) u85 85),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7172 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3488,(R (R Z5002 u36 36) u96 96)⟩,⟨⟨Z1345,(R Z6694 u118 118),Z1345,Z1345⟩,⟨Z2647,(R (R Z7477 u85 85) u118 118),Z2647,Z2647⟩,Z3704,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5774 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1813,(R Z6855 u68 68),Z1813,Z1813⟩,Z3071,(R Z4170 u78 78)⟩,⟨⟨Z565,(R (R Z5970 u68 68) u85 85),Z565,Z565⟩,⟨Z2237,(R (R Z6980 u70 70) u118 118),Z2237,Z2237⟩,(R u63 Z3267 63),(R (R (R Z4838 u72 72) u93 93) u96 96)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z6226 u82 82) u118 118),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u49 Z2510 49),(R (R (R Z7200 u82 82) u85 85) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3553,(R Z5027 u38 38)⟩,⟨⟨Z1394,(R (R Z6726 u68 68) u70 70),Z1394,Z1394⟩,⟨(R u49 Z2706 49),(R Z7632 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3774,(R (R (R Z5618 u38 38) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5690 u42 42) u93 93) u106 106) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1465,(R (R Z6754 u68 68) u82 82),Z1465,Z1465⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7842 u118 118),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3854⟩,⟨⟨(R u40 Z357 40),(R Z5807 u38 38),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1905,(R (R Z6886 u70 70) u85 85),Z1905,Z1905⟩,Z3111,(R Z4538 u96 96)⟩,⟨⟨(R u15 Z622 15),(R Z6030 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2291 u106 106),(R Z7035 u70 70),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3328,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120)⟩,⟨⟨Z1141,Z6410,Z1141,Z1141⟩,⟨(R u49 Z2544 49),(R (R Z7281 u82 82) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3620,(R (R (R (R Z5095 u42 42) u78 78) u87 87) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z5725 u42 42) u96 96) u106 106),(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6787 u68 68) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2952 113),Z3884⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z2016,(R (R Z6912 u70 70) u82 82),Z2016,Z2016⟩,(R (R Z3175 u93 93) u126 126),(R (R Z4660 u42 42) u106 106)⟩,⟨⟨(R u79 Z744 79),(R (R Z6095 u70 70) u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2348,(R Z7078 u85 85),Z2348,Z2348⟩,Z3420,(R (R (R Z4959 u42 42) u87 87) u106 106)⟩,⟨⟨(R u94 (R u90 Z1315 90) 94),Z6618,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2608 49),(R Z7341 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3666,(R (R (R (R Z5177 u42 42) u78 78) u106 106) u126 126)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5758 u36 36) u38 38) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1763 u106 106),(R Z6825 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u63 Z3024 63),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u15 Z530 15),(R Z5863 u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z2121,(R Z6959 u70 70),Z2121,Z2121⟩,(R u127 Z3250 127),(R Z4749 u72 72)⟩,⟨⟨(R u15 Z767 15),(R Z6195 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7179 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3495,(R (R Z5009 u96 96) u120 120)⟩,⟨⟨Z1355,Z6706,Z1355,Z1355⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7488 u85 85) u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3729,(R (R Z5598 u36 36) u96 96)⟩⟩,⟨⟨⟨Z258,(R Z5781 u36 36),Z258,Z258⟩,⟨Z1846,(R Z6862 u68 68),Z1846,Z1846⟩,Z3082,(R (R (R Z4342 u42 42) u87 87) u106 106)⟩,⟨⟨Z579,(R Z5994 u68 68),Z579,Z579⟩,⟨Z2242,(R Z6996 u70 70),Z2242,Z2242⟩,(R u63 Z3271 63),(R (R Z4854 u72 72) u96 96)⟩,⟨⟨Z917,(R Z6234 u85 85),Z917,Z917⟩,⟨(R u49 Z2518 49),(R (R Z7225 u82 82) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3575,(R (R Z5036 u42 42) u106 106)⟩,⟨⟨Z1413,(R (R Z6730 u68 68) u70 70),Z1413,Z1413⟩,⟨(R u113 Z2738 113),(R Z7680 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3800,(R (R Z5634 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5643,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z6739 u68 68),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R Z2775 u22 22),Z7686,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3816⟩,⟨⟨Z300,(R (R Z5788 u36 36) u126 126),Z300,Z300⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6875 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,Z3093,(R Z4466 u126 126)⟩,⟨⟨Z588,(R Z6009 u68 68),Z588,Z588⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z7006 u70 70),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3317,(R (R (R (R Z4861 u36 36) u42 42) u72 72) u106 106)⟩,⟨⟨(R u84 Z951 84),Z6270,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u113 Z2527 113),(R Z7233 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3591,(R (R (R Z5041 u42 42) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5712 u36 36) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6760 u68 68) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2881 u24 24),(R Z7848 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3864⟩,⟨⟨(R u1 Z408 1),(R (R Z5817 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1923,(R Z6895 u70 70),Z1923,Z1923⟩,Z3120,(R Z4574 u36 36)⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z6054 u70 70),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2318,(R Z7043 u82 82),Z2318,Z2318⟩,Z3355,(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R Z1153 u24 24),(R Z6487 u118 118),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2549 49),(R Z7286 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3639,(R (R Z5144 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6808 u68 68),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,Z2961,(R Z3974 u72 72)⟩,⟨⟨(R Z480 u26 26),(R (R Z5845 u42 42) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z2029,(R Z6919 u70 70),Z2029,Z2029⟩,(R Z3200 u30 30),Z4678⟩,⟨⟨(R u79 Z752 79),(R Z6110 u85 85),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2369 u38 38) u42 42),Z7134,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3451,Z4987⟩,⟨⟨(R u94 (R u90 Z1326 90) 94),Z6662,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2623 113),(R (R Z7421 u85 85) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3691,(R (R (R (R Z5466 u36 36) u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5766 u36 36),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1789 u36 36),(R Z6843 u68 68),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3050 127),(R Z4078 u96 96)⟩,⟨⟨(R u79 Z544 79),(R (R Z5954 u68 68) u70 70),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z2189,(R Z6970 u70 70),Z2189,Z2189⟩,(R u127 Z3259 127),(R (R (R Z4765 u72 72) u78 78) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6210 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2492,(R Z7187 u82 82),Z2492,Z2492⟩,Z3517,(R Z5015 u36 36)⟩,⟨⟨Z1381,(R (R (R Z6714 u68 68) u70 70) u82 82),Z1381,Z1381⟩,⟨(R u84 Z2688 84),Z7604,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3756,(R (R Z5605 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5656 u42 42) u93 93) u96 96) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1429 84),(R Z6744 u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7767,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3826⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5798 u38 38) u42 42) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1871,(R (R Z6879 u68 68) u118 118),Z1871,Z1871⟩,Z3097,(R Z4498 u93 93)⟩,⟨⟨(R Z612 u68 68),(R Z6018 u68 68),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z2276,(R Z7026 u70 70),Z2276,Z2276⟩,Z3321,(R (R (R (R Z4869 u38 38) u42 42) u72 72) u106 106)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z6286 u118 118),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u113 Z2534 113),(R Z7237 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3596,Z5047⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5716 u36 36) u96 96) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6767 u68 68),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u49 Z2927 49),Z3874⟩,⟨⟨(R u1 Z421 1),(R (R Z5821 u42 42) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R Z6899 u70 70) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,Z3124,(R Z4608 u38 38)⟩,⟨⟨(R Z694 u30 30),(R Z6078 u70 70),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2329,(R (R Z7051 u82 82) u118 118),Z2329,Z2329⟩,Z3373,(R (R (R Z4914 u42 42) u78 78) u106 106)⟩,⟨⟨Z1248,(R Z6562 u118 118),Z1248,Z1248⟩,⟨(R u113 Z2570 113),(R (R Z7290 u82 82) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3645,(R (R (R Z5154 u36 36) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5743 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1750,(R (R Z6816 u68 68) u118 118),Z1750,Z1750⟩,(R (R Z2989 u26 26) u42 42),(R (R Z4002 u72 72) u93 93)⟩,⟨⟨(R u90 Z488 90),(R (R (R Z5849 u42 42) u106 106) u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u40 Z2050 40),(R Z6926 u70 70),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u63 Z3237 63),(R (R Z4726 u120 120) u126 126)⟩,⟨⟨(R u15 Z760 15),(R Z6162 u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z7168 u118 118),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3464,(R Z4994 u93 93)⟩,⟨⟨Z1341,(R Z6682 u118 118),Z1341,Z1341⟩,⟨(R u113 Z2634 113),(R Z7433 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3697,(R (R (R Z5488 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R (R Z5771 u36 36) u42 42) u106 106) u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1799,(R Z6851 u68 68),Z1799,Z1799⟩,(R u127 Z3061 127),(R (R Z4142 u78 78) u93 93)⟩,⟨⟨(R u79 Z555 79),(R (R Z5962 u68 68) u82 82),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2229,(R Z6977 u70 70),Z2229,Z2229⟩,Z3264,(R (R Z4828 u36 36) u72 72)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6219 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2504 u104 104),(R (R Z7197 u82 82) u85 85),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3540,(R Z5019 u36 36)⟩,⟨⟨Z1390,(R (R Z6721 u68 68) u70 70),Z1390,Z1390⟩,⟨Z2700,Z7627,Z2700,Z2700⟩,Z3769,(R Z5611 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5673 u38 38) u42 42) u93 93) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1436 90),(R (R Z6748 u68 68) u82 82),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2829,(R Z7810 u118 118),Z2829,Z2829⟩,Z3847⟩,⟨⟨(R u79 Z341 79),(R Z5803 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1899,(R (R Z6883 u68 68) u118 118),Z1899,Z1899⟩,Z3107,(R (R Z4518 u38 38) u96 96)⟩,⟨⟨(R Z616 u68 68),(R Z6025 u68 68),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z2286,(R Z7030 u70 70),Z2286,Z2286⟩,Z3325,(R (R (R Z4883 u42 42) u72 72) u106 106)⟩,⟨⟨Z1038,(R Z6310 u85 85),Z1038,Z1038⟩,⟨Z2541,(R Z7256 u82 82),Z2541,Z2541⟩,Z3616,(R Z5053 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6778 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2943 113),Z3880⟩,⟨⟨(R u65 Z440 65),(R Z5835 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u40 Z1978 40),(R (R Z6905 u70 70) u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 Z3140 63),(R Z4638 u120 120)⟩,⟨⟨(R u15 Z741 15),(R Z6090 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2344,(R Z7074 u85 85),Z2344,Z2344⟩,Z3412,(R Z4919 u78 78)⟩,⟨⟨(R u90 Z1265 90),(R Z6594 u118 118),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2595 49),(R Z7306 u85 85),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3661,(R (R (R Z5174 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R (R Z5754 u36 36) u38 38) u42 42) u106 106),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1759 u106 106),(R Z6821 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R Z3012 u106 106) u126 126),(R (R (R Z4023 u42 42) u72 72) u106 106)⟩,⟨⟨(R u15 Z518 15),Z5853,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z2104 u42 42),(R (R Z6936 u70 70) u85 85),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3247 63),(R (R Z4741 u36 36) u72 72)⟩,⟨⟨(R u15 Z764 15),(R Z6182 u82 82),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7173 u82 82) u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3489,(R (R Z5003 u38 38) u96 96)⟩,⟨⟨Z1349,Z6698,Z1349,Z1349⟩,⟨Z2652,(R Z7478 u85 85),Z2652,Z2652⟩,Z3706,(R (R (R Z5492 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5775 u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1814,(R Z6858 u68 68),Z1814,Z1814⟩,Z3073,(R Z4174 u78 78)⟩,⟨⟨Z567,(R Z5982 u68 68),Z567,Z567⟩,⟨Z2238,(R Z6981 u70 70),Z2238,Z2238⟩,(R u63 Z3268 63),(R (R (R Z4839 u36 36) u72 72) u93 93)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z6227 u82 82) u118 118),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u49 Z2511 49),(R (R Z7201 u82 82) u85 85),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3559,(R (R Z5029 u42 42) u106 106)⟩,⟨⟨Z1400,(R (R Z6727 u68 68) u70 70),Z1400,Z1400⟩,⟨(R u49 Z2707 49),(R Z7650 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3794,(R Z5621 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5700 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1470 u30 30),(R (R Z6755 u68 68) u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2860,Z7843,Z2860,Z2860⟩,Z3858⟩,⟨⟨Z364,(R (R Z5811 u38 38) u120 120),Z364,Z364⟩,⟨Z1906,(R Z6889 u70 70),Z1906,Z1906⟩,Z3114,(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u15 Z630 15),(R (R Z6034 u70 70) u82 82),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z2292 u106 106),(R (R Z7036 u70 70) u118 118),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3342,(R (R (R Z4887 u42 42) u72 72) u106 106)⟩,⟨⟨Z1142,Z6434,Z1142,Z1142⟩,⟨(R u49 Z2545 49),(R Z7282 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3632,(R (R Z5116 u78 78) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5730 u96 96),Z88,Z88⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6788 u68 68) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2953 113),Z3885⟩,⟨⟨(R u65 Z452 65),(R (R Z5841 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z2024 u104 104),(R (R Z6913 u70 70) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3182,(R (R (R Z4661 u42 42) u106 106) u120 120)⟩,⟨⟨(R u79 Z745 79),(R Z6098 u70 70),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2351,(R (R Z7080 u85 85) u118 118),Z2351,Z2351⟩,Z3425,(R Z4981 u36 36)⟩,⟨⟨(R u90 Z1318 90),(R Z6622 u118 118),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2609 49),Z7359,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3668,(R (R Z5190 u78 78) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5759 u36 36) u38 38),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1785,(R Z6826 u68 68),Z1785,Z1785⟩,(R u63 Z3025 63),(R Z4042 u72 72)⟩,⟨⟨(R u15 Z531 15),Z5864,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2125,(R Z6961 u70 70),Z2125,Z2125⟩,(R u127 Z3252 127),(R (R (R Z4757 u72 72) u78 78) u96 96)⟩,⟨⟨(R u15 Z768 15),(R Z6198 u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7182 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3496,(R Z5010 u96 96)⟩,⟨⟨Z1356,Z6707,Z1356,Z1356⟩,⟨(R (R Z2672 u20 20) u36 36),Z7577,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3732,(R (R Z5599 u38 38) u96 96)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5783 u36 36) u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1847,(R Z6870 u68 68),Z1847,Z1847⟩,Z3085,(R Z4426 u96 96)⟩,⟨⟨Z580,(R Z5998 u68 68),Z580,Z580⟩,⟨Z2248,(R Z6997 u70 70),Z2248,Z2248⟩,(R u63 Z3273 63),(R (R Z4855 u72 72) u96 96)⟩,⟨⟨Z936,Z6242,Z936,Z936⟩,⟨(R u49 Z2521 49),(R Z7226 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3577,(R (R Z5037 u42 42) u106 106)⟩,⟨⟨(R (R Z1415 u20 20) u26 26),(R (R Z6731 u68 68) u82 82),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2743 113),Z7682,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3810,(R (R (R Z5635 u42 42) u106 106) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18952 ok18952)
