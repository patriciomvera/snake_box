import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s34251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 13288505414) (lf 57349)) (node (lf 2214797329) (lf 1117010368419266646) (lf 2214797329) (lf 2214797329)) (node (lf 127007486173319) (lf 8265060189303468556360) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960527) (lf 7305739392490930634764) (lf 7449960527) (lf 7449960527))) (node (node (lf 13490004103) (lf 3359103) (lf 13490004103) (lf 13490004103)) (node (lf 1351112876378849292) (lf 6420169582758764707864) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 12470512451469747699730) (lf 105012756643852) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 13556596756) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 1116999920173121560) (lf 13892968591) (lf 13892968591)) (node (lf 64324987297813) (lf 6641611578635998052380) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 129755190755396) (lf 794719) (lf 794719)) (node (lf 14093889000144529899614) (lf 93469628776486) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12416458905) (lf 1080962877555081268) (lf 12416458905) (lf 12416458905)) (node (lf 7010609527555859234970) (lf 8855256909476329340980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66528037642343) (lf 828737102790721544) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244315) (lf 8707908135768241799218) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 1135039060579942512) (lf 352291) (lf 352291)) (node (lf 127556839325832) (lf 9298239987019668127816) (lf 127556839325832) (lf 127556839325832)) (node (lf 13577380161132323242088) (lf 8707773006888699510796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 138549404860483) (lf 5033517067) (lf 5033517067)) (node (lf 16040452263) (lf 9297942723055982067736) (lf 16040452263) (lf 16040452263)) (node (lf 16711950551) (lf 778276) (lf 16711950551) (lf 16711950551)) (node (lf 16712016057) (lf 846770192460890148) (lf 16712016057) (lf 16712016057))) (node (node (lf 1204243) (lf 927848736091652124) (lf 1204243) (lf 1204243)) (node (lf 11437512781245968597014) (lf 8264961085922410414108) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 843877) (lf 15839256684) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 1062940778772856870) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 1135007172595253302) (lf 12550627475) (lf 12550627475)) (node (lf 499741) (lf 8855355988668131672116) (lf 499741) (lf 499741)) (node (lf 15638241481) (lf 891787498513547272) (lf 15638241481) (lf 15638241481)) (node (lf 3326245) (lf 8707755016679445807160) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 12282290311) (lf 8264843985735028801552) (lf 12282290311) (lf 12282290311)) (node (lf 8634058124478159274122) (lf 9150666047623862812768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896979) (lf 91264028819476) (lf 7986896979) (lf 7986896979))) (node (node (lf 1946263557) (lf 918841536031588368) (lf 1946263557) (lf 1946263557)) (node (lf 92487031319405306755432466) (lf 7379535382582227583000) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626072694859) (lf 12819185706) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 891813885987192868) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182728842672787832836) (lf 878301994572759086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 9150485866255372320796) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925283) (lf 74769206771720) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 8560136020396645777450) (lf 3187075) (lf 3187075))) (node (node (lf 10537361549) (lf 918844288233209928) (lf 10537361549) (lf 10537361549)) (node (lf 1564855) (lf 9298239976024551850036) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 9395404812) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 103361878196284) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 7527172381168909221904) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197523471) (lf 12818907144) (lf 61028197523471) (lf 61028197523471)) (node (lf 13724936101522781798452) (lf 12348489748) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1171471) (lf 878297595049787416) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 8855355973274968883224) (lf 31339638579221) (lf 31339638579221)) (node (lf 2072795) (lf 12819300408) (lf 2072795) (lf 2072795)) (node (lf 16980599021) (lf 1044943972181000228) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429642899) (lf 1135002774548742190) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 8264952088618760306734) (lf 16711622809) (lf 16711622809)) (node (lf 1892455) (lf 74774575611912) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 101167015591986) (lf 3408145) (lf 3408145))) (node (node (lf 1319063) (lf 1008918479804039244) (lf 1319063) (lf 1319063)) (node (lf 11953940561512800755778) (lf 9150593966940080570422) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 139104127639757) (lf 6936723446222775697420) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506497) (lf 13556596804) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 13556940874) (lf 155655)) (node (lf 6509830161) (lf 1080983768276009050) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 8265069196502723313736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 8707691942095406694412) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268844169) (lf 3506559) (lf 10268844169) (lf 10268844169)) (node (lf 1351139265865875468) (lf 7526974227183351070744) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 12618104422856248573974) (lf 1564692) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528440393833) (lf 950292) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10035172900632860393480) (lf 878297595318222876) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103366442524850) (lf 6862999529118679597084) (lf 103366442524850) (lf 103366442524850)) (node (lf 1843423) (lf 1044943978019749958) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 97867675353126) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 837769597188259894) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 8264979113515059462196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205487820872) (lf 103363220307976) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490077) (lf 103366441533496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 6641512492847125954576) (lf 1466531) (lf 1466531)) (node (lf 58829979623499) (lf 9150593979034708475980) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200723048) (lf 9396191244) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624254603) (lf 878287698908119056) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 7600869289869380583448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711868569) (lf 129755190755364) (lf 16711868569) (lf 16711868569)) (node (lf 8389615723) (lf 93463991631908) (lf 8389615723) (lf 8389615723))) (node (node (lf 3422740499) (lf 1008892084880695324) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 7527109337371195686940) (lf 135802102669463) (lf 135802102669463)) (node (lf 106994141370981130044981282) (lf 1826932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056889) (lf 127554489745446) (lf 1056889) (lf 1056889))) (node (node (lf 8043618171440365453450) (lf 927843788759089210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107765) (lf 9150512901047276126260) (lf 8389107765) (lf 8389107765)) (node (lf 9150666052579048063176) (lf 9127477256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 12348702776) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 1515687) (lf 7379481334988652527632) (lf 1515687) (lf 1515687)) (node (lf 59928551710733) (lf 105012756471820) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 891806189405683732) (lf 7718199347) (lf 7718199347))) (node (node (lf 112709673787531) (lf 963877532305375248) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816485367955) (lf 7527172385566955733016) (lf 102816485367955) (lf 102816485367955)) (node (lf 12765570287405265141786) (lf 105014769909802) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16846119099) (lf 1062950674377408548) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931263069331460) (lf 918829992434565166) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825639449) (lf 8855355975473992138780) (lf 3825639449) (lf 3825639449)) (node (lf 7315726437) (lf 1062924286098046984) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 11409063978) (lf 3260675) (lf 3260675))) (node (node (lf 12684894365) (lf 981894683016511560) (lf 12684894365) (lf 12684894365)) (node (lf 1441222253529727008) (lf 7896107283534492270646) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1941613) (lf 765688905285795852) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 111063291478076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3408249) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944578863022218) (lf 9150485859658302554128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12322920488879339913230) (lf 1062954524547579912) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147495) (lf 1044938474622779412) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301739535) (lf 837759151089598488) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 9150512885654113337368) (lf 64325524299827) (lf 64325524299827)) (node (lf 16980336797) (lf 1062954527768805432) (lf 16980336797) (lf 16980336797)) (node (lf 141304224653501) (lf 671780) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 7896026202252887867526) (lf 878304193998700596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67623924883483) (lf 7527172397661583638574) (lf 67623924883483) (lf 67623924883483)) (node (lf 6912794663) (lf 8707610875103090622472) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 8707709977384637136946) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 1135019269370642508) (lf 1269903) (lf 1269903)) (node (lf 11953940561512599404548) (lf 9298276005921082507318) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 139104127590605) (lf 6567806579146423091212) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195205) (lf 15838576708) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 129757942218856) (lf 1106053)) (node (lf 15100813469) (lf 1135026965952036954) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 9298122893429356281928) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 8707709956493916209164) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 107212852977692) (lf 1138699) (lf 1138699)) (node (lf 1360112928808026126) (lf 9297861658262689251352) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16577650839) (lf 105014769303588) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515448) (lf 801731996492808228) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1224996691971768328) (lf 878301993364799516) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1499191) (lf 8043591149838238384156) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 1044946177043005514) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 8707691956389057855526) (lf 2023663) (lf 2023663))) (node (node (lf 3959644171) (lf 927848737836482614) (lf 3959644171) (lf 3959644171)) (node (lf 4094124061) (lf 7600959377255090946100) (lf 4094124061) (lf 4094124061)) (node (lf 13282196226605860044872) (lf 891787497708224520) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440927) (lf 909828284765208632) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 8043465042451602014224) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416455883) (lf 8855419053356566134862) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194345) (lf 97859890610196) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624369291) (lf 878300893047848976) (lf 13624369291) (lf 13624369291)) (node (lf 1974417) (lf 9297969744653746339864) (lf 1974417) (lf 1974417)) (node (lf 2040009) (lf 860285396771553322) (lf 2040009) (lf 2040009)) (node (lf 8255332411) (lf 97861098684452) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 9150422815860589019164) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876163) (lf 127556167565416) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 6789203553321033809962) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537319477269) (lf 981891933633462330) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021021) (lf 9298122882434240004148) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 1044909887320637448) (lf 7315742763) (lf 7315742763)) (node (lf 3375405) (lf 1044936275599704120) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 4765048839) (lf 4765048839)) (node (lf 1515657) (lf 7600869285471334072336) (lf 1515657) (lf 1515657)) (node (lf 1495254455082893324) (lf 860264503768612872) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 137455464243378) (lf 97861098684436) (lf 137455464243378) (lf 137455464243378))) (node (node (lf 112710479126669) (lf 1008913528579162128) (lf 112710479126669) (lf 112710479126669)) (node (lf 6863008549520194945170) (lf 8265042148516679974936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698504347) (lf 891817741525762098) (lf 14698504347) (lf 14698504347)) (node (lf 70926889558125) (lf 1062952873400696868) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691192343) (lf 963877534318641198) (lf 3691192343) (lf 3691192343)) (node (lf 12416639157) (lf 8265105201110486532124) (lf 12416639157) (lf 12416639157)) (node (lf 7852630117) (lf 801715503818375176) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 8560181056392919564330) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 1080973874818842696) (lf 270351) (lf 270351)) (node (lf 565315) (lf 9298059833138968330294) (lf 565315) (lf 565315)) (node (lf 7584194661) (lf 891789696731217932) (lf 7584194661) (lf 7584194661)) (node (lf 3440955) (lf 12617416764) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315218469) (lf 8043708236831480463376) (lf 7315218469) (lf 7315218469)) (node (lf 999912930287337614) (lf 765688908842614796) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986667575) (lf 5503483924) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 918841536568459288) (lf 5301985295) (lf 5301985295)) (node (lf 33538930286629) (lf 8265123213309972791320) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980385997) (lf 1044940129527726140) (lf 16980385997) (lf 16980385997)) (node (lf 1056891) (lf 129749620506660) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 927848737702264884) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 9298059828740921819182) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257831) (lf 7305676339897124077576) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 97862038356018) (lf 3227925) (lf 3227925))) (node (node (lf 1564823) (lf 1008919579315667022) (lf 1564823) (lf 1564823)) (node (lf 43435608825863) (lf 9150485882748046737466) (lf 43435608825863) (lf 43435608825863)) (node (lf 1135039063399416012) (lf 7305676342096147333132) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342661) (lf 1062977062656868420) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 1008894837687255184) (lf 1135030262339436640) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1477237857281687560) (lf 8855446071655795523656) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 8855513644349823500462) (lf 1062926485121695756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033271307) (lf 112163272884259) (lf 5033271307) (lf 5033271307)) (node (lf 11745452199) (lf 7527055291976643887128) (lf 11745452199) (lf 11745452199)) (node (lf 1761481) (lf 12818350116) (lf 1761481) (lf 1761481)) (node (lf 16712130793) (lf 1044926379994693668) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731940489) (lf 900827138327379996) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508519) (lf 9297969746852769595420) (lf 65424767508519) (lf 65424767508519)) (node (lf 1585337444088922144) (lf 778322) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445859000902036996286) (lf 8707709970787567370278) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1008913531129298998) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 9150485879449511854132) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712016103) (lf 1044909887320522760) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 1062950674377506872) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9297843639466133225488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478226456770) (lf 8265123247394833252438) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1153054011731837160) (lf 127550328438804) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140957189) (lf 878304191582781456) (lf 1140957189) (lf 1140957189)) (node (lf 32439284424723) (lf 8264961083723387158552) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711950489) (lf 860290894329774122) (lf 16711950489) (lf 16711950489)) (node (lf 16980599027) (lf 1062947375842476068) (lf 16980599027) (lf 16980599027))) (node (node (lf 29138736029715) (lf 1134996726765027356) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651826838) (lf 7896107269240841109532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892547) (lf 6272523563778688778248) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 101166478721066) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478020867438799962132) (lf 1080971125435793466) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1135011022429913244) (lf 8855446060660679245876) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906726091) (lf 747674506507747340) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 891816085010546748) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3424627) (lf 13355786375) (lf 13355786375)) (node (lf 1400875) (lf 9297969740255699828752) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 860290892048072712) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724936103172250681444) (lf 1062947375842476052) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 918813498284261508) (lf 1135014318145765392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 7600977376260437671960) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101288653) (lf 105015306780722) (lf 15101288653) (lf 15101288653)) (node (lf 14020102025499227619388) (lf 127550328700964) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10268893319) (lf 1008913530592428078) (lf 10268893319) (lf 10268893319)) (node (lf 16711622839) (lf 9298167905236374257692) (lf 16711622839) (lf 16711622839)) (node (lf 7852564517) (lf 9127100424) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 129753781469226) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 1135017065582231619) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 9150512902146787754038) (lf 1630403) (lf 1630403)) (node (lf 8389501005) (lf 1062926485121433612) (lf 8389501005) (lf 8389501005)) (node (lf 3375425) (lf 909835981346619460) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143287027277830) (lf 3391869) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4093943821) (lf 9150593946049359642640) (lf 4093943821) (lf 4093943821)) (node (lf 63228026216531) (lf 9396019212) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 909835981346619412) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 981891931351760920) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 9298167903037351002136) (lf 64325255864341) (lf 64325255864341)) (node (lf 1679517) (lf 1564740) (lf 1679517) (lf 1679517)) (node (lf 1007735) (lf 6567806593440074252326) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598984) (lf 1008905279020367907) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 6863008549512073887796) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781927) (lf 801715505026449416) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 108863597101106) (lf 3375385) (lf 3375385))) (node (node (lf 2214830105) (lf 1135020368882270286) (lf 2214830105) (lf 2214830105)) (node (lf 118211393167559) (lf 8855446063959214129210) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211051) (lf 97865930522636) (lf 7584211051) (lf 7584211051)) (node (lf 3293511) (lf 909835984165224518) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 8707908146763358076998) (lf 155653)) (node (lf 270361) (lf 1135024766928781398) (lf 270361) (lf 270361)) (node (lf 127008023044231) (lf 8855355999663247949896) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960495) (lf 7453313345080875483148) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (node (lf 1351139265865924644) (lf 6641530511643681980440) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 12470512453668770955282) (lf 12818087956) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 671764) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 1134996726496591896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447603) (lf 7379481341585722294300) (lf 103916265447603) (lf 103916265447603)) (node (lf 778331) (lf 12818743364) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 8707628905994274553894) (lf 2105595) (lf 2105595))) (node (node (lf 12416393353) (lf 1080971125033140276) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029098) (lf 9150404814656219037748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66527500755017) (lf 101164197019656) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375389) (lf 1044932977870307378) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 1135043456478969976) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 9298276015816687157320) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 9395912716) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9597722763) (lf 734170311808974864) (lf 9597722763) (lf 9597722763)) (node (lf 16040452239) (lf 6715425574329711493144) (lf 16040452239) (lf 16040452239)) (node (lf 15101255833) (lf 1826852) (lf 15101255833) (lf 15101255833)) (node (lf 1153058410315186360) (lf 93463052107812) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812111379) (lf 963877533110681628) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 8855256896282189807644) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 15838576735) (lf 942181) (lf 942181)) (node (lf 1056893) (lf 108862791794726) (lf 1056893) (lf 1056893))) (node (node (lf 12550627467) (lf 1135014320695902262) (lf 12550627467) (lf 12550627467)) (node (lf 1024061) (lf 9150503893848021368884) (lf 1024061) (lf 1024061)) (node (lf 16712081641) (lf 8707754990291166740488) (lf 16712081641) (lf 16712081641)) (node (lf 3162407) (lf 891813889074315320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 9150287701274697891856) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 9298240000213807661152) (lf 1679437) (lf 1679437)) (node (lf 7986896947) (lf 11140382740) (lf 7986896947) (lf 7986896947))) (node (node (lf 5167620109) (lf 927831143100301328) (lf 5167620109) (lf 5167620109)) (node (lf 102816619602099) (lf 7527109335172172431384) (lf 102816619602099) (lf 102816619602099)) (node (lf 67626072694811) (lf 11409285162) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315707) (lf 12348489764) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182836931263069331474) (lf 837765199141748782) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3825655833) (lf 9298059818845317169180) (lf 3825655833) (lf 3825655833)) (node (lf 1990851) (lf 801715503818244104) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 8707709972986590625834) (lf 3195139) (lf 3195139))) (node (node (lf 12684861595) (lf 927851487487967304) (lf 12684861595) (lf 12684861595)) (node (lf 1564847) (lf 9298276004821570879540) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 1044912086343385100) (lf 16846250155) (lf 16846250155)) (node (lf 3309875) (lf 108864268189756) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 7600959357463881646096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339946054) (lf 9127583752) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724936103172250566708) (lf 1062950674377408532) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1140973579) (lf 878300893584719896) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864371) (lf 9150503878454858579992) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794205) (lf 12348809272) (lf 1794205) (lf 1794205)) (node (lf 139105067180221) (lf 1062958370958917668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 12282159239) (lf 12282159239)) (node (lf 1116994424628740248) (lf 9150395804158429397038) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7449944167) (lf 747672309497905160) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 8707691962986127622194) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 1080976073842098252) (lf 1319055) (lf 1319055)) (node (lf 11953832472922519257092) (lf 9298167919530025418806) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 139104396091621) (lf 747674508521160716) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522881) (lf 1062960569982206020) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 8707908148962381332554) (lf 155659)) (node (lf 794657) (lf 1080983770423492698) (lf 794657) (lf 794657)) (node (lf 8486466154191170060422) (lf 9150512912042392404040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 846753700323491852) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490069641) (lf 3539327) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 103367511432038389123694614) (lf 778260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528306077753) (lf 1062977062656868372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224988445433233416) (lf 810737553593761820) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12349513906) (lf 7379508363183486566428) (lf 12349513906) (lf 12349513906)) (node (lf 1827035) (lf 1062958376529264710) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 6936804525309719674918) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 878304194132918326) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 9150422829054728552500) (lf 1548349) (lf 1548349)) (node (lf 13282196226605860044900) (lf 8560136001704948105224) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 8707709980683172020280) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778429477) (lf 6715299469142098378768) (lf 6778429477) (lf 6778429477)) (node (lf 99739700883462732043010058) (lf 9298167931624653324364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200706664) (lf 8707908114877520871436) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476787339) (lf 783715955024183312) (lf 11476787339) (lf 11476787339)) (node (lf 1433745) (lf 8264952076524132401176) (lf 1433745) (lf 1433745)) (node (lf 1843401) (lf 12818743332) (lf 1843401) (lf 1843401)) (node (lf 8389615707) (lf 1044928579017981988) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570256915) (lf 1008895937198424092) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 7600896313666168111132) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 127556167467090) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 129753513033766) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 927848738104918074) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 9298086853637220974644) (lf 8389107741) (lf 8389107741)) (node (lf 1925227) (lf 127552476479496) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 127555697705016) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 1368201) (lf 6715425569931664982032) (lf 1368201) (lf 1368201)) (node (lf 59928551661581) (lf 12818571300) (lf 59928551661581) (lf 59928551661581)) (node (lf 111830139851395719213236274) (lf 11408850964) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 112710479093899) (lf 981874338628845584) (lf 112710479093899) (lf 112710479093899)) (node (lf 133603213615283) (lf 7600959361861928157208) (lf 133603213615283) (lf 133603213615283)) (node (lf 12765696389844703002650) (lf 860288695843356722) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9298289549712696230074) (lf 103358656905252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 918841538044854318) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 9150503880653881835548) (lf 8120639541) (lf 8120639541)) (node (lf 7852597349) (lf 74774575480840) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1044928579018194986) (lf 3285391) (lf 3285391))) (node (node (lf 12684861581) (lf 1008916280780783688) (lf 12684861581) (lf 12684861581)) (node (lf 175930450870304) (lf 8265042165009354391606) (lf 175930450870304) (lf 175930450870304)) (node (lf 7584194667) (lf 828739301008506892) (lf 7584194667) (lf 7584194667)) (node (lf 3506487) (lf 8707773033276978577468) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133852209159) (lf 3424633) (lf 40133852209159) (lf 40133852209159)) (node (lf 8633913991695749628042) (lf 9298059812248247402512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 105012488208392) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 1062952873400696852) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154239499) (lf 878304192119652376) (lf 3154239499) (lf 3154239499)) (node (lf 29140480991253) (lf 9298086838244058185752) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843405) (lf 105015709433912) (lf 1843405) (lf 1843405)) (node (lf 17249050813) (lf 15570108452) (lf 17249050813) (lf 17249050813))) (node (node (lf 1253401) (lf 900827139937992756) (lf 1253401) (lf 1253401)) (node (lf 11584825526706189451290) (lf 8265042160611307880494) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16040927463) (lf 747672312719130632) (lf 16040927463) (lf 16040927463)) (node (lf 3522835) (lf 846774594265645106) (lf 3522835) (lf 3522835))) (node (node (lf 1564827) (lf 963883583041880142) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 8043681238323460374586) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167116) (lf 6789167508031340363788) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227973) (lf 950340) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 15570206824) (lf 1138821)) (node (lf 10805780625) (lf 1080987066810892384) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 8265123239698251857992) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 846753703544717324) (lf 16040911055) (lf 16040911055))) (node (node (lf 1006739467) (lf 107214463729699) (lf 1006739467) (lf 1006739467)) (node (lf 1360147563759878182) (lf 6641611576436974796824) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 135804116066455) (lf 105015306240036) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164280) (lf 846767993437601828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9731956877) (lf 837759151358033948) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796967) (lf 8264952078723155656732) (lf 31339772796967) (lf 31339772796967)) (node (lf 193522637217886) (lf 1062960575552520266) (lf 193522637217886) (lf 193522637217886)) (node (lf 2023615) (lf 846767993974652966) (lf 2023615) (lf 2023615))) (node (node (lf 6107127819) (lf 963877534855512118) (lf 6107127819) (lf 6107127819)) (node (lf 8389107771) (lf 8043681235024925491252) (lf 8389107771) (lf 8389107771)) (node (lf 13282196226605860028488) (lf 909801896486141960) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473695) (lf 12348588088) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137479) (lf 8264825971336519286800) (lf 56628540137479) (lf 56628540137479)) (node (lf 129206509478091) (lf 8855446074954330406990) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177961) (lf 4563697684) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624500363) (lf 819744752043212816) (lf 13624500363) (lf 13624500363)) (node (lf 16107552912) (lf 7379517368183718068248) (lf 16107552912) (lf 16107552912)) (node (lf 1646745) (lf 801734198536060970) (lf 1646745) (lf 1646745)) (node (lf 8255266907) (lf 891810587452260388) (lf 8255266907) (lf 8255266907))) (node (node (lf 12013756563) (lf 1080971123422527516) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 9297996768450533867548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876131) (lf 129755190820972) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 6936777505910978658346) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537050976269) (lf 1008908582051905594) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971869) (lf 8265123228703135580212) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181262891) (lf 8707908112678497615880) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 1062950674377621560) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 1908921) (lf 8264952072126085890064) (lf 1908921) (lf 1908921)) (node (lf 1495254455082844172) (lf 105012487553032) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 68727597867123) (lf 891810587452260372) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112710479093893) (lf 1080971122617221136) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929061901273753084066) (lf 8855337958876459368472) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16846119067) (lf 12819251250) (lf 16846119067) (lf 16846119067)) (node (lf 68727329366077) (lf 103361878130724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 981880387217866798) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974297) (lf 9150566931048665137180) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315693637) (lf 846751500763168776) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8707755008982864412714) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 1117002671837872200) (lf 778273) (lf 778273)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 68727060930637) (lf 9395535884) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473723) (lf 8707908141265799938108) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4093992973) (lf 8265069165716397735952) (lf 4093992973) (lf 4093992973)) (node (lf 1071978770998050958) (lf 860290892316508172) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130803) (lf 127550328700948) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 927848735823216664) (lf 9731956875) (lf 9731956875)) (node (lf 64325524332597) (lf 8855419023669752184856) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101173917) (lf 1062954528037240892) (lf 15101173917) (lf 15101173917)) (node (lf 1056887) (lf 1062977062656868388) (lf 1056887) (lf 1056887))) (node (node (lf 31338296188937) (lf 963877534721294388) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399648923) (lf 8265060175009817395246) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911047) (lf 93467615510536) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 1044932977064706098) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 1080977173353726030) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 9298059835337991585850) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135037413930598604) (lf 93467883945996) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162439) (lf 127551134302276) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 9150593976835685220424) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 108861046964236) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 117660831105059) (lf 2885804043) (lf 2885804043)) (node (lf 11745452175) (lf 8264925054926368129048) (lf 11745452175) (lf 11745452175)) (node (lf 2040023) (lf 108864469516324) (lf 2040023) (lf 2040023)) (node (lf 16712130745) (lf 1062940778772611108) (lf 16712130745) (lf 16712130745))) (node (node (lf 10805715085) (lf 918823944650850332) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 7379517370382741323804) (lf 30239992635415) (lf 30239992635415)) (node (lf 2105569) (lf 1826898) (lf 2105569) (lf 2105569)) (node (lf 2105473) (lf 846767997195878438) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 1080971125167358006) (lf 10537361547) (lf 10537361547)) (node (lf 499765) (lf 9298059832039456702516) (lf 499765) (lf 499765)) (node (lf 15638257865) (lf 1062924286098440200) (lf 15638257865) (lf 15638257865)) (node (lf 3195173) (lf 108863999754296) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 6641530507245635469328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8043708269824413548682) (lf 9298167937122211463254) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 129749620129812) (lf 1990771) (lf 1990771))) (node (node (lf 1946296333) (lf 900799095143686160) (lf 1946296333) (lf 1946296333)) (node (lf 63225878437907) (lf 8855256894083166552088) (lf 63225878437907) (lf 63225878437907)) (node (lf 16711753881) (lf 846770194809847850) (lf 16711753881) (lf 16711753881)) (node (lf 16980599019) (lf 97864319909924) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496389) (lf 1135014318951071772) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 8043681221830785957916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 630578719186059272) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 8707691958588081111082) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478020867438799962124) (lf 1116994973108994106) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138551150198940) (lf 9150593965840568942644) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906726059) (lf 765688905285664780) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 12617023548) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 3959808043) (lf 7379517363785671557136) (lf 3959808043) (lf 3959808043)) (node (lf 15906480269) (lf 105012487815176) (lf 15906480269) (lf 15906480269)) (node (lf 112434676557187077582389300) (lf 97864319909908) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 918820095555379338) (lf 734172511369134104) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482805) (lf 7896125281440327368728) (lf 1482805) (lf 1482805)) (node (lf 16980386011) (lf 860290895269298232) (lf 16980386011) (lf 16980386011)) (node (lf 14020102025499227553852) (lf 129749620391972) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12282175639) (lf 1080959579020197934) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 9150666010240467468316) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778560549) (lf 74772293910536) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 11409457194) (lf 3326217) (lf 3326217))) (node (node (lf 778255) (lf 1135017070347386952) (lf 778255) (lf 778255)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630988) (lf 76973598867468) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3408193) (lf 13288128580) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143287027277828) (lf 3416479) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7315365925) (lf 9298167898639304491024) (lf 7315365925) (lf 7315365925)) (node (lf 50033618214931) (lf 105012756365324) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 13288128532) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 1008913529116033048) (lf 13892706443) (lf 13892706443)) (node (lf 33538661720085) (lf 9150666008041444212760) (lf 33538661720085) (lf 33538661720085)) (node (lf 2072733) (lf 778308) (lf 2072733) (lf 2072733)) (node (lf 1007727) (lf 6789167522324991524902) (lf 1007727) (lf 1007727))) (node (node (lf 10268893321) (lf 1008905283517022260) (lf 10268893321) (lf 10268893321)) (node (lf 138001394393243) (lf 7379517383576880857140) (lf 138001394393243) (lf 138001394393243)) (node (lf 15503777959) (lf 97865662087176) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 891810590539431986) (lf 3424537) (lf 3424537))) (node (node (lf 2214830097) (lf 981902379597906006) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 9298167921729048674362) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211047) (lf 8560090967907697573900) (lf 7584211047) (lf 7584211047)) (node (lf 3342663) (lf 13288226886) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 127556905664586) (lf 286725)) (node (lf 6509830169) (lf 1008926174237950042) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 9150503904843137646664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 101164465455116) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268778629) (lf 3408255) (lf 10268778629) (lf 10268778629)) (node (lf 1351139264657915916) (lf 6715317487938654404632) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1761367) (lf 105015306240020) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 15570108436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187857) (lf 1135014318682636312) (lf 1187857) (lf 1187857)) (node (lf 103366442524850) (lf 7527055294175667142684) (lf 103366442524850) (lf 103366442524850)) (node (lf 778327) (lf 909835989198389318) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 6936777503711955402790) (lf 2105591) (lf 2105591))) (node (node (lf 828750302635278472) (lf 1135006073083625524) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029082) (lf 9297978767246163886132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642341) (lf 846751501300236296) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 846777889579302968) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 8265123241897275113548) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662171752) (lf 127552744914956) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403029131) (lf 878285499884830736) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 7379508360984463310872) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711868617) (lf 12818464804) (lf 16711868617) (lf 16711868617)) (node (lf 2056315) (lf 891806189405683748) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 981874339434151964) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 9150404801462079504412) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 1564788) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 111061815083046) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 900827140340645946) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 9298077846437966217268) (lf 8389107741) (lf 8389107741)) (node (lf 16175145161) (lf 891787500795248648) (lf 16175145161) (lf 16175145161)) (node (lf 3211559) (lf 111063023042616) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9396355205) (lf 3309929) (lf 9396355205) (lf 9396355205)) (node (lf 127005875364007) (lf 9297861653864642740240) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710789) (lf 9298276029010826690656) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332435) (lf 1062940778772611092) (lf 8255332435) (lf 8255332435))) (node (node (lf 81000833945388945089052676) (lf 927848735286345744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617462112403) (lf 8855274908481676066840) (lf 100617462112403) (lf 100617462112403)) (node (lf 67626072629275) (lf 1044940128319766570) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250203) (lf 101160573141028) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836929063844724740) (lf 878304193596047406) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8120639543) (lf 7896125283639350624284) (lf 8120639543) (lf 8120639543)) (node (lf 8929278100447367282850) (lf 9126969352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 846770196219133994) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638221) (lf 963880284506996808) (lf 103914654638221) (lf 103914654638221)) (node (lf 175925887434784) (lf 8043618185729653817398) (lf 175925887434784) (lf 175925887434784)) (node (lf 15772246187) (lf 1062926485121302540) (lf 15772246187) (lf 15772246187)) (node (lf 3326259) (lf 8560181066288524214332) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422562) (lf 8265042144118633463824) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322848423038629232654) (lf 105012487929864) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2023543) (lf 103358656905236) (lf 2023543) (lf 2023543))) (node (node (lf 1140973575) (lf 819744752580083736) (lf 1140973575) (lf 1140973575)) (node (lf 33538661834789) (lf 9298077831044803428376) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980336845) (lf 105015709155384) (lf 16980336845) (lf 16980336845)) (node (lf 16980598973) (lf 108859436351524) (lf 16980598973) (lf 16980598973))) (node (node (lf 14429642887) (lf 878301994975412276) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 9297969756748374245422) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 91268592222216) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 103366038880306) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 1117004870861127756) (lf 1564833) (lf 1564833)) (node (lf 97926681079912863791333380) (lf 9150666024534118629430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057823949) (lf 91268860657676) (lf 132507057823949) (lf 132507057823949)) (node (lf 3547567) (lf 671812) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 15570108498) (lf 286739)) (node (lf 10805813401) (lf 1117012567442522202) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 9298086864632337252424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 103363488743436) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490135177) (lf 107212047671312) (lf 13490135177) (lf 13490135177)) (node (lf 25841409253391) (lf 8855139800492854706200) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650887) (lf 1826836) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515496) (lf 127551134302228) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224996691971784716) (lf 878300893853155356) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12617949362) (lf 7527082315773431414812) (lf 12617949362) (lf 12617949362)) (node (lf 1827031) (lf 108864469893190) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 828753595465138214) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 900827140072210486) (lf 3959644179) (lf 3959644179)) (node (lf 4094124085) (lf 9297996781644673400884) (lf 4094124085) (lf 4094124085)) (node (lf 13282160193960349040712) (lf 8707709954294892953608) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359007) (lf 846777892800528440) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 10773348927598900822020) (lf 7379382255796850196496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 9150666036628746534988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107241) (lf 91262015537172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624270987) (lf 878297594512916496) (lf 13624270987) (lf 13624270987)) (node (lf 1974447) (lf 8855247886883911794712) (lf 1974447) (lf 1974447)) (node (lf 2040033) (lf 765703202493775910) (lf 2040033) (lf 2040033)) (node (lf 8389615675) (lf 93466273333284) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 1008892084880957468) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 8264979100320919928860) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 12818743378) (lf 1925349) (lf 1925349)) (node (lf 1056881) (lf 11141021734) (lf 1056881) (lf 1056881))) (node (node (lf 15944730714125) (lf 963877535123947578) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665309) (lf 8265105214304626065460) (lf 103916399665309) (lf 103916399665309)) (node (lf 7449976939) (lf 129751499767816) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 129754720993336) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 1908903) (lf 7379508356586416799760) (lf 1908903) (lf 1908903)) (node (lf 1495254455082893380) (lf 127556167467103) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16577880243) (lf 1044928579017981972) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 981891930814890000) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 7896107267041817853976) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696389844702937114) (lf 860290894866645042) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072701) (lf 12616957988) (lf 2072701) (lf 2072701))) (node (node (lf 1677910035) (lf 927837191689322542) (lf 1677910035) (lf 1677910035)) (node (lf 66524279119897) (lf 9298077833243826683932) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047258181) (lf 747672307484622856) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1062942977796112426) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413228684) (lf 1080973869248479267) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175930450837536) (lf 8855337975369133785142) (lf 175930450837536) (lf 175930450837536)) (node (lf 68726792478797) (lf 846753699786424332) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359035) (lf 127555966140476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (node (lf 4093992997) (lf 8265060158517142978576) (lf 4093992997) (lf 4093992997)) (node (lf 113813078204559) (lf 105012755857420) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 103361878130708) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723147) (lf 900827138058944536) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412517) (lf 8265105198911463276568) (lf 64324987412517) (lf 64324987412517)) (node (lf 2072801) (lf 105015977476156) (lf 2072801) (lf 2072801)) (node (lf 16980484285) (lf 15838576676) (lf 16980484285) (lf 16980484285))) (node (node (lf 13745439023113) (lf 918833290969448500) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104750433446281242) (lf 8855337970971087274030) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16577798375) (lf 6936741458422261956616) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 909824986230325298) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 981897981551394894) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 8265042167208377647162) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135039063399416036) (lf 6936741460621285212172) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260741) (lf 129749620506692) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 15838642284) (lf 1204357)) (node (lf 15100813465) (lf 1080987068958376032) (lf 15100813465) (lf 15100813465)) (node (lf 57729259986953) (lf 8855419050058031251528) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911023) (lf 9395798028) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812045835) (lf 107214597963811) (lf 1812045835) (lf 1812045835)) (node (lf 1360147563759878158) (lf 6715398552731947221016) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1108007568553853078) (lf 105015708942372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259417144) (lf 891803990382395428) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731956873) (lf 878304192388087836) (lf 9731956873) (lf 9731956873)) (node (lf 31339772796951) (lf 8855247889082935050268) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585337444088922144) (lf 111063493148746) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958111) (lf 7305757421183091310630) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 981884785264377910) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 8265042163909842763828) (lf 4094124085) (lf 4094124085)) (node (lf 136905372803303) (lf 9127362568) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 101160573239352) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8855121781696298680336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813212455051) (lf 9150666037728258162766) (lf 113813212455051) (lf 113813212455051)) (node (lf 17248952557) (lf 108856349065236) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 878301992559493136) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7527091320773662916632) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 860288695306485802) (lf 2039961) (lf 2039961)) (node (lf 8255266875) (lf 11945787428) (lf 8255266875) (lf 8255266875))) (node (node (lf 97866870866067) (lf 1116982328255512604) (lf 97866870866067) (lf 97866870866067)) (node (lf 9076653869361651925158) (lf 7527172387765978988572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 630578715964833800) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 6936804527508742930474) (lf 17249050849) (lf 17249050849))) (node (node (lf 85835946946058649289785356) (lf 1008913531397734458) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916332548252) (lf 9150566944242804670516) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040960235) (lf 1044909888126124040) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 1044936276405190712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 10134560903) (lf 10134560903)) (node (lf 1908873) (lf 8855247882485865283600) (lf 1908873) (lf 1908873)) (node (lf 15906480331) (lf 860280996443275272) (lf 15906480331) (lf 15906480331)) (node (lf 68727597867109) (lf 11945787412) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 702640716170477700) (lf 1116999919636250640) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929043885775664726162) (lf 9150485864056349065240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126021967331803290) (lf 1044940128856637490) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020102025499227619436) (lf 108856349327396) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838921751) (lf 981891932828155950) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 8855446047466539712540) (lf 136901614297269) (lf 136901614297269)) (node (lf 7315693605) (lf 74771354386440) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 111062083518506) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 1135017065582231587) (lf 221207) (lf 221207)) (node (lf 614467) (lf 9150503894947532996662) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 76971317166092) (lf 8389533805) (lf 8389533805)) (node (lf 3506491) (lf 1044938475428446268) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315365931) (lf 9150512881256066826256) (lf 7315365931) (lf 7315365931)) (node (lf 1071978770998018190) (lf 105012756250636) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130791) (lf 129749620391956) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 963859940656201752) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 8855446045267516456984) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980385949) (lf 105015977869372) (lf 16980385949) (lf 16980385949)) (node (lf 1056879) (lf 127551134302244) (lf 1056879) (lf 1056879))) (node (node (lf 10330320810210796666888) (lf 981883685752750132) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001394393267) (lf 8855446057362144362542) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911015) (lf 8560054936911655288840) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 1062947375842623538) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627507527822) (lf 1117005970372755534) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217785703672605851654) (lf 8265060181606887161914) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399366860) (lf 8560054939110678544396) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3211591) (lf 111063962566726) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 1117024662070427760) (lf 303139) (lf 303139)) (node (lf 13490512009) (lf 9298167929425630068808) (lf 13490512009) (lf 13490512009)) (node (lf 62129856946281) (lf 8707754992490189996044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033287691) (lf 119859854393379) (lf 5033287691) (lf 5033287691)) (node (lf 16040452267) (lf 8855220865286147522584) (lf 16040452267) (lf 16040452267)) (node (lf 1761433) (lf 111063492804644) (lf 1761433) (lf 1761433)) (node (lf 17249018089) (lf 91267250044964) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805715081) (lf 918841536836894748) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 7527091322972686172188) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843361) (lf 15570821224) (lf 1843361) (lf 1843361)) (node (lf 8658067577) (lf 909818389160558630) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 1116992774085738550) (lf 12550643867) (lf 12550643867)) (node (lf 4094074909) (lf 7600977391653600460852) (lf 4094074909) (lf 4094074909)) (node (lf 16175145189) (lf 74774575874056) (lf 16175145189) (lf 16175145189)) (node (lf 3260709) (lf 891813886792613944) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 7379400270195359711248) (lf 12282355879) (lf 12282355879)) (node (lf 8634004080183119200394) (lf 8855446081551400173658) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679251) (lf 7784923156) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 900827137522073616) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031319406406334308386) (lf 9150404799263056248856) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1117015867253129368) (lf 105014769516586) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599003) (lf 846777889042399268) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004497941) (lf 810743601377476654) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 8265042150715703230492) (lf 1515577) (lf 1515577)) (node (lf 1990891) (lf 76974940848136) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281824) (lf 846770192997908522) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 10478020867438799912972) (lf 1116999922454822970) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 138551150149788) (lf 9298167918430513791028) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040943819) (lf 846753699786293260) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 1044938474622844988) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 9150404794865009737744) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129756131049612) (lf 891817738707189768) (lf 129756131049612) (lf 129756131049612)) (node (lf 13724936103172250681396) (lf 101159633616916) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 918820095354028164) (lf 878287699444989976) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538930286643) (lf 8043699234030272217112) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101288605) (lf 105015709040696) (lf 15101288605) (lf 15101288605)) (node (lf 14020088513050675347516) (lf 7785185316) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429659287) (lf 1080971124630487086) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 6862999539014284247086) (lf 12416622745) (lf 12416622745)) (node (lf 15906709733) (lf 1044909887320260616) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 8707908131370195288106) (lf 3244301) (lf 3244301))) (node (node (lf 10551960966120767406094) (lf 927853686511222860) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 55530505183301) (lf 8855401025763917086774) (lf 55530505183301) (lf 55530505183301)) (node (lf 139104396091627) (lf 6272640659568023879692) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 108857154650180) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907719) (lf 3506557) (lf 9731907719) (lf 9731907719)) (node (lf 7315169293) (lf 9150666003643397701648) (lf 7315169293) (lf 7315169293)) (node (lf 63228026183699) (lf 1044940126306500620) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 108857154650132) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 1080971123154092056) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299813) (lf 9298239960631389061144) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980222109) (lf 1826884) (lf 16980222109) (lf 16980222109)) (node (lf 974959) (lf 6936741474914936373286) (lf 974959) (lf 974959))) (node (node (lf 12416393367) (lf 1008905279020490804) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 7527091336166825705524) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266164902) (lf 801715508247674888) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 127555295051826) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 1008923977362178134) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 7600977402648716738632) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211023) (lf 6936804511016068513804) (lf 7584211023) (lf 7584211023)) (node (lf 3424585) (lf 127556637229126) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 129755928952906) (lf 90119)) (node (lf 270353) (lf 1008926176385433690) (lf 270353) (lf 270353)) (node (lf 7896134315035445444742) (lf 9298077857433082495048) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110620845065368920025317422) (lf 8560117989505461846028) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13490004101) (lf 3441023) (lf 13490004101) (lf 13490004101)) (node (lf 1351139265865924620) (lf 7379400274593406222360) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 12618104422856248672278) (lf 12818350100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 15838576660) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 783715955829489692) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103366442524850) (lf 6715425576528734748700) (lf 103366442524850) (lf 103366442524850)) (node (lf 778319) (lf 108864469614662) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 801731997700866086) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 7379535397975390371892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642313) (lf 7305757404690416893960) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440925) (lf 7305757431078695960632) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 5756068777307456864272) (lf 1400995) (lf 1400995)) (node (lf 58829174317131) (lf 8855446073854818779212) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657395039200723052) (lf 129751768203276) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476770955) (lf 734172510832263184) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 7527082313574408159256) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430052505) (lf 127556167467044) (lf 14430052505) (lf 14430052505)) (node (lf 8389615731) (lf 11408850980) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 7379535384781250838556) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 950367) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 8707773021182350671910) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698373275) (lf 918836589504331834) (lf 14698373275) (lf 14698373275)) (node (lf 4094074909) (lf 8265069185507607035956) (lf 4094074909) (lf 4094074909)) (node (lf 16712016073) (lf 111059801817096) (lf 16712016073) (lf 16712016073)) (node (lf 3260711) (lf 8707773031077955321912) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 6641611572038928285712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 9298276037806919712880) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332403) (lf 93463052107796) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321394720907) (lf 963859940119330832) (lf 86321394720907) (lf 86321394720907)) (node (lf 133602945179827) (lf 9297996766251510611992) (lf 133602945179827) (lf 133602945179827)) (node (lf 12765696389844703002698) (lf 1062954526829281322) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16846250171) (lf 1044936275599491108) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836931262867980292) (lf 900827139535339566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136281) (lf 8265060165114212745244) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 1044909887320129544) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 891806189405896746) (lf 3227907) (lf 3227907))) (node (node (lf 10805813389) (lf 981894680869027912) (lf 10805813389) (lf 10805813389)) (node (lf 175930450870328) (lf 8264979114614571089974) (lf 175930450870328) (lf 175930450870328)) (node (lf 9224444023324234301610) (lf 747674506507878412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 8707755018878469062716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 8855337954478412857360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339945998) (lf 1044940126038065160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147507) (lf 12616957972) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154255887) (lf 878301993096364056) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 8855364980474223640600) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698520733) (lf 1044940129259290680) (lf 14698520733) (lf 14698520733)) (node (lf 17249050861) (lf 13556596772) (lf 17249050861) (lf 17249050861))) (node (node (lf 14429905047) (lf 837768497676632116) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 9150404811357684154414) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 747672310437429256) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 8560136024794692288562) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 1135019267223158860) (lf 1269911) (lf 1269911)) (node (lf 11953940559313576148996) (lf 9298239977124063477814) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091597) (lf 8707610877302113878028) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178821) (lf 15570108484) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 15838576722) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1135026963804553306) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 8855401035659521736776) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 8560136003903971360780) (lf 16040943823) (lf 16040943823))) (node (node (lf 7379382255801213173892) (lf 107212584542232) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 9150287705672744402968) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430036119) (lf 12818743316) (lf 14430036119) (lf 14430036119)) (node (lf 113643749955258445950943288) (lf 765703198936973348) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784712) (lf 819744752848519196) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12617973941) (lf 7600869292068403839004) (lf 12617973941) (lf 12617973941)) (node (lf 1827023) (lf 13556768842) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 101166210285606) (lf 2056383) (lf 2056383))) (node (node (lf 6107127827) (lf 918841538581725238) (lf 6107127827) (lf 6107127827)) (node (lf 499771) (lf 7527172400960118521908) (lf 499771) (lf 499771)) (node (lf 13282196222757368004680) (lf 846751504521461768) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408159) (lf 891813885987291192) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 7526956208386795044880) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9298276018015710412876) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 93461307228180) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476885643) (lf 810737552788455440) (lf 11476885643) (lf 11476885643)) (node (lf 16174669969) (lf 9150395792063801491480) (lf 16174669969) (lf 16174669969)) (node (lf 1843353) (lf 12819152934) (lf 1843353) (lf 1843353)) (node (lf 8255332443) (lf 846774590507466788) (lf 8255332443) (lf 8255332443))) (node (node (lf 82814444134824463330082835) (lf 1008913529384468508) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 8855274910680699322396) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990885) (lf 1062977068226936936) (lf 1990885) (lf 1990885)) (node (lf 1056865) (lf 1062940779310055462) (lf 1056865) (lf 1056865))) (node (node (lf 33537051025429) (lf 981886984287633466) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021045) (lf 8855401024664405458996) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315742795) (lf 9127755784) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 12348981304) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (node (lf 12416508041) (lf 7527082309176361648144) (lf 12416508041) (lf 12416508041)) (node (lf 1495237412451287052) (lf 12818743391) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16846315699) (lf 1062942977795899412) (lf 16846315699) (lf 16846315699))) (node (node (lf 112709673787525) (lf 1008895936393117712) (lf 112709673787525) (lf 112709673787525)) (node (lf 133603213631667) (lf 8043681219631762702360) (lf 133603213631667) (lf 133603213631667)) (node (lf 16846119115) (lf 105015306387506) (lf 16846119115) (lf 16846119115)) (node (lf 68727732084845) (lf 1044938474622779428) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910023) (lf 927848737299611694) (lf 1677910023) (lf 1677910023)) (node (lf 8120639513) (lf 9150512887853136592924) (lf 8120639513) (lf 8120639513)) (node (lf 7047258149) (lf 765686706262540296) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 108863060230186) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 1080973869248479299) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 9150485880549023481910) (lf 1597507) (lf 1597507)) (node (lf 62129722662989) (lf 76970377641996) (lf 62129722662989) (lf 62129722662989)) (node (lf 3391803) (lf 129754989428796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (node (lf 2885984269) (lf 9150503874056812068880) (lf 2885984269) (lf 2885984269)) (node (lf 1071978770998051014) (lf 860280996711710732) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896951) (lf 557076) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301723143) (lf 918823944382414872) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412501) (lf 9298122867041077215256) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843357) (lf 12617244732) (lf 1843357) (lf 1843357)) (node (lf 1153060609606910140) (lf 950308) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 31337759301641) (lf 918841538447507508) (lf 31337759301641) (lf 31337759301641)) (node (lf 11585104750433446215706) (lf 9150485876150976970798) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15638257863) (lf 765686708007419912) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 11945934898) (lf 3195157) (lf 3195157))) (node (node (lf 1237135) (lf 1008919577168183374) (lf 1237135) (lf 1237135)) (node (lf 56630151028807) (lf 8855337977568157040698) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080994218402152652) (lf 765688907030675468) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3293509) (lf 7785300036) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 1062977063193772136) (lf 1335429)) (node (lf 15100813457) (lf 1117015865977405536) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 9150566955237920948296) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040714415) (lf 1044912086343778316) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885787659) (lf 109964249595939) (lf 2885787659) (lf 2885787659)) (node (lf 1360147563759845390) (lf 7379481339386699038744) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1843415) (lf 105015977410596) (lf 1843415) (lf 1843415)) (node (lf 13872528070710125199416) (lf 11140382756) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 88520417976457) (lf 900809546141335580) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772698647) (lf 9150395794262824747036) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585337444088922144) (lf 1564754) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958079) (lf 103365233573926) (lf 1958079) (lf 1958079))) (node (node (lf 85232590957988797898440714) (lf 981891933365026870) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8389107771) (lf 8855337974269622157364) (lf 8389107771) (lf 8389107771)) (node (lf 16175145191) (lf 74772294172680) (lf 16175145191) (lf 16175145191)) (node (lf 3522847) (lf 1044936275599589432) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 9150269686876188377104) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129207314800843) (lf 9298276019115222040654) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952553) (lf 294932) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140957195) (lf 837759150552727568) (lf 1140957195) (lf 1140957195)) (node (lf 32439284441139) (lf 7600878297068635340824) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711950537) (lf 828755796300333098) (lf 16711950537) (lf 16711950537)) (node (lf 8255135803) (lf 1044932977064558628) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496403) (lf 1116999920441557020) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 7600959364060951412764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 630578717038575624) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 828755794488393770) (lf 17249018097) (lf 17249018097))) (node (node (lf 10477894764999764770828) (lf 1080966176089964602) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138551150198964) (lf 9298140896832749518900) (lf 138551150198964) (lf 138551150198964)) (node (lf 16846266603) (lf 76968230027276) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 1062950674914705464) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (node (lf 127555698213000) (lf 9150395787665754980368) (lf 127555698213000) (lf 127555698213000)) (node (lf 13758980237) (lf 860285394489851912) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 1044932977064558612) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7526974222789667537028) (lf 1134996725959720976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929061900174174208146) (lf 9298059816646293913624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843419) (lf 1062954527366152242) (lf 1843419) (lf 1843419)) (node (lf 114852675792889672658419772) (lf 557092) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893331) (lf 1008901984982138926) (lf 10268893331) (lf 10268893331)) (node (lf 12416639129) (lf 9150593952646429409308) (lf 12416639129) (lf 12416639129)) (node (lf 7852564549) (lf 891787497707962376) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 127554758180906) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 1135017068199903304) (lf 221199) (lf 221199)) (node (lf 680003) (lf 9298077847537477845046) (lf 680003) (lf 680003)) (node (lf 7584194637) (lf 1044912086343516172) (lf 7584194637) (lf 7584194637)) (node (lf 3350935) (lf 1062952873937961020) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7315218445) (lf 8265123208911926280208) (lf 7315218445) (lf 7315218445)) (node (lf 8781650092016033906830) (lf 12818939916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 7785185300) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 963877532842246168) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864357) (lf 9150593950447406153752) (lf 64325255864357) (lf 64325255864357)) (node (lf 2072781) (lf 108864469516356) (lf 2072781) (lf 2072781)) (node (lf 1056863) (lf 129750157590564) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598996) (lf 981891933230809140) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399583387) (lf 9150666020136072118318) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781959) (lf 8707628889501600137224) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 97864320057394) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 1135020366734786638) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 9150566947541339553850) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 6936777489418304241676) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 909835981883523142) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 1135039058432458864) (lf 319523) (lf 319523)) (node (lf 15638012041) (lf 9150666034429723279432) (lf 15638012041) (lf 15638012041)) (node (lf 70926084186217) (lf 111060070252556) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885902347) (lf 136352529055779) (lf 2885902347) (lf 2885902347)) (node (lf 11745419407) (lf 9150368770466037219352) (lf 11745419407) (lf 11745419407)) (node (lf 15101255881) (lf 1564708) (lf 15101255881) (lf 15101255881)) (node (lf 17249018041) (lf 828755793682972708) (lf 17249018041) (lf 17249018041))) (node (node (lf 720655664502898824) (lf 927831143905607708) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11437512781245968695318) (lf 7896026204447548293148) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 17248821409) (lf 15570108511) (lf 17248821409) (lf 17248821409)) (node (lf 8658067569) (lf 11140628518) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 1116999922186387510) (lf 14698127515) (lf 14698127515)) (node (lf 8389107765) (lf 8265060178308352278580) (lf 8389107765) (lf 8389107765)) (node (lf 16712016101) (lf 108860778528776) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 8560181064089500958776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 7526974222785304559632) (lf 15503581351) (lf 15503581351)) (node (lf 8634058123378647646346) (lf 9150593986731289870426) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679219) (lf 846767993437601812) (lf 7852679219) (lf 7852679219))) (node (node (lf 5167521805) (lf 918823943845543952) (lf 5167521805) (lf 5167521805)) (node (lf 92487031301390908245950482) (lf 9297978751853001097240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 891817740988891178) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 101159633616932) (lf 16980598971) (lf 16980598971))) (node (node (lf 83417800140907063963435012) (lf 878300895061114926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655861) (lf 8855337961075482624028) (lf 3825655861) (lf 3825655861)) (node (lf 1925315) (lf 8707493781512778776584) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 103365502009386) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186381) (lf 1135009371618508858) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 9150666023434607001652) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 76970377510924) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 1062952873400762428) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 7379535378184181071888) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 909832137216704520) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272316468) (lf 891813885987192852) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 918820095555379332) (lf 783715955561054232) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339638579237) (lf 8265060162915189489688) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794253) (lf 891817741928415288) (lf 1794253) (lf 1794253)) (node (lf 14020102025498824900668) (lf 13288128548) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12282159251) (lf 1116999921649516590) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 7379508373079091216430) (lf 16711622837) (lf 16711622837)) (node (lf 15839592677) (lf 1062924286098178056) (lf 15839592677) (lf 15839592677)) (node (lf 3375377) (lf 6936804531906789441586) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 963882483530252364) (lf 1319067) (lf 1319067)) (node (lf 42336097181701) (lf 8855446061760190873654) (lf 42336097181701) (lf 42336097181701)) (node (lf 132507057873101) (lf 6567788564747913576460) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473729) (lf 1062958370958917700) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10268778631) (lf 3539325) (lf 10268778631) (lf 10268778631)) (node (lf 7315365901) (lf 9298275985030361579536) (lf 7315365901) (lf 7315365901)) (node (lf 12470512453668972421186) (lf 1062954524816015372) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781975) (lf 108859436351508) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 1116982327987077144) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299797) (lf 9298275989428408090648) (lf 64325524299797) (lf 64325524299797)) (node (lf 1135030266031079580) (lf 127556167467076) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 909407) (lf 765703200681836582) (lf 909407) (lf 909407))) (node (node (lf 10805780617) (lf 1008913530995081268) (lf 10805780617) (lf 10805780617)) (node (lf 138001260109995) (lf 8264961099116549947444) (lf 138001260109995) (lf 138001260109995)) (node (lf 1908841) (lf 6936804508817045258248) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 11946328114) (lf 3522841) (lf 3522841))) (node (node (lf 6509830173) (lf 1080981571400237142) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 7896125307828606435400) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 828739301813977100) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 129755660517446) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p34251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0241cc8870e0120de44087008c97216432546079096181a294c83b0a511e5e41c85288f2b20dc2944793907e14a23c8c83d0a5107763ca81dc8f1b1e4c0ee47818f2e07723b5c79103b91d463c681dc832f1e040cb412f8ed604ba007c751001d1d363a6800e8e931d2400747478e8e003a3a1c743001d1cfe39f800e8997140c26544878a0a121a245c50509151226282848888cb141c23244638a0e118a234c50708d110ae1ea842a89070f5c24145138a02144a87fc22721fd44561058514a1df0efc87750e1844e438286cc3bf21b1444e1048516a1031cbc84050a587b64292844c3db211141be1e8906ea1170f6c845507587a641d2154c3c3055111de287847684c7089c1314267844e099a132c22704c911061ed844088770f6c21d443987b610e2238c50f08e111be287846e88eb143c23a433587820cd219cc3c106710cee1e0833a87130efc1c44383877e0e0a1c0c3bf0701091e112824684d3089c13442d184520b4216ac22905a9102e1ec840a892b143424a433387820cca19bc3c1066d0b6611482d885a708a416942d784520b5a135c22704d510361ec840c88130f64204440587b21012203c3d9080d10f61ed843c887f0f6c21f50318c1a40c226ac50b09a943de1ec90f6a19f089c8675071878241c2888c82d0ef721b43bd510f83162ed23c7c78f03b9443601f83e69d8b3b1401f8127028e43141f3481d906620723e4c86d0f91442e0ce81cca213197c883c3e7220b1fbc4305103824a439a880c4eb177543fe14d80ab04cd43f63ba8860a1f715e42b886a2a1f317742f18544a1ef018c2bd840ca1eb08a435f86b905b103f607e80f900550f9e1e883e68a2b140439785148f171f943c550f38416438a878c213030943be35f83828a33140428c50ed8782056c19950eb905a21ae436886aa1d30a6413250e787a200fc0a290c507cd43961d0838f1661438e280872f0a2a420c1e550e187b617142a24385877e0e1286fc1df03ce06123d7c7d70f5d437616c802b04be068c1c345758af215d438c42bf84460afa86dc20d0309436635f8384a1af01dc86ac8450eb3209c3ac504b87b2106c2b784088f6f412c3db50d381ce0a5a1c3c3bf070d43461df86bf070d433e2e280b304d143362a6858e9fc716c42d98fe2a1971854308854494c3298405d8b34970729e405d8b56957b105c2a683e695472af45518343069e2e0a551cabd155e0d1455150c980760fa62a983e88fdf209c3f74775904e1dd2863c6370c621c62862c7f10eef1f5c3bb50c38a6a14dc36550c18a5a14bc36544738a1203dc23950bf8bfe039c14a50bd8e42082c85dc3a3079542e62ff85d50c4d42de39183c88a2f14043958516a16b037c3988718a0af18fc092866120ae0b023dfc8730f7d42ce2ea85d7185542c610990af81ee047a856d0ad1fd2155c80a50ad8aa2154c7f550ab8eae1fa2854c03507c9429e1ec805d02021032852c0a90875428e2868161005606640fa50a191061eda84fc1e503e6047a84ec5010a2e06dc84dc82b0f0b21ec3c250998c52425e825880a81bf1aec35c854481b7036c00980dea11702a421e50079c3e3fa48458fe09c3f387c22384451c4d387e803844b1c3d42562e0843d087200943608544a1273654848cdad088a369a847c1d7021942360c584cca11711242228e14a0ab143c0809054a11302a421f50879b2a36b42258d3ca10b15742dc85eea1071f84418c8331061420610583cca0ff1adc0ca836ca0fb0efc36386090e3141ee28583bf0d921c6283cc2ef024a051a83bc54f045941d62b4805107ed416e03a88438f361d5e43a87568e8b1fa43a2884320b50f861e883e0a0e7010c08c80d890930f441f447eb8fd621944244117838a045c06a474b8e96217c33050718d06059c19b47ff8ffe21cc3f3506f8aae00fc1f4506d824e051a835c1ff03ba14543c68883105141a61eb863d024e120a833c14720cb1e743b9c84d0ee5418e0a9866b02f21a543be883310dd418605380d4a0bf1a6434e8718a0bb0f6c2e280b30879416e293858ea0a300140019050a0b3029c14c8266a0af1efc439885aa093159c82490478b1e1e8e82387a2a0ab185c23950538a1e185c23b50518c7e0afa827c15b06a606123d5c50f08e51d4e3a987aa8ff3209c3fc504d8e0218a4440904b9106213a3f9c8730ffd1d063a087f2a093001400085670471411e43988408f5b21cc3d65045806a00cc76b504382ba07d240ac74b102941062b283f490071d1442147c18e961f023fac7450fe91e9643a87a48e9f1d3c401503f90e61e8a81ec5670b1d40ee0888765905e17d6429876482c305840b2802a8be317d429685f0a073058c0af802aa06f05640ab802aa06b039c08750338bb202fc22850318a1610c4239502f83ae1ab41b786db205b1f344418876a05701f4041802aa05302ec0834abd86960cfc1a48abc9f4f40a47d3844b1f2140a622484471f31408e11280210a72091a80fc32306c50b7680f82dd2045409e6fb8dcd05da384a811d0231da60b7c7b542dd85e60b741788ebaa04b1c24381819d0709408e17182f71d5d3e3675e8f5f05da3e32810c3490696240280fcf611d860b947c4501d80b6017c0fa43e387a20f8a69ad01b1a6a00bc0198db69a6b406c6a080391a69406e0188037007a34da80cc20b0791) (ReplayFast.packedGroup 6 0x443a404cb171786423c5d18bc310122abc1d585d91f9e440615885f0a11f2c5c84781ff2201423e58b908f11124402847c8350fc645125d4c38f21c52e2e40d882c96c746242334a5787fa11d2404d08f101213d45dd872f14ae082455784fd09d2438c28c8ba3071e20bc05f8b8b0bea468c0ce86bf070e04345b1826104be03a421f9055175120265e18a57040e0e8c391917d016a456c0748ba922ba2d8c82a90e31776108c1e587e11012423c2799033174545f65e183a314ae081c8478aaf217a38345dd80bf09e62e8a847ca57155e2c5c0fd80bb211e2f0c1d08e0d01b6438c8be508f94ae2c5c05d908ea3631d948c34821904220aa8d7c3cb03761e243f051ad81d20432847ca5703f645143f087890ece0e9484751aba2f20f9a8d4c5fd01d241628d3c81910521462887c3a121c5428e06690a2829f053c0a682bf0f821d220cdc189221d06660cc819b0055443e1cc910ea34b05440bc478d8bea1e328d1c209155e039c086875f0bea428441785190dea1c8414a8bc304b2096c5c591a1833a43423ffc7ff07cd467e39582090a3244d62ff80e7105220bc85085f5109a42fc89a810ca33b1c8c1d19168a17b1cbc85e519b8cf61c628ccc4250c0a119a8cbc6c3070a19363268718a32b181414a513584ee189a85ed1352179464e2c7919190061e6a8c7c6c7070d463607385ff20b1462e0c48391037545161d29144a313445c086518781ce04328c2c3a52275460e0c4910f8d5a0dba5dac5bb04c92abe55782b11769410e2869042977f1c8c8c04bb594ae443c1c58bbf040e13d427984dd17862e8c5da87230d5617648c0c3cb22ff1b6c8bdc84b0fb545a610380bf22b52efe52b8bbb041245ea5ccc25b06dd2abe887916909ea2efc396917f174645a41c58bc30ba62e6431388570fc644e410184af155d2e665df8b9914ae17fc1558b62973345a42578aaf1732081c1c58bbf22721f843b3917f174602fc088517fa21e13cc8b4cbbf07162eec395820b226a44e289ec20b22f5444628c911102f1443e8bf8bbf0562295c1568b6301ce2c5c0fe83bd017644f45dd838b021a1d843c284db221e45a28bfc3bd227a2eec58b838b22fe295c15584f116c62e8c2eb91598bfe45628bfcb1703f60e2c89f87e10ece1e248bf8ba3017a423a8bfc3bd227a45f62788bba973301c45cc513da27a2c5a8bdc38b21c545663969158a2f31e843f8503b80e240ea8bbc7650a3145d6850875ea2e707bc0c251718d6e1094266516f879245b68908178a2d703c4234516989e206ec05e8ba2a2cf1b2426a487983fe02ec8898879105e075c2fa810ca2cb0fb48b1c67102aa12228b0c15b066d457e0748469082a18a28aec0e722b70f2c89b810c973312ac5cc5159a27e455e89286268f0f1e1c3bd8176a2ab1b6c3c5c78b10fd454e13e8df2a2a3065435b836ea29f0b34199514d82b60ce28a5c2670711423e84781baa29344dc1e5514782a605e28a2c7230795450e2fe8466a24715ec205511d83d2047a84dc6ab099940be3eb887c90f307fc84d44318862415243bd1230c4d209635688790bfe096c42790a10f9a447414a477f8d5a1b6c817887721420a52315c77f1049189631586f50c4945060ff8518a27f07f489c513d871644ee0ff90e2a2731cb41e551378ece1f8289ac7e1226720c428c428987960a243da87dea2631cbc1e5509ba226426c0dd512f909a18a2896c0a901b944ae0dd909b0a3144a62fe83ed08d1449e37883caa24b1f8c42b5123a2321462890c77d0fc1447e21283ed1fe910661f68418a23b075c1b7511b81c2043a88cc83110a9445e405875ea213181414b50e98eee1e4a86ec8150fd9432635584caa173111c76b50a98a321b6c425882aa13b444c3b2810ea12b1fbc3c8508d815602cc3d55079841202fc81dd03b0a31014e029805503e941de3a68790a0d7077441d5059821a189c82bc76910ad41063068474a053155c8844abd8c1a18e2445c0e9021d22263908518910f09641b7488584524372441c50120d52206111905690f707fc84e48798e3e42e243ac1fb205121ce22590c890db00d455e4865844a43a21f4c3d107d1217e1e890a890b3140c846485387a64102428c21d20ed045e021811690670f6c84a4827807e41e2411c22720b10976110825c885f0f5421747e5840e40d21fbc3d307ed08ee10f823a846f087c11b4239843e08e211ac21f046910b61ea842c845b087411642c184460b0215ec22305790f961e883e489030f5c24043f587a60fd223fc3d708fd132628184c8899b140c26644678a0e119a263c503098d1e063f28780825f1f9409747e38fca1f8a3bfc7e50efd1da63f2876883bb20cc0ee478990661e22404c8331011203e419880e8faf20cc411476790661d9a3bec8330ef9003e3eb800e8f431f5c3d0475b8fae1d6a3e2c7d70f891d36413874c902f209c40b484d90a62142406c85310191eee42987ba8f6b214c3da464b90da192a40dc86d10351ff643687fc909721ec43c482190f62082403c87b100d1f3e43d87ce8f6721ec3d94837910620da3a8c8830ea1207e441881e9033220c40c480b9106202a3e6c8830f991f1e44187c6907f213442f419790ca065a3aec8650eb9181e43a86068f2b21cc3ca473f90e61cfa409c87310251c064458700907b2214380483b9112)) (q (ReplayFast.packedGroup 6 0x33146258c9b1a16317c20b928924fa34143cf84450fde217a62fd2671a164a4c65a8c5f0b624a0465f4c4b998a312c6548041250631a41278ce9045a1a2c64ec79b100648f2625ccc50c7e339c1fbc24b18a6312c2b2822307a20fdc64e9281192216c4943879096c7315c68e83d124ce2d8c64d8d0b043a0104683863d045a1e643cf879d0fde20fc43683e90cc24a442e6c5cd0f292d8e2088b63194a32a4689c04119a13296208856507a20efc1e083c319ce329431e8d13048e14d429b82d9004609ac6418c91007e08842d8909507cd344e20883d1077e0f041e180470036007402b82d918a614f4436826b0fce32441108d1299cf01042088cd1a35608b262bcce71a3a34bc62b8cd11a05335e026817100ed334616d8cab008246ac4284b63a4ce333c6688c9319ae01045b1885098af0efc1e1924d1926335c936853504e249aa5b1cb630496315a936c3bf07820f0c123801b04e249b2926c3bf07820f0c16982d10a6e00741234d2fa4ce34466888cf7082a4a52688d2670822105c9474ce7a49a33fc662cca71a5e092c63392671a12104c0208cc51a22111442f87f10f42092411682df19cd4a2e053826a998b4a041388cc4a49b4934946928aa52b092c62d528da51a092c634528da5264a3462fc24b18bd4a36940824b04e2315265ac04107a24a4411183bf0f261e8442882df04e24a348678cb5049e3152949c42325194a4693383c1078615842b2824700ae3172946c70f077e1c5c1e083c3251a14d42e382470036098a947c24b18b94a361df83c304e209941258c54a51749341258c52a49b499c9265289a4ce4a041388cbe87ef00d42b28415009a0f4c11184450b5e0f943f387f10fd21d043ca875b07ed4a1e01a8415250b1fbc1f34b63806a10543cf87ef10be112c2228b62a5074a1420a928310bd4a160198565082a01341e187f10fd21d6c40180750b1a041430d82b2a50700cc2b28415009a0f4c43687e70fe21fa43a0875b1006214c03b80750b1a163c10080e9017e1c942eb85fd20b12d8e2b28415009a1e643cf879b0e821d64401885300ee01d42c6820101d218745b15281877e0f0c93fc5c5016609aa926c3bf0786340c6868cab1a66010420b804d0aca09c4664864310be112c2228c811a2a02a4926464387821fc43f4875b0f42200c03b88510b1e05ac16d834d0d0e0d8c67543f79006214c1fb86490c8e190c03b858d0b1e17f49018725103a20ea93ec03305da2142689c56507a61d043ca88530b6616c422f843d1a2549ee8d9858ea4f346442c65277849a32ba93acae306862f52939c73f0f3208b23e5d0b322661f2a938c1270c7a12028c9c54f23262142937c50701e20772515c345145549b61318cb0a4d7099465852698e9a1e7a933c3c1078649962bd8063048d498e2dc9088a4c3023c92fc01b01ad49763d0822ca4b7016420552558356495292cc79d107e196a92bc5b90bd5495636683baa4a70efc1e19248a4a30efc1e18bb4a49f051487e865ea49b1714135524b877e0eda924c0a704c5491e2c38808a48b1a1c1b15243882a1594920c04d07ed48fe01e814520cb4194116523d88221594866523b8ade102a91cc649025a120291bcb7b06862a9291ac22d2467197c918c83f0f3948be31f865ea45b17fc313522b873e42da914c6ad106d489e3e387d8a44b1cb48adc20722b51936327864ca4471ab436d52219cc23ebc1808ec2a43f02f40fd81ba8a532054294521d8cd6054c24451bd841203a48de8518a43700cc2ac82f7243301dc90bc8430459485633581530e4e08140bb87790efa206443784890d2a0fac909c57f0841484607980f50055483e89b83cca41b0624356836ca4171a0419d52098e5e4812903c209235948161048518a3070eac12d9182a407054c3358486a4030ad41865155873245528ffd03900560b1419b512b83fe062c89551f5868e47d2859c34702a219b41904c43a166310c2ec8c26a3fb059c24a51fb8d5642a28fcc20502f147de3358690a3eb054488851f38bae2bf2888c727040a44428f8c19d075a07328f7c203073e1c8c1a483c8a3031c8c3559180a3db0efc0ce81f494af03fc3068a56a3d706741c351e980e246928f3c23d05512f0e133860f1785479630b810108e946d60aa91b4a2a30e3c12d9150a3c716a412b51e186de477e1e587cf0fb5477605391daa32f465c1f251db8b76099a3d8c5ff071e096c14387b10f6a42843ef829503a244e28d0c3b1234144c61059130a3b31adc0ca87cd06dd475e12d838f050e1ec43da90a10fbe0a5437a83caa3ab067486c51d3867e29728e8c207217e1cb485087d90799473e0f490ff070d473607481fb239722248e4c765021946a639582092351471e3c6810ca38b010c06a51c3809608ea8e0c07102f146fe2e182688f0f1aac36d41bd8f0e06f28dec4672377203441751b9856e41fa8dbc20123511dfe12d877ea1531c8485451b58ce20c7a408c7811021445e88b810e8f171e2c0dd515583121ab48aa81ba8ed71dec3b551b390061e5a8d1c18d06d9465e2c7918990061fa28b6d16d079945f61df9196a21f0e848d750bd8ef6423e3ee83cc978717143d54bbb8aee102a58bc7850375202658b880917862e8c2778bba9747082c85e4b1789f62022149d0a1052520264048b17155e13b45dd4aaf83fe) (q (ReplayFast.packedGroup 6 0x32262e2843e8b5f117c2d74c8787ae04ac04a873e830306040be81f4990b159c025823898eb0ec416b45af813216bc63a4c818aca105402683f498ff159c8e147938ea61e4a3a1c7a50e8531d6224842c98df1ddc0a24c4f88960f925bcc70b0e0a1bba5aec68323f906c601c80331a7506be3d2879a81d7327c04e8c75190e0c346428c6f01d6320466640eb8ab6010402b83bf078632246478cf5189e0494116879f0eea051c0d581b1035e2de418d839116ba0e9463f8b8d01d613b43c08b89106a1452644cc890c7e156c020805707820494664822d0f321e7c3ce87bf0eea20fc15f81450cbe0c4c0b5868706c6336a664c1250c7e156c0208cc9045931be6378c7299931e643cf879d0f7e1dd465ec83f0582209c1cc86609963156c657c0410459321e64f809d190d329663e8690990f32246428cd31a4a04946574c85996232141808cd898eb327c04e8ccf18ea321c652812505d6340c657c63f199132966678057190e33fc1898cdd05d600f46768ca5045a15546808caf04da32f2652cccf190e0494175803d07821e7c3ce8775107e05140b5830d1a060d8c2ac863f1949341606885f099ff00f417581251a0633ae2ac863f045a0afc3df8798999300f42ac8cc9045933a68a28ce78ea21f62672c1fd235d33261df879f0f3a1dd441f814724aa1982658c2ed05d6323a63fc55b00820f4410f823124e531be136827b18de494463f4c8184da494c6584c7d8fc621c23e2c2c10f8a1e4a63dc7290d2221c43f183cc98db1ca41e64b79877e0f045bc8391160d319e3a987f098cb012c64c409d813a327a628c73f0ed93136221906e9893216c32d44bfa07e08e204ec09d0ab61564681409d897e33e46288c4d190233e425f8c51189a31b463d812718920104180863d045a02743cf879d0eea20fc63e4c4d991231946958d310602049c6268041045a02743cf87750fde05140a3906f07ce05ac0b881ab0886103c6648c6698d7005401180d898cb01041298c6b060208b43cf87750fde41bc1f38443081e339c0d5906d029233940b5817118ca010c0478cbf80360362635c041197e31ac116879f0eea1fbc0a388490356339e22180da9993010c93040d7802a008c06b4c6b85ea33aa628cc8900ae339c0828cf9008212fc17a822d0f3e1e743ba8759107e33246288ce900ae010408282f5045a1e7c3ac8cc9023231aa67bc01500460372674c11918ca049c31e8c7d828a0d3c32f4c5180ae010408282f5045a1e7c3ac8cc918fa09546284ce799f212fc0208c891a4a345c180822d0f32204c093809d0c7a1414240409d860208b431e812707ae015c10f87990f3e1e744098775107e1204241906d028a197c330866b02a61aac0c581f90e3a1a54831886f00961f5c0ee873f013a1332664c04b02e201ca63bd25d10c52a561a2834f152918ee297853d0be518ae345865e897f322467c804107a2015c2b3821f199221443cc879f0f3a1dd43f7883f097e41bc4368d171026049c31e906d028a1e5424084830cbe19840fc815308521aac42c868b0c5605e225fcc77097e494c66044bf80822144696879f0fde1dd41e880570ace0efc1e08127028e212443681ab088612fc16c80150046035c08c8c60897f18ec25f4cc9877e0f041e182db06020bec16882d3004614f41358cc919ea09c41db86ed1a6512fe1e88057043e1e643cf88130f2a1fbc24185b10b66212425f8d331a2a110c9314cdf88b2498a657c3bf078616ec9454c5d87860aca321c07521aa163202bccaf0496339c67c8caf193e337c2a780570886499c62e83e50fe21e846578ce7193e337c2a792770c862142673ccaf0496327c0198c6099bf49dc68e4cd58aca1632665c22d22f20f9202bccaf049a015a662c53d04d532fe0938d2c994f42ac1f34ca58d0e197a64ec2f70459326601a83e7215601d262fc7e707cd1fde3a587f698bb104420b8c5c98b714d42f9405780ae0fde1fb854f0a9a32621fbccff0ab6329a02bccaf0c86327c02b8cff0082499c684822d0f3e1fbc1258c6708260f9a127c5350bd5015e6578c9f07ee190c6528c5b07a20104116879f0fde21b41fb8643193e0104116879b1006499c1e083c32522317c02b824f048e14ac29a8c9d0c3617ba64ec58b0b1a1a2c2088cde98bf0104116879f0fde499c62e841107cd316e6578c5b193a08b262dccaf24ce33dc2b2879b1006317c2c5858d0d16105466e824f18b5317e3cd8803195e499c67b856507820f0c30d8c5f0b1e105462d8057048e32d629585350bdd317e62f8cae994b32bc9338d11195e327c3218d131a0532760199294993716e48454c95808232741164c93809a01da5b1c68b1011196601e81712431190e16d924d0c863294681464385b6493493383c10c86329c64d8c9308222d8c64a824f18a600d40268cab0c7e0ba464b924b0d9a0f9c3f887ed0eb620fc03b865918af05ac9224b6385c632aa321c2db196a2d8c16f804124ce34346988ceb0aca10441278c6b009a190c1f34b63a49a33621fbcc5716c60b6c9268ca507ee329c1768cd487ef0b6c9269267196a326c6548c930c7e0fda65ac2db249a0bb417b82491995329664c82ed199d2d8e62b926716c633dc67f8c990aca092c62d8415006608b43cd88030b1e317e345824919b9312e8c8858a96c7315c9338b630c7e) (ReplayFast.packedGroup 6 0xeea9b5c7170e2a1c4419d936986fa07d29b3c66d068e1a5297ec72b25fa14623b5c76b02ed4d9609981f49f4f03dc05280a90a1e4cd42384e039f4e38246ff84451c054d8e1ce9018a6c306bc116535f82ce0ce29aec01d011d4d6e0538d72a6b3104c7a850039b663fc42099002a6af3fa42098ffe82131d940844cff8ad233fa9aacf931b06104c7cd53339e923d3c2098d72a017402c71584471fe135f609993329a9707f41d290b68f17062c3c5878699bb33746a582eb1af94d4e1b8830a837307540dc535195920d3c602534f86e20eea9a6cbcd06862b4a815c1a1205545be3948eb29dcb3bcc6af84171db53ace101916e9c6b3b9471a82ef1d654ca60529328a69717542eb8c06a69317547765347834e0e22855d0ab00f54d1674d934380964c029a0c567190a4cfe3d1858ca67b33746b052278e52080c913533b84064ce699c83c8a64335649908ed6a67331f434a5337a0322ee20cbc1970e8d4cd6030848f08154cce1b982d6a65f1dec3e4886b265d4cc601892f0a65f4b3c0bb82ef0d214cb638e86570d2141ae336815120d54cae39382050a3146de00891b6a65306fc06a5327888a217a992c6ab106d41d63d487f920e94c8e05281bf01b94bd600992f4a643104c76f531f809a3262913d0b3244e0f2298ec7070e22167c351531ba35e216a98cc37704d14c5e1059260a62b07fc930531387da1222988c17703aa06d2987c1cb01b54c3627b930b89f6036a7efc415082e3f7a80cd11521064062984d0d500e906f609e81f9037949869308518a60f08f419c5305847a341a981c66d0d294c0601a807525ff42ac42f50eba1d6146297ec82f109a188297dc7ef25054be605380d8a5ef31440a352f58036023a979c035082e4bc60258c85252e01d2977c04301b14bb602c8408a5d718fc974c12505814b9e68183e4a5cb40fc1888236a5c7049495351e9815e099a096c3d7025940ee100903a8c57152c3154cd180823342675c2ed19d532562a68c948cb30bd432c4825840247a21cbc39710494576103915c91030bbc44052c98ad64b2295ac20925694b8608c91c4a53f00f494f51fd807647f2952c54d254946660789198a2e306548b852df840e461a43cc3ab10f14b7610490e2a5b3156c96c52c382c64b0a96dc3a1227d341e0ad8d06836301040d8520d873248328a2c1fd228921ce1e8887290db0f4443650198e5e4062820c0f720814b6602083e4a5af15942b38f22a5ab08a411392d3876e0ef40ce8388a507153494152d18ad615b438c52cf8cda0c7a966c5390a6216a2965c061080d4b262da855d0a894b1e2b98408a58b01740fa52c384820ce295fc20f01ea07d295ed2c3257a4afc20a8fe6a57b4af46ca52c3a5864af46c852c3a57e3f6a960c4111dbd3e0e800841120253dee2b382389cff39fc17583011efd39fe74482ed1ca9394e72982ed05d639fa729ce5306023dea746ce8d1f060c0472b4e8d85da0bac74652bf882e104c7fe52bd9b5610446cf52bb8c9a0b5a287c50f01ee07d247bc20302ed23d647a88f70a894ae62e280b309fa13a421f515f8bfa03a43f087df0ece203c426915f021d4ade3078544a56b039c8e49112a21f07fc397910ea567175438f8626a56303a42fe846889a302c4268843ea55f029c13452ad831607fc0dd518b83fa462a955c34506862bda8fbc72723ed4aa61e987410f2a109c64052a78c7e0afa8d3c727040a469c90152a588224432951c38b03994a86093923ea0cf00f4833822ca53f0bd4116529d8e4e44aa94dc023002a035266bc03119ad48d693c822c9a5f00f469750e7807e0f9c3f387bf024a0afc85990e699a3148466885210a4e160c91a52998eae1dba94bd03f0ea94a56025858f0f4608e2949c0a704cd4a462dd8822a51f1d6c3fd52198066012c90c528d8d9a17c2866d0cd07c11f161a4864982ee44841e4412d825a19243e25189856217b2866d18921994a2e31e865ea51304b41605287a3120f9a941c41710bd4a062dd8268a4fb082c93bc72f24e70f3484191148f1b1e34087447d8e7e11f43ca48119022119a936c3eb084149ae2dd85eca4cf1cac43b4839a232189a346c68d10d620e2931c0510ad20fd2930d0eb0d2930ae61584fb168d49760a982050e42493292ac205249b05dc3bd882d0a314916025873e8e971d2c3f64c5b8a56316a8fec447109131be63787f0888302cc2e28440a36f006c06a51af81da03bc39f51ab86e20eda832d065027d46561b883b4a1fb051487e8660a25f0cdc19c82c704861512891c0f1232944768628140a117049c31e9076a0c734cc1e650518e56444c6a8d1190c51350e39683c69a6744bc3ef4d31a2f61b62696c7f10eb634b46494cbd8c7e04941f387e70fe21fb43df8777197934be180822c9a5b1fa440187f10eb61f9c3a08565190201342c691b700e934ae2dc84389a4b01642034d178cd6054c394834f079a1f743bd881b10d605e468ac489082a1a52688c6c9034e0e1a686c55710b621843df87ef20a20f9a685c063224534261d790d89a0f0d5c19c4d03a3121632680c1df223933fe028823899eb0ab41334ced84de35da66eccdd05da0bbc6a04cdd9a860c046a84cdb8ade102266cc2d719a714f41344ccf86e2433a3e1c8170f8516be2d78408999b1c4431c4cc986e209a2647c5bb0bdd)))) (q (q (ReplayFast.packedGroup 6 0xff62da82b10bde4c7427685c90bee1c445a783fd0a2a2bb65a78aed067a2d4c9fa90e5226244e46204b53964a511c1d091308a2b1f843ef8831109a14546208b218e5a189a576c3c5079a1cb45ad43fd89da2d3c15582b10b6a17bca05855d07fa022c21083eb07f21bb4394830d061e4e2c15a833d079a1f743f0881b0f9220c428c8b21157246d45764b21a70648745ed43fd87fa13b415885b50bde17243768b2096472cec593915116052c86590833d061d2c8615582b1281603dc9c58729169e0f3415882ab16461f843c488310fba21ac3948bc70a322c84061917117ea096c5b94b238e522d3c1e687dd0f920ac42fb8b5303be434486c8259056a2c8c8b8c7db0f661f8441887dd10d61ca428c83a1050e030c6008bd3278e309a5a9c11f04a20c3a1fec5b5056217bc2ae82ab281604645a9833d04ae45c421083fd28924fda8b8c2b116a60d141a784ed169e17242fb917128931bb49c5517195662ae49bc8aba96a7046c2da82ab252613b45a782b10bde502c07b852f0dda2d4a5e3c7290a322c848c58bc717da4f1c5fc4b218e522c8459e93c716a92d4e39483cd0fc21e2441887dd0f9202d4386938b0a320c3415a871522e20e1c0c383a103752c8e5918b5326f245c6545938316412d6e1d08b5a96a72a1c9c18b1a96472a349c18b22969f082c10181fd15152c965928343151d1c5638a82d896631f5c3c49449169e2cc45a5917116a551265fb81baa88f4aac5f0542fa85e24025f4caff06862fa2a22c4471f4943ae39390eb23ed40be391839322e240bc911544398fa4cb2a20c05104754fbe9f7819aa87f0bec744543d8b6a17aaa1dc14b06414f8e1a593e2a8731c54015410982121462a1bc7270cd649828e9c1c5043128de8e98349069628da8e9c809069e28a2800d32105ee3fac80084131b5d292e8e9834b068a292a8e9d1d3101150860ad9420a7e70b0c9f98384a86b19b41a2933894bb010c0474a2b94ba0d3c5154a5d946e0d0c52e53178e524c5a98ac72726294c460fc813d262150ce0fe839d2671497e008925ea51318fc9444a85868a2a12a18c34511cd50be1a1899ea85b104472e47158e2e1c540989364a057068c815542b8e520f227b2cecd1eca0bb47e854298ae61032a13c0f708e14ce63949338a84b03d40325423868a2aea99dc7292675508602f93f6a83f307c1a78ad297bb19ac3368bdca3ff4b0c8ff541d8ae61012a05c52b2815506e00f801b0022090481c8064a83306a428754179d023a1c2228e6ea82b2b441a78c1aa8270d3c6054bc982a605445e45021a04220241a788e28c93054c3245411869e0d2c552540f86962f3a9eac55d27a9503638b870d0e2a1c1c96893d5281714b430c4bf7831606245fb54098aa64c029fbc7170e1a1c5438393f6a80f16f421e5405814a028c0fa54038022004c081540182660dcc16853ff80ba1022234c66b07da11a424453fd8b7e099a9fdc421094e10329fcc0af03e94fde2ba8246a7eb0b0c68493f383ce0cda9f8c0110036037268ac34f1a294fbe8169222a7db006c20448838316220a9f5c5bf04c91d4e3a98862a7d320743f04e8d8baa175c5d247cb840a4e74416886b0e4e05443e58e8d23e94f9e386870708b61bba997c1510cda4cba9f2c3ed0a3246ec8b553e383fa0e741e4536386964d8a759c5370a7a18620dcc13d073a06e268ac1530cd6080c39483a5216e3acc3ee881b10d634520dcc1f907921f743f0877b0f1206e29f0c349101147a61c191e9070941de0d1826687e70fcc83b53dfa7be0cea652c34f23de195c652412d844604b29efc1e707114f762da85eca7b706741d682c307094f66112822906694f5e2df9292837306e40bb53d58ad616a29e9c5b50bdd4ade30992b6a7a335640b88e36898b131423353cf8032009c06e53cd869219229e5c155262519261018648858f0d4416353c9867e4d8a163c23d058d4f1e2c393bc8c9304f41ce8648858f0b1c19a53c58e0e1c441af86a29d1b3a3498153c3838203729e0c2c7066d4efe4079128a77b0d149814ee19dc2104c76c469786e2394a349c6970de61a4a9ddc0c323154ee608181f4a76f0dc473f53b583fe4ed2895c0c322554ed628a882b01861e1495653b38156099a9d8c1531d654ebe3e7878ea75b0e8c1a790b6a4db019c936539b90d6212c32b939aa7572d7425e53a99f564e9e7cd84111f254e960939066a747212c3c3531d86be4c729d0c35126794e7e1b88264a73b1c9c28c539580460074081533d858641c2998cf57082e3d22947c167067549367298e35082a3372746d3312499394e7468e53272a3bd273fce7f1dde38dc1778eb4a4870134921928f00e9337666e933ca7371b5c37c8690a73338943458e28a72f34f471284171c294e5617783011d6d4e4e83a8cfea7230d3c1a18be4a71f4b04775538d874a40629c5c351061d444634591109e9f3d3c2088f489f073e0c7f552c1a5823b5a9c4c15326fd4e1e1618d08a70b079c19d538382a24b3a9c0c39b20314dfe1f6866b091121a64258868a6fb08143e5537b8e56144a729ce8d1c7138d67298e34a6f3161c97e5377a1ee1082234c1d908d14dd685b917b0f0d3b5620b84151da9485e6ac8ed7082e3baa039d21700e54dce2b29192a6e30104424536f809a4c2466a5357a6ae36b29b6c30b0592) (ReplayFast.packedGroup 6 0x81c1c783caa21303c488454df8fc220c490254dd8aba16a2a6dc6750ce615128e0c3cd03b21f743bd91c0a9b3081c1a190bd1049535e2dd92aea9ab1cdc87c86730d45189e2fe8626a41f081c90754d38cd61a521adc35b2299483e907810ea9a319e498254bd8566040430b94bd20a9470610091c0a2434484a2554cf87f24792a66c6fd0c51532e1a79080a993181428187dd0fc21f6440d926f106e130c2434cc784de331a03dc0b501d501e603d800100f1531e1d691eaa98b1014a0e94c38aee1c62a60d2d10b5152fe11282a8a97b433c154549b8492526aa5dc05d080d52e610383caa96f081c396915f07951ede2ff86270f6e0a5aa5ac947134a0e5c4ed54b3a41e0432a58c15b030939ee73d8e84a0cb00f483254af84aa094c0c251e3844a14ec29991e28ec7206c3b154ad98fa0f1aa55c39b07462e6aa54c5fd28e545268a48110a94f14ac29a85eca94b09d476754a3880a102c02e87aa8f1707ec1d580bb0f1534c61cf87231a6247baa50c5c10871527e2db85eca93b1c3438186389aa31c946a8549b84960612950c249067549ce394820b24e547861c7825b0e5a17fc950829503a2075c8f052a18f7242843e787d906de073c89c51578b2e167406f41498e5a455c1e341438ab64a82001c1490006050a310c4250bfa1c7c2e986ab0c4221543eb880f099a52660eb84669ee3049c0928f709cf739bc2088e7aa8cb156ca3253d58c5a4f529e0c67d27810b1e33e82c6a7070d1c9c1516b8c0a45aa9afc03310a14756341935e9a5b0ec48ea447d882a34b21ebc3d708f920462838810a5531594954414f82a2053aa4bcfad1c0a112c7c9549584fa3a7aa48ce051e7209bc7614f439bda3d0a896c043225952068a994811c4e09bc776512d88ae44b26f7cdef04fa09dc7514def9bde09c46e74deda92237b2a49c5bd087134fe7798d3f1c55524613f827504f637226f6d4751b9a09c46f6547584fa51d2a47c059258d18662b58618a91b3b3c707826f1e81522e24d925aa91305e489083c4a90f09bc79f4ccb8ab6010466554859b8e09cc7475483807e010471b51078aae00fc88386629a1b18fc6868660a903454c7ac547f842e42ba41cc72b10724deaa38d471289551f616190eea2a751f41389152a8fb374c13b8ea6a8f7153c20a804d20b551e67648e0904de3ceaa3ac27704fe3a8269cd4751a7151de13b827d1d4d51d613b827d1a9d51cea389138a817502c9e94d178406345aa38d125164151be13c826d1bb951b681b90f0a8d7155c77a4e958096013474a54699dbe33547755467861e0c8c18654658aa6153477954638a9e15542ad8ff0a8c33bb42228ee6a8bf18fc330545d907e516e31e8660a8a30e84592544787225142307c60f2112509aa1ccf931b06105c7d55331a66235caa06cd891f9a105c7dd4d399a7209c469b4ab7868a2ada69fc26f1eb933b669f8ced1abd4fde025905aa78b012c8c542a5854a4ff28c5c55520b700cc82d822ca1573b6c7a6826d1f7d309e42f803521552fe6114943897ef00fc81443fd89ee0ff25f5c63d0cb52dd62aa822c95db36347e98ed11f7e00d4941917910a1215e026804b1e451e0e1a78ade87fb13ec15882ab07fa2bb41af93c50afe093412a85a7096a1c1c38686ef075e0e2c38885f7095a2d3c8798b750f06145419c8b25184e2f7c9fb47838bee2d3c8798b7510ae062405a8beb231633943c1872d2142511a5f5c0f702362faa592c72d1a6644fa591d33326ae09c49904aed95da02241ae8bcd05560ac45fc8aed0112084c25993f106ba06140ae942902b62c9405a940d257a13845914bcd84262f1628a81849647515ca2d81fd16462f343968ce517ee0d145e24bcd983e0d145e6545b966a2c0c59f87b1164d515e1d0838f164d2c9638693d721be2c925fccaed09662fe2a28c18919c92fe61fe8bf915da022410980f717d642c25fcc70d0e0e0ebc377485797f2215c5fa4b75a8ae2d5442bc72d0bae215c3134b25875e0e1a576c2b105560ff427684fb0e1a1c1c377838b075e2bb2542ca8516492dce395945095db13843888aed0fbe21343ec87cd0bee43cc5ba8b210bae30945fa915116e52dd661e8bf922a22dd2596c203069e512a42bc85510ae20c43f1851922724b6c5964f439c223d0c1378ed0a8b3389c7e782731eb1515e5a3944f16511ec62eb87b0965f0e841c78b2e950b0d3c5425455868a0d3c55d5453802e009406e54518bae21daa27c38f21e5511e5ba8bf91866096c89154318e1a1c1c3774d518a32161c6a854198416080c5684aed969e2bb439483caa5574aaca23834f15712fae27094189663080c0fe8a8696470f143f087d90f122cc43e68729164633948c5818b17d5506638b860f0c2642247d3847101ba4cd400a9418a85f50c4a17544da07e1e64428544b8e5a0f3255ac345069e2ad2a18c34f28612f160c5818917892fde5fb8b4080df01bc0bc5449a6f6446688c862497bf2f7c1a18af4a843089412b53f781863812472c34f068a23921fec4fb07f945c61d08b2d871e2cb2897c45b023d439638387110d4541de2b391928c471cb43118c41a24a44e25edc6ed061d2f1e06480cf20712d6e1a893d9225d2d4e877907721b10ff627b83fc8a2b07840f7811e87fb0ac415585b50bde15741fe821301120d7412b94210309)) (q (ReplayFast.packedGroup 6 0x579e22d80dca29324bc8a488d083db07b438c55e5895a25faaf1c679066957863f987e723f9577e0ce8380abbb003c402842eabb703a4aed89712b3224faaedc0e701e222c4ae38970abb31d9c96f555b85860cd4199870b2ab54c9e2a99326abaf17fc2fe95d5929656644ee52ffa5fe01daa20c5692881574e351870b0ddd4cce104872f0a3220d43f1882f0bea20a485095d300ce5754adc872f004e14fc1ec82ad04ce52e4aeb894f13864ccc96f55d7804e14fc13383d9240e575c999c2732665575e4a382732245575610483d90b4a108403395d38fca56e4156888b129d574644589f8ab9f117427e80d4ab9b17fc5b955cb804e14fcae4c2672341571e1ec83db284d544e1ed9512ab8b082408655c383d2078c0e651c98412472428c55c18bfe20e2adfc20924cd56f69e79006ab770f641ed8ff51fb611147ff55b987b20f6caca55b781161082adac5ef200d56ce210896aab631404282850713e223cc25189eaab5f0f6c4d29167139156b61ec815102a656ae4cc95a996ba27f2ad3c8b516ba2322ad2c8d3117a161c462802100320f647fe92bd07da023c24e88c8ab470f6421055a1ab42285c3958a1cab431c943938a14ab3f24445ae8922ab3b17f4933509d84124272acdc5f5105e444aaccc61707b20f6c0808476ab2f0f641ed860d08ed420e397920921065382acac60d08dd564e3868476a0a704048295535858654d2a94c5572a5156462e99266ab1f4d4c1874ebb841a47b272dcfaf1dde0bc47e84e3d9cd63b441808fd69c6338c417e8e5a9c633aec71e82e91c613aee17382ff1d75563637386e10e31562e22a87aaab130e649f755878aee1a0c92d55858dc6316aac1c393244542a60ff90a8ab031cc4351557f8aee19dc92d556b8c1a523a719ce332ad516d62da85b70e314ee60a8834723f14da6a0293b8948b0e84522432b86564da2abcc4451f4955deabb83432af155f605580ad0b8d518ea31957ba8ca3b6c2a48ed8aaf30cfc556557797020d2455d4d0387c2159c68155758aee19dc2065547aa8e3892ab9c455087d326e22c8c9aa4af38e41738eb69a27155c2a68fb4858318fc16044c98a9a159c973446388aa495a227c55b1a250fce7e690130da640420dbc60d285103be07b950e81db10940c588590186132437d86af0d66113c0db845108f6119c2318553007e03b407783f2a37703a489491bb222555c6a438eccaadf13dc1de556d84124e7215fc63f05c60afa947c683251d55ae7bb8edcaad315ec1249071048d435686a858eaacf02cc2e28266a94314dc29785a89ed7133ca5045cd8aa218f42e6945a9cb7396c17582fb1ed5396e73682e51cb555960fe956528950d6e33c835aaacb1f843b3820701d202ec0865149840e0e8405d9148aac744dc085518d83f602f48c6513f872244fa93fc34328e1469613180fb24fd466e1a191a484671efc10f863f024a1e5439f8233254d1436286919aaac3193416c555f81863392927c63d024e493a7d3c217015211cc38b86131f4d55769c88afaa38701d494b91c28217042c0e88110a99b1c943ee87df10d62134a6686948f0305443c0555b83ce0e12aacc7232aaf062c672555581d24892aa9c4251041445e10380e9222e4ac2410c51910421332aa8c5c90ddd553e2a684171931446688c9112aa9b425c8cc51338e5644ca9fcc26301564fe2828c5ff20a123c6309925a91df23c4477802aaa970944aa4c24b23a92a9e55393e115c52a9e1a5834f154d42f610190bca17342e477355479fce112c80855458b7210faaa1c5990b3e1512aa0c5410a6617caa22ce05288a3e4aa9fc53b0a6616a2a9ec27f1b953dde7198f7705d639daa35c54d28d554ee2258eecaa73175c2ec8c46aa6f14d429685a8a97f089ca5f53658782057c9b295358cf20cda162c2c506653d360cc81cc9bdf37bc7a68edb04de38623a1c743047154ce2b3858caa6340fc11a552f82322972a96c203040e28ca15fc5670626163c420903f0f7e08ec00482beaa57088404b873eaa5347f4882945a98ef156463b945aa737157431985eca16f1c8c1a590b70fba4e6c3ed44838c7a120aa93d1132106512aa92c0e7238d18561e186150e31548e2f38638aa4315bc20254f5808653d2a8fc1a70d920e12a8ec1e908da1352a8dc20f215d54668bf83c8aa2f0fec3098474aa2b11bc238871103de1252a89c6bd09a9459e0d39166aa23172422e46c583d211c2360c6c10d8a1512a87c60d0f55543607b8474a9ef155ca7b550b8ada19ec2a25509824248faa83c62f0e31205e40b8860aa0b141c28180a10b6610baa81c2f90c55540630694ff8e6e18e22c4c5270b1153f60549072a9f711b49ff54f988b202a406c442b8a0e140c21554f787ce437423fc63d0a06141423f512d839644b2a7ac0a9005553ce28185050c7a0fa486e847ea9e3028c05487aa8857026421554ef8e762af2a76c02f00e9122628b8b8b09114236306908d23b549fe9f5927f0f5553ae1e086790e3132260598c88a6b3018ca7551bf8cee1a8a80ec017004a03627a5d01d048d38ce719830105da39427a3c41726b13b867a38f4b082a35ba76ad1bf1daa3b82a75c57b081146fe6ae8d550822355a758c379237d38ce71982ef1d6153a632682d2a9cf0c04833502da05a0dbaa72c6bf0711538e10390baa9c3) (q (ReplayFast.packedGroup 6 0x286c1ed85cd0bb203bc4f88425205e180c1d689b4800b00140c78193125e131c2718a06898f00140c98a1b142e1c7447d84c7142a0d3c29489e1040618841c583c90fb617649d1462193c20f6c2e680ef13e21094301c9e1143614c429f83db0be617641d18fca8b9b234421489e1233a286a294c0050326063c27c892e898f00140c98a17092a063c4978a1b0e3a13e423389e0892b0f64335866d2b55119e35585030ba657ec41b883b109e119c4f89599245a2562233c80f0fae1094a4c909a8327063c1ec83db0326119c24a84ab09de24dc48c89330b0e135c2758927123a509c3108920892b12ac0c78467004200641ec92cd011e13bc95e89188907141428189fa88cf12acadc83d907b613bc27589211232247426b8497124e447c49143f187da367a0c9c18f09de24ea0c7c0050356064c50d84eb031e27a20c9c00503260fc447d8a1713c2131c468848312b2571c4f880f10c0a119a241c4c711a21c741d284950fb6212c1578a15090617543c344c7ab5a0f6421484670dfa0e941a7933b22de15fc03380710842272a24ac34f1a95119e233848389be281a233c71d03f256b41ec85030d56062c0ee906b1076266433595a8885303a407395f887e3064c24b84ab09d600a401080270032279447789c11a2a277a1f7c44303560f6c9dd95ff09fd064e0d5818f888614c429f83db0be656f2002d60b230a0012037c0e7119901ae1ec899116ba27aa006c3d92b4d0016b058721005200840138019000a237427c84e311de23e4355800d11e6109428988291016207c8cc909b11c2075c8a188fd00d60abc452406b8e42144c41588072065003648085010a8614c429f853907b20f6c00684992b8e23d4452866b041214640358828801b2404288850107b20f6c25e8b5d0a26239c414882f0cda17d441b85f708ee038407b88a5041202fc0864005ac161c841ec83db040a001449b84f909c614644f28a0d105a20a4355877b0f92202c0068a0116ba12644cf89d300de27d40c7959708ee28742fb9590831f0f645ae899f01ee2354a17882480df054444f8205079e554c8cc842503ae063c0c9846508ce0fbc1f886fd06860c840378742801b081439085191052202c3558153001a1bf4338899f085227d4aa98425293110a610285012b32571c4af88d501ce1d440ca89bd075a0b0c0a6c351061100362888485097a1c8428c882d10361aac414850107b20f6c2438479001a27d4035d603106d003620782db084a0f6c8048e8117ee3f82002c0050ef620b49954005840a582c390851105b60f3c1ec83db00d62d741a78495097a13e4271840f0a3220b4414886b103e001433386690cd6226c4ef89fb001a1a4c32a814d23f205dc01884830eda1dcc3a087950fda10a41f392411fb1120e0a3906d031e4322006c3d916ba19ac4ef86f9040a1c8428c882b10961a242ec86d4800b08143908519105a21ac40d83d916ba0f6c34a8483000a003410f8223113a226c44c815324ba48748fc81470eda1dcc3a087ed190221b42128f6d1e3a0c8c7c844838e42081428c882d10d61a4432a86530d2a20a440f881b079e120c37d8563029a47e40bb80310a52480c4ef89fb2192131c091842921d2051a294c0310ac6049c836876d0e82204c3ca84810c02320490e414d879e07540a9814d13be27ec864909b090210a429444838e42081428c882d10d61a44414881b106214042e68641090605e40a986028c83081439085191052140492e8603a64a27ea2e6d2030b9a27ea241c0311062049c836876d1026120c2e6c6ab1075125610287210a220f64acf892302a647e403384bd089b1464416886b24261a52035d42f040a1c8428083cf07b21464416882910d601ac40f93b902f2244444a814b03aa054c0a684f909c6264c4c78997092a1aac84d90c90cca20dc21486410d221a542b184810caa14a2035c2050e42140416d83cf0f9201ac320844d02a219b49c19367216605dc3488223024a152c2b3804b006241b43b6903f0f7e1e5428c8f7b248a20a43019228889b1c8403586411036081416d83cf1222225427c84e30a32263c4cb882b100e22440938031028e1db43b9877510261fb44308481243a47dca698565254a19542e692a90899190632086530d21224610287210a3220a440f83d907b605dc92e814b03aa264c84d8499092a10944c68711132201c423b80f7116901ae3e4881b040a0b6c1ec920300d605dc0a88993093239c473e8413131901ae10287210a020f3c0188519105220d4b068123028e1db43df88911fba06540c99245112a264c39f849900d62632922c66d27060b043484891879e0f6c8b384e3122a22444888191248a42cab06c81f00620f6c8648fdd22ce138c48a959f122248a434a93830f0242cc1478563024a012411c81470eea1ea27eec3d913f6265c24c93671392105420b8fdcac17241451294cb840a1c9c28c88350fc6532aacfc3d90cd619b4acf56098b46095a899d13310a9581e3978723143558161d29558a56b4ad446456038bee11bab00c0f708ed57fe8b389b4abfb1cb431455fb8bfa17fcafcc9f12b322562aeac0e901ce5752afbc5fd25f957d62778936abe7099c1c055f1abe213e427d89e8abe3247427b893aabdf0f641ed8470abdb17fc4f955eb874250aa36cc6ab0e461b62af4c0bb19c9) (ReplayFast.packedGroup 6 0x281c320816b0d9a0f641ed813b12fe0ff403784f713e227841f684251fee3fe473c8fd908f211ec01f83dd21f904ee1a5866b07b224bca19857f01124af209bc04f000a04dc0dc813b074e13ec48643a78e4e144c41a87e304160d2c1e6413b8e4e144c41a87e309c204ec9f1897682771c9c2899363074e24fcacc89710276109432a43a784161c9c1ec8467098e25c48208d51130506e609b8727096613844b589c909f624641d384f7138104ee414880b105a206c0dc41378e4e138427d83fd0416144c27b84b3105a20a440d880b00de04dc09d80ed1242246421281b9a6fe0fb40ec8464827701bc39389c913da131c23489550bfa0ab4505413780de1c9c4ee89c1098e11a44a585fd055a278a076c3a1276901be1ec83db2c01013e00284e100520084013801907b20f6c1e48641009e238c47c88dd026e202c40f866711f607fc037882b0f0a201c09d83fd037223bc076960111e503b644783cf01d906e627b80048277237445280bb09c223e446e83a1253904de002882900de13b447d406f8e4e4502027c641000a138409d892703f2013c41484e109da4e74503404f800a1384320813b124e07e433481530a0a1f1c40c804f0ea2061c0c489b1270e34244cb82b5068e4b3a027d21d24060014270813b113a190449383c90cd6141424286cd01c206e45038727097a103c995883100de27b423080e910762334322834f0116485409b804e80df5664ae3806f12a906e627083d907b612ac4e4938908e227b20c7c92f11a2062c2148750827704ec00281530c8214140dc818f09da13dc49788d113c2062c214878f0f0a0e8490f41b9827600140a986410cd614c429f83db069e1ca410184ed09ee24bc4f095c713e210940dc82af142a4f3c2f780c30bae38820dcc95929920f3209dc66b090a0f642888727040a04ec25e808b069e113209dc5110cd219041e48485000a04ec20784bc827708140a98505273a04ec41687c9105222a40dc87510d1303a407389212b3224220dcc187032a24546849387056a4e0c488413b840a4e74416881b240611ec23c872702a6062c4418205273a20b440d921d09ee1b34344888d069e013e027820502a60f3c0dc90eb286e04ec2a5867126361982344c205273a20b440d921d009e20bc2fa87270d9a575407480bd10f61a248758671286d1a260b8810a8ce3152c3fb88528cd3054c32083c9000a1384486866912ee22c4333897f0e4e576c441466987921904486815303f2199c4bf91a70e4e224c00286cd079e571c4b89021037243aca1b813b026e138431e854b12ee198498d88828ccf13b4002465589ee25ba320c4fb00091886acc88f28a534b3495e43c9879200140148021004e006427d84ed09ee138446e88fb11de23e439383a7874e44aa1e4c153069a19ac0028729040619241e48529211d17364d28071117114a61a6877b10d605dc17f86908793080c394834d07921f8441884fb09da445449742e9811e4af20dcc20502ee1dec416939c831f07e410088a8800b00140c78987144a0ba4482834d0e5206e4101839b12760f243f0883109de445450d42e9831e0014512898706961ca424e8a030cd60f6425784b31436276c10590190a2643ac930882d05fe0ba43e491b513460d5ca168e5e88cf0f642ff8605130641044b843b9ab72260a0c7c005031e0ee440488e304064eb43f08831222a25fc277890d0956125c4b58d1512e50ee6002818f0e4640841d183b9120247bc3f08831037257d488a8a1687731c8c1dc83ef295a4cb21f7c5430a6214fc29c83d90cd619b447a8b5d11cd0ee632b8723194a1be4698418f8746063a0c9c24704ad063e39180050a8612bc01483db031e459c27182d70772064c16e833d078e1f843c484df21e627841f7892e832725fc89d890c831f00148798a1712fe281c24a834b0cae1b64434932c800b0014257818f1746064a20cc72129be538a0c9c18f0416001425989db093a280c512835d031e106451092cd0b0e064c29488d920a246ec3014419800a119c49d820d144a1274501866b031e1c9c25989db0b9a4c5c28c8529068a20b441788d913461ff42fa904f00ce10643f2860393f256644b145cd88ce24ec00284b313b60d741ec857f27520014106818f144a1c9c294834511b2268c902904f105e019c2fa87e5055a258a233c0050966276c24e8a03144a0d740c783d90b9a4e9c23345cd831e289439380050a52236490288350fc64b6c9998a208a5328941098089209e0d144d144c78c0a4f92233c66b26290e661a2927283270f649d4418f831e24bc50d83ab000a12cc4e5818f125e286c50b871d03260e640fe94351332413c033808922910e6610988d1125e286c38e83db073226d48b38a07031657a21ccc8d10e3a0624af44193925e286c38e849d13fa161c50a8399136a064c0c48466873324bc1ed9167140e062caf482b111a1064e0b58a1b0e3a24bc4da83992b7256c44f8835d03121ab41ec83ed03261a2c1dd8f8688cf084caf488d0831f063c50b4193832628541ae89b5092a119c34883451332413c033808911a20ab44ac86050fca1da43804467892a21bc433881d0f9a20dc9bf93cb06da18140a58999056a256411e833283271254afd85870d19063e50d84e3140e125438e84f913c2063c2338a14831f13e42718a0713c2))))) (q (q (q (ReplayFast.packedGroup 6 0x8f412b4477800a20c44079113225225fc25b896a854b0a5c23c8349067a0a9400282c32bc608bc33c93f50772581c23b920510524284884841912c511de002867927ea581c16195e3045e256450d910921421f64a7143b9895a0012152c005127e0a9439795e4854b00141ed916707b22d74241897302a625dc33c83b90316243423b91230f7a20c41524477800a09648d08477105e0a9223bc987101a11dc20c897e88ef001439c86a3096e168c4b5912913050ee610180050ea220a4152d2052bc90a5e23c8349067a11ec1ed83d9054a24fc4b886c507720f645ae897302a60f6c8b38483000a57bc0f78467045e11dc3ec90a12c060a5a1dcc72d077111de1ed916712ee0414101816b000a0084298853f003252e423b87bd106207740c5890d2b72260c889897f09e612dc27a896f0bd6023c4b58071212511de1c5829104b243441d18986854b001401383d907b654d416181e703de578c29482a508ed14a600282c32a6a079c0a5867927ea0f6c8b383d916ba120c10180270a7e27b44fc84c1124213161d695f28983062c674447b800a5664260447986920d0c19e800508f2566423d80e91322130624a897088f70d0c1a4847908f60aac45a447b86860d2423c833d000a11ec24ac2c3047a578a23dc343069211e415588b088f30f6c19e800507b211a433c847b08f24fd449f88b101e2509c4b8447b81c20014013853f07b20f6c07380e9127e253ca9a82c3098911e623480e1067a11ec23c9597056222b407888c488f311a4070833d000a009c29f83d907b611e426088ad116254d41618495098b079c23b870d2295130600295c7092a12b44ac4495800a03c425689f088f700140138963130e23640789535058627e40f384952bc511e6234833d000a009c23d847913062574a9a82c301e2079caf189f3092b01bc152c70d054a0e2223dc0050cf203841ec83db115a22c487980f107162314ac993f288f3571c0769115105e2134959446987b20f6c4a080e701e222d4a13899088cf19e419c4465806a4bfa230c6a90d4e1e5a226c66d068a1a42212c6bf27b50fbe1ec89ad16ba262a1eec18b0742557a0e7c1cf205903b607695ed129d0f264c185fd12e10e9e101944a87331c9467242afa8de521209dc2092ada02fc8d8413787b256da076c5fd0c0a2572027c5c9177d00160278667142e1cbc28988350fc6082c1e5804f000a0e8427d8936809f04dc24e866701da013c00282af119249cc1a5897309f604ea157c2af026e0c261098357011252c2157c04f0cce03b409b849d0732264a0c7c98d00e222d209bc18f0932001415784f707b2063c1ed951516ba199c07684e1061215fc15887270042006404783a7105a21ac1e48137277a239a09bc3db26ce265c45a8991131e01c409b43c991da4d9c4c643098cce0f640c783db2a2a001415784f70c362d74076872709c2008400c82b1011e0e9c95e882d105223b44e4898d13862704435880b068e19b49be936723ea4664348854b26810abe1ec818f16ba199c076804f000a13841ed8309259a54541e481050e4e144c393850109c20f641ed882d10521dec1ee92bd00ce0abc47c83ef11fa23cc2c385fd201a40142608836855f13841ed93b9132e266c4c882af09ee263a1eec829101620b4435872711da26344e18151068e4d9c8fa925500621f2c921916a87931c9c280802100320f6404783a72b4a4af4414820911da27444e4898d1386202c0a8866d0bfa03a43a884c5106d0e9e995956d11490c2624c818f8cce03b4393804f000a13842a185310a7e14e41ec88f513f608140c789ff061212f427b842113be15fc995882b100e0f244f585fd084a46f41d385c92bed0e9e1ed83d9084215fc1e489eb084a3f8420790072b76424c05a804d074e173c64c43c987b20f6cacc942712a2414446443a788a210944f595992b8e4ad44a84309809e199c00284f713be12f420f8067009e063c4ff866701da14fc29c85310a8623d4102800509c227ec1ec83db265647d441785f5055e01aca13847122362322157d32b1052202c2129143200a07648889008831f199c076853f0a72013c298854311ea081400284e113f6226c39383cf07b20f6c0c784f72b72277c4f584250a3213ec7fa8fe11052248c25e841f103e21648028e810d661abc0dcc54d254a159484a418f8cce12f41ec85a5084104de2128da681db013c00283d9092a27f45ae849d133223ec1a380ed031e568450a84fb125e06e43be886f0d2a161c09b41b9893a23ec0fc83d916ba26640a8817900ce126429489ca831f080c1ed80ef13e20d1c0a884e1140e140c0c782af12b203c43a8818b032a24bcae589b4831f1f6427d95eb125d03b624e88fb07b22d744cc834702a2138450388d1040203b43bc8825026f12644e540ed91a210a428187c70ea2063c9678195056a34b44da404f800a13841ec83db009e12bc0768a07026e13dcadc89e113e210947fa83ed0966272a09bc005009e12bc0768a152bf656842708a070cd614141ed84b313964b342c39005201a130482640ed800a13dc09b800509c213ec09d83a712de25dc076890c82771c9c90288350fc6420c840834522620cf41c583a1061224541618910826f04dc00284e1119a13ec27b88a901da230209bc04f096612bc09b89cb026e0014270804f095e) (ReplayFast.packedGroup 6 0x14010801907b2063c1b685a304d60ba21b6c18f00de001425c8297801a229448288fd040e0e8c2ea94a907de23ca0c7c005094201bc0ba800d0a8614c429f85392b8e09ac47988f5120a0e8c15888fd0bfa1754959947310aa07449df406f8772063c037800502ea003414b88a511a6234425495b904161cbc46488c5098e0ab4456429780de003414b82b111f90a5e15880050952571c0378175142a27cc15589ff04161cbc263895c831f0ee4103806f031e0a5c50a90e3074213f44994297831e04142f383c8831f04140ba840f000a008400c818f077201bc14b89e32666278214bc10502ea00141ec82970b464af214bc019004e0364298853f07b656d20c7c4b5011d01be03783b9040e1cb40c7920921c620bc41a884d0fc60db41f885c9245a189c27e82972b320e8449043f1820a0f221f7d59905650f26013801907b6573a1b6d209105e17d410390e3020a186c29880270a7e00641ed80d90bde401caeb95d524ce09fc086406f877201ba152c5ff2a9a2c82135c4b9000901be037818f801a044447d406f8c36082c8718ba907360e840c782ab0e5a144c41a87e30416438c1c580050e62009c29f826700de468435f82970bfe5544933406f841605d4006800511d625144b484a907fa26b403784c71355063e013853f031e22e4ae488a8831f56640ba800d000a229446288d111a612a4a688517119222d45c5916482eb003423b813791da044625a8004801b0ee409b800d02ea08141a18ba9131500360c7833d001a11dc002811107b219e409b826b2b020aac95e94b4852f4b6c484426b801a063c19e8137040609ac2bf8517105e213439682ab21c618a41c785ff128909ae39689b52bf609ac2bf838f1a660f2a135c0050cf256041558a1b072e25620c7c33d000a063c33c826b03662852135c18f08ee003419e8205000a19e40d989d107b22d744ff872f07b60aac4ae84c7284e27ca0d9c7370b461a8a0c7c00d06860a920bac343133104460068137004e14fc08c82ab056209ac035c5310a7e52042f784f70bd9003623b8137067a0014013853f07b60f241a1800d02de063c11e82ad08ce578c0f381ef056a09a4154870d09aa1734101806b11a61cb41c788cd23be41fa035c2032b3201c44e189d108f6141c074872d03ba1f84a70400d840656641ec8469022200340d983ef00d62d740ba41b3ab3226b44f582ad13fe1cb48af94e0822311a4acc8111117226ac15683ed222e26e2088c469040656640888991116a05d60748297021d0446acc8021003205ac04780050a8600a411e82ad08ce578c0f381e1056a0b5c08883d907e22312088c153040656642948819022217d43ef838f079644e4379931313e5044629487cd04065664087811101d227cc0d981750ef61f74416913f227248243448393085213d44fc41b3816a03a40eb82032b320db434481b3241a41fc4fc84e113d90db60e6838b07660db435695d08a53080cacc875f0fb2043c08880e9016a27cc89f913925461a22234c2032b320f644d2898d117a270c5ae850701d2271423d85ce879304dc1ec83c916ba11a429489a5117a251c4e2847b0402039c28285cf82a61e32294c46907b20f241888027026e14fc1358021003205ac047833d000a0f3c1ed8529049a578c2e78d631b2e36446c98d6f1aaa367410f80510ad208ec31e85b30ab21e4a2e7c543026e00a416b82db07b2173c6d28d611ad61904a2045cf8a8604dc01482d705b6001434383d90aae173c32f85270c7a359c6d08d5b00a208ec320c1af1961173e42d8863207e1e846578d4d2882355a294c3d9004200640b582e8892b34e4676446988d222b4038894688d311a4010801902d6023c24a8071004e04dc29f826b1172096c12684c587b23d1c77044c1882e3d4224ac469045e05bc0b983d907922d7409b89a5117a2714073850508f607743de825b052111ee0ca81891392138c48c4469800a008400c816b011e0cf42348071128e11ec12b44838e6e0aca23dc57f0b4627448288479895a272a234c13702e2009c29f826b117222f445683d904b639242098e46879304dc1a1898b031e22d44a084690fca0a5e10180050ebe17d44179209133212844c9850502a61d440ca8189132e13744884137868611e409b8297116a0f244a083b913321cbc23b818f240a1d943f24477896200121e4d59913220f24156899a879322d410180050e5a0f244cc9205105e17d408784b1031d0f2645a80050942264c1e4911707da12dc4c643c9800a12dc0c74297868604dc1558941052e0a96158899a852f571c4c88203000a0a5c2568998852f1cb430288770a2e20a441a90a10fc6448c13a9138826f0d2414b82a51162571c45882ab12e20f645ae89731162080c002893f077225fc39784c712d6169c09b42a5800a0cf423c84ad000a0b0caf1823d2a6a079c33c93f507b6459c1528a11140e0f248c28926854b001433c93f50586578c11e953503ce052c1ed916707b22d742418203054a286c1e484c1125d0f26013853f09890a96002867927ea581c28980050586578c11e953503ce20d43f180270a7e099c1c0838b22610a5e00284790692080c0b5833d052e0a9424a845f020a00141ec8b5d004200644b982ad13060f24396847710aa18a42bf847b00ce023c08784b70bea25fc417920488f7)) (q (ReplayFast.packedGroup 6 0x1c8ca5c9145114d19161a1834511fd190611483048c4308a41864611845208941ac95e28c0708a4112822707060e04385938488ef3bf474982711e310f6e48980bb116d0e5671d82e11d710ba61ed82e9072a0aaca2788b7227a11da2e7cf3f04e23b322e6c5fd2b7d0e561ed92dd071e0e522d9c35106650e561ed82e9072a16cc1c58477055a26da2d9d0f307b50e5610490e3072a0e2c23b89a9044e16cc8d4827504f63a9a2d9c22704e609e475343db87b60ba41ca89ef055a284c15588cf0b660e2c1c78477136516ce10385fd044e5554a3b9472884f560c8c084268a8753941da453f8e46538a29cc7332a4514c675a8ec305c238da294c0b522b5144e2898931143e556450445138e5a175449c9557141d131e1c784c58742244a23dc207289511e62c394cc87b713ac1ed44778452089c1c0838303d21c34a5f4469840e52a2213c8cb004e22da1f7c39329710f6e17482ab05d2407415683ee872b040430b94be85d30e5417483db0396514a1cac2e9072a0fbe2a085330bde0fba1cac3db084e1bb41ca83ee884f0e54174822707b35504a40439585d20ac480e42e985d20e542788956872b0e541ec90e287df089ca4042e987b20ba4483896107b60eec013895307b21c8c0c595e911560e548c085d507dd0e56101820b072a237a174c4f305d10f6e012801707b6109caf38468884f109c1ed85330a8211a406882b10bdd11a61ec82272ae20f64706442787b60f6415988ab084e179c4a4901d017e3832213c3d9044e109c7668429a90e3832213c9610e4622aca7187e10ece0acc1ed954109e6255c31783d9016a1164903894d0f5603848ad43db87b20f6c76643f1856203521f7c2b112b50f6e1ec83db04e23f3a1edc2271e7e0f661c783a30736250c4b0836d12790f263568bbe877308a41854395895e255a013c1a7004d0db61148227075e43ba174d0f312ad0af630882a8852f1b7c37886dc84d70b341c442058f9248049c141738c7e104c2b48557006a0f44025821f05c60c4ca2087a90f4e1e943fc87590fde1f043cb9263192601d41f292a7057a180421380e902e605bc0c68810826f0e141c081118b864a4a076c5670a9e163a050c03f024e44741f3406fa4fa2e52035c633200d00a61cf8b4c804f08a411386c9071100863969062803300646c284151f79006620984111b150036101912111ed00160138021003211dc14b800502d6023c037826a800b11dc09b8027052e00a4396861b001a001403584b911a2081ca25915f07de27c2035c0290e5a186c00688a5040e512c159915f0c41009e0508029001a0014013853f07b20aac133806b0d4209441b0835906be0814471893f12ca1f7410185ff02a21dec0bc95b3005200341ec8ed5098a09c4a38406b804e14fc155826700521cb430d806b0afe0444ae380ed1a660816014872d014200341e3944b25b60e8c1c7820311d6238c48288dd0d7e531a035c06b000a568c25a806b0556095c81182050052186cae380ed0e5a0f6495e88ed128e276c10185d507461dfc8c095ae840b00140c7c6792b0101ae013853f0556099c014861b023201aa0bac55707cd028600284b50772028447d800d270102861dc8029001a1cb49c0839b040657ecad69473279a17542eb95f080df0ba4006800507b2019c95e86a1031e104c7c94029800a01bc2d18029001a0f649d48251257900a623b813708ee27441b68947005203840789597138500a623b83b91396140401480a112d605d44c6854305aa054410283c913b60fc448c8d2d07b60e544d243f1801a04f43b581870316544c4e443db88ee02844b58175131a150c01482d51a5a13a44d289c9032a4ebc8dc43c988ee0ee41e4436d88ee0fc2050c36d000a0d7c00683d9275202821e7ce0708223802050c477000a028425683c99746272a050c4770852225c002835f06da02840068d13004e14fc1e4826702ea008429c82470d0e0f3c1ec83db1e723eac7d48fa51f5e3e6c96b85b3247a18f48d943c981420db4002835f05b6003434383c91f62344c7da8beb001a218c3d08caf1d8d0f261e480a108ee10441f8c2ad13a10f26050836d000a0d7c16d800d0d0e0f647cf8f9d0a9a3e8c31e865b10ba200c2c583d9001a334476040a1814200141af800d06da11dc1ec82ad07910286013853f04ce00141af800d1e6e0fc41ed8f9101420f647c78175004214e41238f0d00a2087c1b68f970aca3e5423b8687079e006472e812708521644420873f00620ac46c08111011d10a6002835f001a0f641b693a887e30034002835f07b20db423b83c9a75227421b6c005001a168c256927d14290ba6006800507b24af43508d82852f003493e4175800a0d640ba426b88f200120c7c00d07b23e6a0bac06f000a19e40d9406f822223f4101800d077249dc50a400d82ea0034298853f07b201bc0c7826b0bda0a5c17483a321e623ec50a80890baa4d5a174c00d000a12d4482429784d601bc0c7960702ea001414b84a905d2286c46c8a03144246ec8cf860285d30e8c17494e30fc21f7c418884d24122854afd92b284d70ac40c7806f04d6286c99988d884d7063c1d1826b05d343cc468426b800a09ac254806f031e581c0ba94e30fc220c4407920913fa56e44f883ed22d60ab44ac426b831e01bc00688fb174624120c7c175081e) (q (ReplayFast.packedGroup 6 0x3bc1c582e90d5227bc391915d29721f643ed90a11096448c43d89b3004e281413b878690f7096c174486f86be0c2a354d13d01dd0c76437831d044e009400b80d529021bb4077431d90de0c7445381fd11ae03bc1c58025044e005c06a83bb004e232c3559153177d0c76437887b01de009400b80d50776009c354822722a60c744fb891f0e461e2a18ec22722a603bc1c582070d520c740c5918112711aa617480e701de0e2c50789250d2b1c8c430431d840e0ba4302850701de0e2c29985410d5224e439186550d561f843ec926f214220dc0a591230cca0c743bf86948d53081c17480e701de0e2c1148225044e02ec43096051be6471c6fc8de50e520c6c51186a90d2921ee1de80ee90ef08a473f486f844e13cc80e84f507b121a62ae85ec90cf01849624473a8fe11cc20e942688e703dca3f847311e211c232bc71f0cae0d2c36b917b1a85218605d915a90bb083486f81cc90b317f42eb947290ab0f5c62f484f81fe00aa41dc7230bb20e8c9ba4001800200240a248258d7a1bba408c1ff16e5164e83a94408b23164c2908590901b15cca6147fd849a0aa23fbc34b288648aa002c0052a851f5e00294f48d83001436047d3800a542a3e5c0051e991f1e00290a2833300140cc47bb800a455a3d2c00529a91e5e00294da8f270014a36478f800a2fe23c6c005178d1dfe0028b5a8efb00148154779800a506a3b6c00523fd1dae00292b68ed300149644751800a4842393c00521951c8600290f88df3001444246f3800a42d206fc00501bd1b7e00290388dbb001481b4161800a0582015c0050055151600285448db3115469546d58892112c78e46a9845208941aa95e28d2b03bc1c582e904b6262435483ad004e243c34a89948d8b09c413e8ddc8d5f1abc74d46b39b8e1abe13b8e8e8d5303bc4c483af13411a9e781826f1bcd1a8648b89c72c0a275a34ac1fd2c0a09dc8c04693840652221f1c03b07c507b60f581ec87df1c8c1f7468d8bfe57f2344c0f72b15199e1c58e308c93018cab446458416549a320c54f1939131e39484c68c474b54077426b834209aa310c55b28d518462a7929e8c1f082ca9642c582be0b12301c45b261d176e1d7947c8a27029c75840fd800a0a2c17480fc82130824084434186824cba0a7c223029d1336307950c898f0d3c32444c5869e4cea1f8c729278d0f6e1a7916e85730d0c91342b78e524ef214bc541044e4e6ca4042318aa6176a0a6c0f70f5503be0a684fb01dd08164728645133905360a682e9004a005c12d8205046209bc138829701aa383214bc2b10452089c07790ef12260ba4114822701de43bc8ac89b684633b34102c229044e03bc87782e904b613120e7c2e905160aca0a6c229044e03bc87784c71e7d03be1188205029a03bc0e782970bb2269c27990f313650a5e10282972a823f3a14bc231039e03bc102814d09e6139c4d989af041646020e7c20505d2089c12d8f3e81df08c4102814d05d20094113801701de244c12d86ad23c224c40e783f11bd9073e35687232b06073c5df40ef81de089c14b8ded09be514a14bc2e9029a45143ec87db0f9a460c42581fd046208141148025002e0a5c15b80d507b618848138966856f05341028bbf0df608c411485330a82089c15885ed136e3d0c7688f690c46514c08c82ed0afe0a362218aec81df05341028231051a0ba449289130d56096c8a8819523c21f543e987cd12621f5c3dd87d9099a448c32a842301de247a146c231040a05341748227051a26bc391825b27de511c13e8ea0851b062c102814d044e1c8c0fe828d19c908c6102814d0452089c01383810c0606741188995121e07f4aac828da8ea4602118c229044e0e040ce8231016a0a340a68723030e0e0c3528027040a339415b82b10a250ade3918bbf0db6082c101887f1256236c3f184b9078e0d1449a423184620a360a687230452089c1c083830d4a06741028025002e035432a8ded22fd08c610285330a82089c8c48f42840b0e8c0a6c229044e05341c783a1137e577c49c414d84620cf40a6835106ba0d7c4d089031446080ca1582050fb905361748229044e26140a689bf04b63ccc15b8ea0829b2614118833d029a235c11485330a82089c1c0819d030e24e40fe83c50fc21e241468f331d420ac417585ed036a02d47a1428d84620cf41748229044e0e040ce893903fa0f143ec87e1004e283c28186031342061c1c186a5029a235c146836114461ca433688370bfe0ac450f428d927207f44c282e9044a240c0a8813d03ba0a3471f423185d208a4113823104b626fc01383810c0606745078187134224e428181fd0c82261419f86670fc20f12118c229044a089c77e8f331e6a0c4c4d0861121da288c1a78902829b08a411889a1029a0ba41138689137e0e3c12d8ea104523ccc4c282b785da3d12118c2e9044e1a244df838f04b632ec75082291e66089477e820701ce228410d831304620c6c15b82b9078a3cd44c287e104a2094c1ae81dd1ada3d04481819100da49a49af4689840e0ba40738105045200941128227002e009c1c08603033a283c0c389a101aa24e428183a1017637846fb83130636339c1e24669931218444dd466785d208a41128227067e3d7c7858f3506360a340ee465ba26252e4467431d8fb242843f080e7040e434c18e81dc8cab) (ReplayFast.packedGroup 6 0x23660d181a10055124e2498bba91af02c421f48d58aba118a469c751023d23460f19172919f083c44948cd878605741069043030a02140cc48cba1c216ec22e48c98ab64dc2463c0fd0551231614c95669187152c81e48c1823a07d245fc557221922f617792e29173209c8628174916f02bc0fa4867a696300c2ec8c208edb0d443b643d987b2219a406c3d9101907ee1ec81fa916b0f64a7448b387b24da22dac3d90b6922c61ec8eba915f0f64ac6432b87b20caa456c3d920bd06061ec818091570f649fc48a987b2558230ac3d90c29229e1ec9364914b0f6495d48a387b25302450c3d92809227e1ec94c4913b0f647a5489b87b253aa44cc3d9257d225e1ec92d0912b0f64863464d87b21932449c3d923d922461ec917c80a70f64029457587b215d2379c3d90de5223e1ec907c8e330f6438c41f587b207d23fbc7330b46560438586750f4a1bba3b0d0551785142e1ec88670811142609181ad028d0f666468d1b024e33f401f8ca31a521d8463b86cd19fa156c3b085090a160f6483384430fed22360e592e090ef12c44044875801241923fbc1ab09fd1ee601991928f0b103c22746958aae1a523b0cc8d1a520c0465146f589f20ef2354c02304d11a5617791028cd3105c227465b8036476a32ac55b05ea0f622d9c54d219914e6259836289cf166c2a24427806631da1ecd37122f232c21b6d06f007e31ba1b5ccb10ab645e49b8431d841619ac3fb431b86862f4a18bc0a7055a098a18ac4b516950abe29e852f0bdd0a060088cbe809f013c31c421b855e3bf46f0826f1d2507ee31a9506839f177c2f2854483770714830419585f205c4927419185b20b541818d10831b115c98741079a220096ab39166802f21dc077838b05d2073c00b88d7115e0db41d988b7114e07f40c480250faa1f848938b98804b005c43b88af04521e24012830a804f1e645ba402590ee005c45780ef039e235c1d988a706da22dc0c481fd071606ec00b8877115e073c46b836d116e03bc1c583b3114e0ba40fe833d078a1f643e691511196009407081fb0516030c45f90310565009643b8017115e03bc0e788d70766229c1b688b703120ba412d81fd07160f64012833d06ba0d441e288a311661f640a890a103ba1bfc14a4025802e21dc45780ef039e235c1d988a706da22dc0c483d905d2096c0fe8229044a089c01288b3004e3be46598f31062e0772013c225044e009c0ee831b062a3bea013c225044e32b41898cb6804b005c43b88af01de073c46b83b3114e0db445b818907b207f41148225251e0ccc463814b0a0a077200bc1cf10ee07ec00b898501de007c01285410a76041c39687290e5e2604404897b0c1a168c27a8539076a1ee4013843e820f03bc1c58229044e52e43ec87cd020e242c1da94e5030e57a2083c2e901ce03bc1c583b112ce45444ba84e522d225b200bc2e901ce03bc1c5810706da0ecc00b8913031a52e43ec87cd22a2249427291691235063607783b30e521cbc49a84ad125504a612d80e70f7a1f8410d4017820e0db41038017031a04a43f0418d81de0e2ca5c9131078a1ca44d989bb0cd212e41a188e8825302ecaec82e8802f02ec43b80ef020e0ecc012801701aa081c17480e7071608a4113825b0312475c6e48de918e20f642aa87890ece07740da8875025205b491f4107840e073c174828b01de041c4df8027075a0acc5078939031602ec28182e901ce03bc1c5818d10ea019c0c887e10f1207740da92ad02da0c7450c419181de0e2c11294b9078a1ca419e9609144506365078939017603bc1c587610bea1e143ef92ad2972286439484ad1445041e0e7887705d2039c12d836b031206440ca818d1272283c083875f0bea42843ef821b852a1bd4a70410781de0ba412d88a101ce0e2c10d84dd143244c43ec87db21421ecc148842723ae041c140803300962232213c0bf09ce279a1b5c2e904b6039c11383d9198608a411281dd02960dac2d989a086d70894113836b02a20c5418d890306ba3bea1ecc2e904b603bc1c587bd0faa0a5437d8b9886d703bc1c58229044a089c1b58ef90faa07740a8831712060d7479841cf87b2073c3668655117e109c80e888e884f195445f872301de0e2c467865b04161f6c42585d9084d19563548877115e1c8c0fd80ef071608a427984d90e76195446587db0d56212c44843d991260f6434a84e701de0e2c44a90f314092256103872301de0e2c8c080ef07160ba4113947722b91a5644980ef07161a54879892a8d2b0ba407380ef07161a52449c4eb07b1224636d85c9157a094c185488faa8203bc0128541200e10fc01384dd07750f663668227203a0f62446c74d0f3e2dd2442c40b2579220e3b3810c90ff09dc77b487b816a52022c9c80318fe0c442c947b988de12dc250840a8f0f10fc3d546f19052444a2c9c58f18ae01da28cc15102a6164a18ec4af120507ee37885190f0e0c74077838b21e60ba4077838b136624ac05d802703f6461c502876103162c5a378c31d0d531aa4467451990f61e1c18e80ef07160ba445388c3119e07fc0c4825b22461ef43dc88310f9e2e64378851890f71e1c18e82e90d5227bc495825b03f602ec8919175230d1e1e18e80ef07161e1c87988ce8f0f03bc17487870d5228644f783b11366096c89187b909d21f3c8a88a048f0f)))) (q (q (ReplayFast.packedGroup 6 0x1e363c6851499e32cc45df4ceda11a476c00d840c99670ef41dd8337196533a627584bc8cff19fc2be4ce7a172374a668c3bf03e93296652827b194a09c47a04c7198e2357a039c03300e5333638487170c712f665ec8e9a998f159c99f8c7e97f32fe4138827b1df931c66388d7698af315c138827b1e7d32fe79a8ebd04e23e2a353c6a71d3532ee3828ccc996f0eec1de8cb385860e22657c27104fa37d2656ccad1a9e09d46a94cad84e209ec6b64ca5a94a3aaa651c1bf06e60eea649ce271dda09e47e74c9191b20eea646cdd304f63832640cfff1fd21044808419580620652638c26d1b1931be2ad934298bf3d641368fce98b3239c7434c579d4e09d47664bff877a0eec18186c897f33a3c13a8e9297e73cec1368f8a97b33c0c1368f1897a70bdc8c54bcf9e923b5c1388fe8978f35cc1388d58977709f470d4ba98b86099250ec3a114392e66026804b1e292e2e0758b8b198e32a25c5c27704fa32425b9d27d173d2d9e2e1871896b709e47044b4d84f609f46fe4b3384fa3e62590cec31c0a09f47d64b17a1e62e52576cdd704ee3aaa487c3d9121e07d255ac927237e227a522cfd71f7e39ac34a8f68944b1fc41f34a23a8f2288c13b94949447372c1388dea944343cc6004a1f8ada1a1250ec38f07462cca50dc2431425286613282630a6a4fb250bc3a3071e2fca506ca0d15aa0d145594a158c9a0c32509c5dd0bc6037c4db4a118cee05a2507cce5162528361a1834f179d282ea098aca863b2ffc6038b8f180a0c746004a0995ae2a1cb028ace940f49f46004a05956a49d248fc91f11e323c417b8e8885c30b8417182f91ca90b8674482e11efd280e33e9160940329a415c8a5a93ff0d7418544d9815e4c62220c4d9088127f61b882d30a7a4aba4fdc1e503e206124fcc0af04d127de2ae89dc93eb15742f749f3819e03243c9499b87121b0c4cd49f19c6a38cc66e931f1c6a38cc2098cdc93df1574a6e94a70dd21b8c451414382e2050a4f6c1711d0d27ae16183ba93d30c0c09a46c78d861b1c00249a7877e1c64447c88f134d1f4e2e387d28f873ae477b8ef125121f0c91c496792ce22aa4f3cf930d163faa33dc7330cf61c624f2c90925e9278e7308fa91f5e3e4c4f0d06f13bf437493849dd8b6a17b24edd0fb0d4619e412347c7818e1f1a4ebd567200d271e2e189c693a704c446f46c98d924d1a4e8c5b50d95272e2a085330bd925d600d89749393123425e472187b2103233dc80d081619ec39049c786f209924e2c4350f55270e3409585081127061ec840a937f1c2c1ba833a937b12642064539896214e24cbc6e5132d26ee2a790649373177439985e30dc626de33e8718866f1c2c1ba833686ab0d5435149b587760ff41da49b387b2101a4d8c37120e126be8b384fe930b3b244c28e6286a70d4c8b049ad9ba6113c70a49ab86ba23424d4c5b7134f1b0c2a249a58a1a19fc2a249a39ca638cc943859093433dd41758e74933f4a5c03b499d84be00aa4cdc6c70a89260613485351301266680a868b2021265e3758718932b072428e82189327072c83049918bb247ca4c7c377037e0eea340c80d081119f6340867d0a89263614582e90786097c1bb86dd03e9262e24690f693131264342498784d214f416c45c18b821c624c2c2eb1ec5260e9a990ce930314f4342497f9d7e3b1c2088ec092f7386c70a84111c4925de7198cdd082e394a4bac02302d125ce255873c92e31bb41de496f892212f24b6c71907121934342496b86ee0ed24b4c377015e4a024b3c37703e92596248816892c71b8c374871892c306041b1895f8d361a7c38c495d8c9e1b2a4adc3fd27b9124e030849292b302ac0814957a3aa12f24aac20d0399254e5b38343153d243601d890c92a31a2c7e0494f99f2316420b8cf0929b3eec7e684111f851df6077877d070d252e7a78f569293400c7ef8d9b0822368a260cee1129213046b849498822104c6ba49478be61ae42a24919818602fc51e4019803224647dc4945a732381215fc68b0a960afa4a1c5b5115e17ca4a0c48f084124fe34288ae927b4174803493b925e1c2cac04939814e04dc13149378cf21a8a483c9071c1d24d611780570c9a0cb42da8544926702949e14931845e015c0fa86df113924be39886ee9257126c68549278e161c0c351492587460e845a14579838e07040fa44bb892215e4198816909761a12491c3a3148912fe01a804b097d2486293858c923f23c471b4415882a4dba290c3a1167d12fe03a93010eaa148425f491d82d207d248dc12729cd24667e284171b0d245e180844e922b19048c885909227159448648e191c23f42488cfc31b12104c7dd46f38f2e1bca458c6dd1161243e2478406921b1534973490b8602384a321c04b0ace190a484c17b02fe07d2483c68b1c25241654b834f16dd240e45080d89203556ca2b48ff833207d247ec11b022607d22aac5551bb215246eb45558a9e155471548fb868a202247cc3bd269e0c2a47ac047011d23ce098816891e30bd417c8eee91df4e44a11955c91db0d0c5ec48eb88ce0ce42b685a891d31cec25e48e78ab234ba472c3451795238e31e923291c30c0473348df8c9a0b5246dc8db11be38741378f5291bf09c413e8df089cb13940d448dd91ba0bd416f8e5491bb39841758f6091b7374477182771d49) (ReplayFast.packedGroup 6 0x35b673c8d6c96cf494c5b392ae971729a41a78a2c92df02ec5424895815a10fa3ddc2571f463e743dd82ad12ae18cca40956700d6117450247bb9f3a255c1588f9d1f4618c431982ad0b3a165c31b8a0d097a3ec48e9896f16460ac42cb859d0c6618dc3188017091a269c5c588950f76072c1dd4fb1861e2a8a7d1c2571f3a18cc7d19497097a12144f14fa39f3a18c431b8633055a16742cb8fa30562474c799896f897a0ac400b92532492559c4d3896f091a259c237940313253e8e3198b5b055a18cc7ce84bd090a559c6e489e29f3f0dac7614f97815a07d2614c44f1d851fae7cb83490fd52ea605f80c321e629024d7c2ad2acd1e0e3c18c2889ab15f44d341a589aa13fc4d781a504c513564d78ba909a93e762d282569f2f20241a78aaa8fd70d2c57b42318fd608c274fc44f1fd11f4e1dd87d3134d32fe7c98ccb1d852d6e5ad8e9f197d3e5656c916b15313e4627b83ba9acf359c1874f8fa1ae16326e4cdc91f251f4e4f5830b2b1e0b2c3e98a1e9f0f170c3654f67a6b23d9a7bfc13105a93de622d80da85db0bb47b04019929209ec00c4ef18ade2702754cbf1289e306a6eacea91baa09dc7784f6d9ae209927b4c67d06713d9e8ea8405259615dc19c4f65991e4f4c1544f63990a4bcc3d480bf25f506be0d78c849eb3185c7ac46778cee102a7afcc0b1846306c53491cd16813d6608082a89ea7463c2a24ac787460e3c5634ead8e3220343424ddb8cfa0cd243fcddb10fe3ab274fc27504f63a7a6fecae10baa2b925f9c5d515fd2d6e5f98ec88cc7198c6fe8b5b1d913d4656985d515ad3d3e09882d8969b029c06e46639bfa2d34a9e465dab1e4aba291c6630a4619727a6d29900053d2e21184509e8f189c84b92b09e871f7c4268f149e830bf47c44f3b814e3cde14e93fc9e6b44cc3124f339e723eb41388ec285db3ebc1768ec29e631dac0a64f1d806603b402585671082211481f87590472467c03a4f158baa1892786c133070d3c0e09882d69bfb37f475e827d1f153bf65cf8ba1213a293a77dce250822386a1c9cb8907262ef2690c44b1a413be682490769dc33de47b784111ef93b1e70b8ed904fa3fc2703c53d1c0d39f673e8eca9cf30e7c1ce8b42972739e420542a597262e3c5af8b97054a2e42220c44108b93b0617e943e91c323847664ebb8086092c4634abd8c722af4a034eb98a9e159c91a4c939dd6389413e9010984b0f1493e8c250fb132366498c8d04fa09fc7664eab9dce11247764ded9bda5162752c379076d06de0db8638805300a458683a517493a86192837303e9199e3338f6480530e740144e8185ca3b3a73ecf3d04de382a73cd0c3101939d630b94289cd70fec21985449beb079c6fa4e698392070c0fa4e63838a06fc0fa4e5fa98e0b626c3c2fb199504c60988d869c430ac471085f09cbb073c305c60b0af9395e38987090d4516f62de843899a304cc0988cd105a539562de843e8b833b5ca9d8dd28b7b16f42e04e499a4a496c309814c9c7f0d3c9f04e33878219e42da424f8a56093a706ce0d2acd2efe37d8bbe936f0f044db4e31a3ca24f2710c3fd115d3876392918c998b0df466282d8919714d4296853d119538368f2905c93d70c3c4f5830a9aeb170c7588d7504d11946388870d0ca21daa704d56708b9381e29785ec9c031dac23a4df98e161c342be4dd98e5237626fbc3fd12c50b966fb82fb05ca395a6fbcf6705d639a23a1c1250e8537d60f081cc8977017c25d47f786be1fda213c2f7084d21861d088609bb30d3c9d84d63840637623e5c0ef0f952c261cd8b0893a707c44e9495b8562256a45cc03f1171142601b8508889b1ca422647fd8c2e1ff2327c64f1ac537c60af914e839f073c15880169bd7021c040808b002e00aa2bac22f0ae937a61ea95dc8e87087c3a14dd98bfe49fa3e2c2030f8937461d095e886570f04195493d888624f26e4d5791f5933f648f922097eb2d1c5fa8cfd1851309661291d917e936961a48ad49b43308c1a78ad69b3f0cfca074bd59b3a2f5447d8b7c97ab0d2c5ea93c916953676614834b173d2afe1a78345157d2ae66ce8aab067e2ae26cec34306922dfa6c9d237067e0d245594d9195f20d0c5f1431b86362b7a6c5cbcb06862b426c3c13303e9360639b86a29aef1c8ca8c4d7586fe0c326b8c53d0b86287c38c4d6d96160e945cd44d589aa13fa50dc733045e015c1128a1a934b269438c4d6b873e42da6b3c30b075e0b626b1c37505a53586058843a9ab7031c066802a927715742f941ed833e07b2467c3bd119e0eda3d2c7a5127527460a9916c83db07ac0f6819d13a1355e39483c68fa71c2c3e945438a860ef2648c19919211e963d286752b0115d602b85749aab14d48444d51837e23f26a7c5e5134d353694980a71a9714d45e1840c9a87152c321465b8cb6102265cc217023d134e29b8cb909a600ac0d090c29a730e6c1d18b1898e749446394d33804602c448e4b29871e0e84594433b818e033419d4d3185860e02697d40d242e09b49984d2d99f2113c64f4b09871e0e845844d299bfa3af41378f349a37133c66f4d15870e068446f8382997306940d186ca86770f0436f802b03ea04cc19d4c73992e31cc1378cb88d27054434947219a02427c85787209a1338541378f48923b014c48e435385860d4a67ec729288d)) (q (ReplayFast.packedGroup 6 0x28ea4cecdff089e372a1c2c8e12046036c2f8840f0b921384370899d056608f47fc85bb19120e1419e8645135a339c13c8ba8870b103c06d8ff919120cd4199871121fe079c3d58385135a2c245d48b9c933b0f0410c80db055e17c42078e1d1ff2323c2dd855d133a0c94193902e933b005c12b8081010e0acc87f8131133a3c0a7fcc273089e342270ec5c9047a3fe470e502f915e0f04153936b1e050a9e15393b285470a8c1594f9791ae3e5caa2502d86ae52c2815c23d23a9408e27d85f09be709e41368df284e7374c75382731d994086125824d26ed3fde34588c29e833a5ca208ede9cb73fdc40447138e0a1c4a179cf411cb60bcc17b8ecc9e83396c7a08ec2a03b1a2c76749a993520e1a7fccaa71ff228da736c2f505e20bdc73649e793ce3f9a3bfc67d0efd402612691d4a007166c12182569ff320247ef87251fea46347fbc34f15253fd61a78a829fbf0d3c5564fdd8842499412b4fd982620b427ebc6fb02913f2e85390f7055107ce0f987170f553f262fb93789f4723847d14fc587f6184c2374fa39d9a36247e88fa31e2d3ee63d584710c26102a70ed27d1c391dae3b587aa9f6b3ed401b803d1ba53ed671b80391b813e8e2ac92189dbb41bc73d4ed9802a4d72668ccd10c423b742a58ed89f1f0c9c1ba87189ccb39941808fc0938b0efc16849b38056213c4e247d7a7263f6a06bc01701ae1f5a287c50f13653e1e7378e85082e35127b6c77700053d7e3b489b69ea70e447604f4d9e9a01da5f1cbe322c630ea738cc991d9538764048b6116262ee45cf8e1d14a528065008a2c973b2e745d08469149d394672892391ce1350601a803f1a8119165d08a4f0c8a2e7a760d01917290e465c38391161539de5cd8b95271a2c2a427c0fb109d2c9e9188522871b0e345934e47a0263fac20b8dae98c349f45dc8c6116c119fe1ff867e9bdb0bec17e8e769b7f15b44574d9f9b7e09bc7234d9da00a105c6d34d6396fe2d845558d63177135c61698666874f53341d34cd18c4215642a78ff2996712dc250840697f74fa490e439387260e7c1c68bfa96b32d64a254c618bfe51c25fac6bf11692f8609888de817b02f40854b59a24a189258dc2d31d6622d2389c70b0e221c4c4d248d78b72235a536ccd105a923864708ec11dde0bfc71b4a4585860d4c385838293a720241a78aa8935f071c0e088b28d53170c1bf86a9115100a6b04802891cb239460d499b98c2105c68e498d972a0d2c60d4955a4fa199245bc04b0ace3e3a3e9cb1b068a2d02012c02509fd199653680bb168d16761d183a116b100a60148256846308c4404834516fd165e2ec866081bf037c3774231867e0d2c5f0406b8cfa4532014c029095e08c42cb806b0b4a00a42ce87d30cc9173e6cf85ce8fa718c4319818521be23444fd895502ba3bc41c5847529022c8449e90f31b3919962ce82310b2e01ac2d286330c6200a40c290df296223444fd815d1de211d4a408b21127a2f522cec02900d608c42ce4637815622da2cec6370c6618c40c2904f13f60574a4082ad2b1e3db2118c59d056200a431886330c6e01ac2cb80db0b4a061486f94b113f605744e98ef104622c8c0e58b5b05ba173e5228808846318dc31882308b3b0ac42cb80db03960c3a2cbc4f90fa618cc2cb845d135e55bc6f645978fa600a431885a500d618dc1588017236e19940c290df2962274c2ce85970b9e266c1da45cf8b2e167431b86310562005c0c290df2962274c5fa85ce8ccb01ac31b86310052494c0c294b10cc91f4e27c86330fa61174a40806b0052559c867829b061e01144c647d3861e115c2cb859d0c6e18cc31882b1002e13dc3e948a591a20aa2332c15d046335c4156929280d70ac4014820d046219941568633114a036ca4082b101b618ccab3919500d643b45ea8b20914b08c4452866496f70bd47438a1984e2392a452c029041a55ba332c029041a0ac433280db1431199615880170c6218dc0ef859d0b2e19945fa8029046208340f285a50c6637b48db929b114a173a522c34516f5173e2cb863302d6127420584f7143a24442e78a4497eb22447a9466584620ab42cb859d005208340f181f70b4a18dc31986310afe0ac400b95670f56286405a80db236e492420489a70cca13dc5fa891126ae09ec9904bf5a9563d7c99c90f306962e5250cc633191908c61188a190c66520250cc231061e165c2ce8029041a07940f081df0c6e18c415880db1f220ac400b83af134e32cc385849d12d908c6187838b055a00a410681e30b4a18cc318861b2ace1eac7c3845d00d634d4ac78265077628642d586cd144243cc118935704fa2fd27c3d58f249108c677682311dad29869d989668dbb034c06586dc804b00943644a1f923229824ebc3a11f0d25262468eac8053095c31980288b47006c07f95450f5500a62d180288f772b8c54c8a890e52039c43040299f4625243dd84ef055a287c0148aa713ae5202014d49709da0ef40148f88943f18c42cb859d0f7613bc24b873b0562005c276830f061627ac1dd82cb143e269a7d1c4eb0f7525263dd82b109de036a260c949098209c476a46778cea19da3ddc7bb04ad2f5e5eb834315c93e7656b834317a13e1e1d18a909cf30dfc7c34c71995a31c26d2cfbb1f9211147e747bb8b461eea1f4d4111b4a2022118c23107d1) (q (ReplayFast.packedGroup 6 0x12cc25a90f102b204d474084af042627ec86f849d1de20aac0c991e313e6055c16d838b1ace310c4338e9f9d3e3bb2621c2b126ae43cc6214e81826a04642a1c4cd026a084c46890f121be056425984b5076a0efc15882ab03263dfc2a192930a6a54dc44e8256994f00d465344cd826a044c09a8119099a04d405380a5016a0d742a1809d030135565ca910f1615133624e835d076a0efc2578135096606041da81a728020cf41298e810022033c75984cd1f7235542054eb3880e41d2740c3bd09ee037246ecf7f1d66237a298c8dd0a6138764f583bc826b022409a4bcd892a37bc20988da929f0be45b14135826a2f32172c2e524ae3a0209ac08902691d461d08b128e97342c1548f5928391c262ab874a8a1f340484f850e826b0d7409a80ef0452089c6808542826b0d741ab8fa302fa12cc10982530556340409a91010dda427c15882af1c3a09ca09ac045056204d438483bf0e1e0ed43778d39129e219c679413583ea1d446469481232a04d283fcdef15da553c24a507d880a41d673f92bd00dd3e8e129817d09661274858821302d6526c83a8407257a13dc69c83bd1f4541d61098045003a234a1dcc227045203bc1dc8542832714dc29785a903253bc677890639a16095a82fc54f0a96152477b4d3fa4fa2ee2657ce7f00dd0f7659e83dd18252bb669f8aed195e34fa7abc5ff10213cf6775901104e23d5a77fcdaf1ab20c046a24d5d9b6a351c1808d5c9bab07d40988cc49b9712b427f4d718ef6206c8a3926d243934b60f78135109d346e2bb840c995b09d47534c3f927a520261cc2711e7930ae6568d8c90ff0804a9247f59bde0f9c22787ed1baa517443f476f8fea1dba2d2c0db038e240a027c2510962013c2d286ed20a1169602785a509662bc44914be39e5a3a5c1808e4295e31bd42f847639bc609bc77f43e187c2332c3f687e9107e200c3b18ef5245e3ada3b1c58f0a4e159c32f8e9c8b4b16941ae804f06be1bb449145a58956013c1af835d1246013ca53835f06a2381c24c86850e7a17c41ae85c9067a13e45a783bb077e27742ae842107d61d8a027c04f0bc617742d284210c6a18bc207801709622bc429c83c10cfa22ba578c2db06a234b43769074809f12c4255804e87930edc6b8404f879217942ef85a508420fac31a862f067a005c259849915e214e44db86a50c1e13e493e8d39078a013c3ee881b18552bc61e4833d0b92169421083eb096612641a8860f0ec749f426f84f90b3a0f143ee881b17c6460461f8af1243a30e21e4c4b10ec6169421082ad09661264255853918b633b41f586350c5e17243078d1b07160edc82f833d078a1f7440d927d079230ac6b59181187d346e1e086350c5e172419e927d0792199c1cd8327078a07ec3ee86a5103635dc615cc451876487457c43c9867a49f45b983c9177a417c41d8bb297ff374c71483011b8127166e58dcc8ec7169462d863b06a21264342840f05b634b40fd86a5055a108467684ab06ba0fac2e48bff016a036c68d8c6b050206ac206950f01c24c3c19e830d03221d8c93e860f18551d8e93e860f138a4674086876317c52ffe62d863b06a2169424c8685081e0b6c69682ad084233b4255835d04e626545ff84e323e2418a615cc2b074635da4e2ca7b107629da46fc9c511bd41d650a87149a13342476b50638c6a18bc0fd90c112852ffe5ff84fea0bf1b24193907a804b00941dd4a03940601aa2bac575048d41767fa88089407195c50143c9a4fa0f225c4c7971b010f265de8b8907260f22269c53b09a524d61e0893491db0d3c47640d7a4be035a662c0af19891fde07787f68cff184c33f4ab58e4642ea3fec1010ff90a9e2df82a692db0efc4b6423385de08ca19dc20f0675284e72b8ab489a714d426949358e66284a1aac67906a924c611289308caf08a449a43d3873e195a0dcc3d303711a4e1a186928f4b03bc3d250518966248a7a2c5f90bf61e52709cf451c25413e1799038a09b3cdc1c24f459e8a09bc76949238956248a58fc7c9103648749c18b1ea07b3fac6658eeea05f094481749238546116c491904d0546126481e845509ee529c703830d06a208641298251056610841e19055214e103409883d905b20df4139504d861e248a820cc850066513281ec4f9054540e67dd8ccb1d99248e2558922a06f02ec5895033a60e07bc8f35031847a231a69cc3a11a713c361248f5905653b3e79b871885a70b5478682d293a716ec87f49238546116c4e9840f09ee13e447082b304a60924128828b135a248c7678fba9247248c05d8d3893a70acc151840f0b92115427c9055169e0bcc4e98c2998523e4a4e9c8090fd63f7cace89d2a05f094c2104ff9a0aa0aca7dec84f0f5525464a88fbc9d9f113c6e68d531d263d8c7674fcb8b762d4c5da43858d521c62151cff904a23fe412982a324a20e147fc8351055e17c4159829d1293108438ac6e70dc2252445742a3870a0c347fc8351055e17c4159824908423f2c151871501b609ca38ad1a10e2a071c1394fcb9eb232d424c8fca9ff30c3c1c24fa59f523ebc7d28f932a5238121c2c4b3070938762dd8bb527663dfc5a94e0b85aa0b4c09990d09be7095c214c23d056509ce1398df30851372e2278e0a8c8b1cb41ee43858956238481180db081e0e1455183630c8a26740618b9d817e) (ReplayFast.packedGroup 6 0x4143b1840f0932334447988fd1baa069c50e8c2b08ee012c9fb8e708ec70094155835106be0924203811302361d8c05a82b10606022425e848f11fa37540c38d2f124a310a3b1c2b10be20c0c16d92bd084227ca0e6cd010399101e2778303080e1abe15885f11919101e08986af09560b6c181876327e224942038fa7178634ba3b1c421056217c495e89f28d5f0ac42f8830305b6173a350c409093e10322e7c1051d9a3c5c6c48fcf281a4f12096c6e90dc617844d24025825a13dc012412d804a13e41af830d05560094096824909d633441c582db067a02245a787c3081e12643b187f5067a0e2c20783bb1a02110c16d810507121a942e784550d4241fc24a804b0d5d173e0448b4f0b9d1fd612c956708ba17243da82828b9f11742e48d770b9d1d8e1dd83651a6a110c0828ccb045a236c3cc87bf207a4a247f2437b8ec60dea3e1c30d07760d940448b4f19a234d4221838b05b60cf40828ce9090a1fd44f487b50f860964ab3951105051f0e08282db088634d4668830d07760d9424287f513d2204422a86a120fe12543e1827700963a3a408c45d0b9220423dac7b50fbe0f124f4cccb045a1e643df88131ca23dc446d923905823fba46dcf0727ee35e2408c30d07160eec68083890d4a022467883088feb3344723921706d608b43cc87bf102639447b882c11edd1d8e665876304de4fdc6b746a1820a0dec6e78d372686371a1bdcccb0ec64fdc69d412d804a115c1af82ab04920094668830d01a2033c06480b508860b6c19e810508b6137c275812d081e12641bd8d8d089e4d146af437b85620e2c0448b4f06f6173e04490190b9e1ca462245cfa0320f1c61d8af9102231121bdc5d521e630f4b028b54825b33441dd83650236044c05a838b01120ac408284bd090a173c47e8967030e04b41bd850f0e521a842ea8d8d089e1f0a350cce5168504b6998921706d63f8c138812d1fe1173e0b0848f257a1a82287cb41182e5814611437b967e3054b028c20804b3344155830d07160b6c04480250d9a1bb41d983af07fa265c372855f06f634d427684e10a1e54348d289c9081e1fd2287c089169e0cf4a408259127a30921bdc6e507fa265c1d783b30dd61bb41af83510112514c9f8924909da13841bd950d0a1e05321bdc35f214a171c4d2837b0979143e2468ead0a7a42221bdcd1b205d0096155830d06a20b6c15885f106f601142878025041e173ca40450f808a085c2e782170a2a0ac42f88105092e12ac28788da8b9f340428a822713d2234a1bdc2b10be2022408281cb27e233dc1dd80250a36125c255816911fa0dec1ce85ce9ac73bbc80a827d1c5111266b184491ba634f49e28de49b4f01840b44d8d9e423b6c9fb8d9a9ac73c9477393c51b4d173e95e88670b9d355601182c92501350ea05895e998b0ac46629336907749f4a0c8c1d1076304a662ce8d19891f1639687c499a70c946694cdda51e059c669c19303e91cd639a90f50ddd236e46d8495009a41fa42cc08905622e3c5528b971722080c42c4cc581120ac493e8d62985f38d466e8e53249a1594026807520be4352616d539185e1754616499181120ac44c88089056237f2621c31d04620c2438f8ce497cb175c5b94b2b87420e3c5954bcd818e1f1c0b09424880f125c2034bc98062350a408cd710fb906f61588811037a07e45cb8b5f2b9a2e52408c08905622b4c4088ad09393257c4e44acd8c9a39e438c4ab39bce159c715415597922b340aa8ab2978b159c11d458fa612163a5c0c27d1e551ec65af8b97170e1ec45c742a590ce0a9249fc2af196a24fa4f9c2b1020a219c49289f31da1203639a86ee873b20342054391a51e482c206438d87220e741c649ffa8c23b5a4fdc04b1afd27ce6c68fd328f63f1a4f8c41b04ad26a694989390a7a29b24c3c2b12a6e0aac949491198460d145e848fb809601ca3c9c7931a712376112806300551e4e8778b088b9f3ffc6d68eed28f640422a1cf5b04e23bba1dccecd1f9a3624a3d8fc2870703bc4d4431da1e63062184d0f3183904b67ba8f211fda159c0964231a1e62cf2109c0af02620df44c34193815e0df46698f0282af43cc5dc413582622372044c089096a12cc09a8157018e0334158819323c61e4a0c9c13502ae02d4075811302fa15e20abc309026a0114109849d056212cc25784b5294254fc0c98253295e13e43c990df11a221744fd8ef102ae13ec11883ad05b227fa118c2b10e7a0e2ca9b89f5294204147bf83b7063a02cc1bc88a30a8e27c41c190f304610e0e7018b72863b288c5e685ce8613084c5e2817d096a12bc259813509c6084c24e835d2a36047c28780f309f213ec95e843b2202401c18e419384a652c209ac309026a04640c941a7834e13fa0c9c19307060ee4187438386ba064e09a80b501d612d425784b3093a0ee4077821305620e0c4f988d121be4fc477882ab0a86064c2e78f7f026e515c7c68f528a874fc405a80eb05620aac48881931efe04dc5844383842604d41dc849d096612bc0be8383016a03ac47e8187016a23846aa4383816a03ac450825302260aac47e940d1a722c2419e81a10706331469743838d7e0e0c8f48bc30a6a41f219fc33f06962f92266c8fb17010ee604484cd1886150c878815721be04d415883b913e617c41578d66988704d408c82b1099a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3732012c253004903d6398943117ea24ba016cb9f17722c4c3228bb2804b00b409a81cd0556009407a8c8d0b9202245a788e10379064639683dc81eb13b407a41878bfe51ca09ac13509ee03d209ac025005a092415580f509da061c20781911a6a02240828be31dfe08a45ff804b0ace53b409a875b0622211c1b18687118603b47774191867a1bb428a819116e602245a7840f0562041463084492ace52020c3c0f50dda061a114ce8520260c047754187830e009401682ab01ea13b4680851501120ac4114951b11320ec437586e50d0239fc58d8359275508a673f91952901061e07a86ed030d06f619e8230830f009401682ab01ea13b428a81870323083c1d888ab2901061e1558089169e0e2c19e82b118c22f940ab40f581ea00940168187037a238422181cd1a7209240828229081e334406e819119963a4c0258d5284630ac46304229839a34e419e940d1ced06f62758187805a1abc07ac02d0556092401283bd030e0d6427c8187077a145446780f701ea0e2c19e81bd056217c41db8e7f06e252020deccc5056212dc26e8cb3257a0a920c3c3bd09f20edc28a808906c626fc31188cf01ee03d40f182b10be2011446982cd04d60e4449e8421257a39fc5c7413597c63bfc02591c2820f3cac6d693f71dd900b601680d1041e02d401282b10556044c083813506b2061c33381bd033a492469784b10f6106f61078113030e199c06880b5056226a409b8d2f0a721ec20c3cfd914da067436189a9070d04d60778113018e033404483630dbe15e2083c1cb005b00940828107005a04d434383590e62092415581130236061c22193e70192033c1148be119a203bc33381bd0f2600ac02381908453044411841bd837a1e4c58481a1127106f63338cd1281a0f8406e41878236044c398833d056233dc0c381bd14da237c1579430837b33dc11480a5037a1afc8778231a3ba24ba114c66719ee4fc408d8113011223f44d490d902d21e4c4a0940d1ea5061e67b93f10236044c39880890562136c24d84b70d3605a447e88a10352395435f8fb91a8624ba09ac02d020e009404482490556044c1b18135064a061c47e4191a81a03749808ccb1aa5061e27680b5067a23840c3819124fa1d420dec4e10351069e7328eca826b13dc0448363251e199c18886cd020a4fc466884ed097a103c21081351a9a1e4a09ac0dd089e3abc6868ed281bb08a4765402d820e009419e82b10716069c1ac8731076a0aac089811b005a0dcc098813511fa237c06e80c9019e1e3c1ec8457284d03762fb814b016a02249f888f30942129424792bd140e06f4118402d822613dc1da86bf12be4f5ca7280a50d921a6c398838b05624fc406e8e55005a0ad4168940b284e14e49f8849b07390b463988687020a12c424d839d185e4af458b42b5876a1afc39886870716041424d84b712e20e747dc8c2f257a21620d3c107004a022412482ab0226046c1da83631d4202241b1928f067a13b425e84f7251e0ed41c580b527e203740098421056a53940c38e7f032320243949019141d037699180dc82c3029c5e140dd81ba029ca724107820e00940b088e1034d041e0128161032233dc1dc835905a20aac0838dca877300940b081910112407c1dc88e11a720ac42f881571d1a3f3a1dccd39281a0ac42f883b91c7a12ac43343b99a720ac42f885ce83230ac40c8845b0be10ad66a592928323058433380250321069e2218d3908ed06461248d390b9d05861de802582c213ec0b084f7004a05840c881a707fa0d7c1a882b1055e252419e82db06a20d7c012830302c20ff40c88249034e13b41588cb5055e145438a84e1284a543495e8d2b0772281c4d6827919cd069e1818c8c8323058427b816107fa00941a882b1056a069c20382ab23ba4fc467b82af196a064466f814d0b39101e203802502c20ad40d383fd06060d4419e82b127e233dc1578cb521ea0b6415591dd070e344446b814d08124af493e83a11679069e1a88cf7034e0aac089811b081e022416d84990842369c6ea8bcf1d3e113c65641a786060d440d38cf721ea1bbc38d808906be0cf425e84e10556044c08d8735140e49f41ee473586060d4495e848f1baa34ba15ac16107fa0094181835105b60ac415a93f119ee0abc65a90f505b20aac8ee83871a22235c0a683b90b3b26f421043b9820a10241dc440789da058215ac161004a0c0c15a8351034e33dc87a86ef0e3633dc0448b4f016a0d7c1a8833d09c250342038499205e369c1f588fd24fa061c67283c515162d5c58f87dc880f281c87983dc834f085c39a8113026105860128303034e058406881cc8437529c935838282c3069c0b0840f080e110c012830305b60cf481c927d0b39058620382ab0492069c012830306be0d4416d833d02c2323410d892506f7485c13c9396843717240448b4f08860414a068cd1043609643da8283089e08a678993f71b09086e73e837b043631946a94161811212f4221830304520b6c089811b0192033c0b08dd508ee34bc4924477a81a40e2203c4eb034d073610781cc834f0094181835f0556092420381a7041e07340898229041e04c46ad847700c215e223bc0cd041e02245e684210979069e0128303056217c40d38c8c834b559c0d241a7804a0aac1a88249080e044c08d93f1056217c418182db0112) (ReplayFast.packedGroup 6 0xa262ae93d50b5236fc12741c38362027431982b1002e0ab4128840318b60a2495e9335080a50344d481c90386492c1db8e69008a2704285884f0936127469682cd06c5101690b838b1a5e09e48ee9396851302743198288880713e4144c971036734e4a0641b1813a18cc0d9844308b613e4124825103620b6c30d89250512113c74b86211a063baa144c2db20720eec181836519a234d4144822d1dad0a263cc879b0f7e200c144858d2a66149c78392e91c810a267b98ff308ee39ca0d8c1b309d60d7415884f90432137c2ef845b08860d7c31982db013a18bc31a8251257a485c25e848f091a06c41b5804519a2391c67c822d03f61e643df82890806430c269836503ea43fc6cf84771ede0c0c69742898bca0ac400b81cf134e0eec50a41b386be0ac4319835d05b60cf404e85c9055a18bc124825118b6188c0d984d709de0a2495e84970816168c20242898562186c4928a1f0a1e28241018729051206c42278de31d72385a0d9c2b1067a188c31a862f05b606cc27182b10f0e0ac495e9397097a12344aa8ba920f628720d9c2b10c4618d431782db09fe06ac0d99217257a4e5c25e848d19a2101c4cd836b088e07ec4a18d9d218232241d6843e8c47180c8ee80db09c613bc21fcd2f036720ec503409d8dda0274187862f0dda02743fb84fb09da1b8421f85e30bba1ccc2f386330562005c1ae8251097a269467c80eb1336287a04ec4e109f613b4376843f184a178c2ee85e70d9a18cc158809d03660ab435e8623211a09ca311c6d905e63e944048a4b17aa02fc9cc409d89f61b84376843f184a178c2ee87330bce18cc1588017055a18bc12889b70f2e2ed44d68623013a287c90b8279281926b64d68793281926b650f9457204e27123cbc3bf16a6473c68a837d12c11e1e50f89ac8d7b178c15880170bba19f41e085e70c6618bc0fd893514361af42be80291ed2341c7b392f503de1e1a0d9c2b1002e1e5c0d9443f984a0ac402782ad0c5e30ac0148c2f011a1bb4158804f0962178c2ee87330bce1b3415880170dc213ec27089b715463e2461d88df00460bcc21f8fa498772d4c5844c2f8562013c5ed4c2b8c5e0ab4158804f0c66092c50d8fdc984b179c158930a982f135c25e4bf5a0e2195c8ea474b9a163d64a5d874a97cb2e5c5268b9123522e525f1c16306652f8639b89da8b271f9c3f887e9207e1d6c2c94bdf84aa211c62e4bcf999a31725e6d04718fd1ac635882bb23452f0e5dc82b114a501ae121806a909300fc0a390c5109127de2ae94a7165e16a238bc7170e0e1c4431689f6971b0e6c1d1838f171911c68798b9e854f11bc153847097670a6412b4b2f8d3a1a644fb4619853a18620f5c1e703d6259a4fdc9fb1e1525464a88f8496573e247e6868b1fa105ce74b8eb51dbe35640b98eee81bb27c412680dc93e3022c21082b109f613b404486ed13e212c406e84f709c2172424c90f717b60bcc404802d165605342fb927d10723f7a595c6ed1912337c13949f181ba08bc02b808b0049037627b808b056227c406e85bb13ea108206ec9f10116108437680dd21a213dc0f482b10b9215fc2ae8f650b4e094c18784fb09da02245a784f709c20ac41798809005a3184a248fde81bb2cbc4f882b116661bb4077876909ee4214b00857f09f613b42e4808904a62d3c595808b020a103c17980dd1d992cbe4f895b6965745c459795f7165527c65ae808b13e12d760458b57804a01ec84f4b339c0e13dc1574b2d965a09f413d8de0912303bc46c8890965b3c6413c8de6963f33f465f4b1b9422097c16187110e1a4f7a44cc7110e161c14008801511312a7e4ba863694db1c1419388de935f0a044d780da928f16dc4a34a118046004c12f88c6941f112ca0446498c92342a0a1c2f50285210e3088171108527ce17c836c93d315640198c9c9087210c03c49bfab0e0cd240ec81d03ba321c24349a98c06116c37691009183045446040b1816227924a4d56308f5250672d834b06922a7a49cc7330c71037e07787310b32167c06f410d8c1e0432347c7290d1d0a7e159829f04ad0a961528ac892174a841b148f39ece2d7246dc55905ee496411648cfa4b6418a461cb8f017e2932423c253108d226644d8a1090cf1cdc4a1863890b311e423d4847849a00a2148ca452ab60964117829090234fcc38184c28a0b0d4498344c38d8e0d521b4c2030cd60d3c63d41978d4618e43398675039d04ae1a787250cd617fc073820102a6141459691d10fba1f843ec877b1036077441b81792406027c261812b06d201a40368196874f0d3c1d347f5840201c4394834f2382483a3e2c33d24f91f0e93e8c188f6b427c01240dd889e3f042ac80dc8f1f1e3c75f47b184fa3b0a3c7cb331bfd1d967588ece8ec736ec6e282711b6d1a36620868c8e6b1a3489291308e3702241588bde8db72c9c4734027a07e009a364d1d514091b0e39186da8d5f48ec83146818eca042a322c46f08ea07bc7cb46238e320c9c45a45cf94d202ec5a0459da7661eaa23bc2ef25d511262478da6880f39bc9d28fe487c300c47a643dd967e28f42348b36877307443db4391888e3c821b9cf191ec63efa168c48f09790ad66c78fc1082e3f52152c7c5180509ae1058203155508c63698c76839b2cbc595959d22e106f66bd8f7d082e3dba09acdbd1216)) (q (ReplayFast.packedGroup 6 0x23f602b8e548263015c09848ed80ae39a245cc05713b9188602b8620916b015c73145bd80ae16f2459c05712c522be02b8df6915b015c4d248ab80ae259a454c0571239228e02b890e9143015c6a8489f80ae265a44ec0571381225e02b89c2911f015c484488580ae27ba43ec05712c119ee02b867a90d3015c4af46f380ae1bca433c0571285212602b88fc87b3015c1ec41fb80ae07ea41ec0571169204602b88b28b6b015c2da47f780ae22ba3eac0571159060602b81808fa3015c45547cf80ae22a2286c0570a191f0e02b88a28f03015c450476b80ae227a38cc05711391c3e02b90428e13015c44b464d80ae1932029c05700a51bbe02b871883eb015c0fa46d18316443a367ca4901762c0a361ce0b21dd1aae04482b286b709341ad46958406466a30ec70b111d184e1a8902a8c0f015c10688fe8b5b39ac3b5458f841a1f2a2b1c15701b50fde2078884854f4794ab382a687872fd493243c181de19e4408436f87360e84585418580fe06121b6c6ab0fb6212c2ea86c28643022c28a42338ed243920fcc567179907c63458e8883cb42f447b40eb91da2adc574407b80fe0214015405780f60944075805703f2314c0f2827d18d107960f881e50786184c1378c5480f733840fc81f103ca0f0c075832100f608cc0448bce846707e40f881e5078603ac11983218c26327c1378cc08467327c67c823305b603ac690836a84eb15348cb423380f60f0472b8aa280af03ac03d83f700ae012c67c803500ce08bc1e08d1d082e08cc082808904ea01d4343875b0fe2095c1b182db20b6320c45f8caa846733e403d83f71a3a317402b8417006a186c41d80bf0c8507e611985c903f203aa152c203030d07e605a81f9193d09d602580350a9a159c20b858e846703ac05a823303f232a2119c27f04fa325a0fcc27918e633ca03dc25500f6427c5ef419184ea42aa0aac25304a250340fc809d06b20d8424d815506be0cf427684fb032208ca0fcc35f03f108ce27b84fb15922e3c152813d1669064627087c324fa06420fcc4ad06b21cc419e86ef0e1e3b0407a8666835b155c65e40498aa218fc0188709117e2fdc36886cf0fce01243f44093807e0f4431f812508961fdc439836d10921b4436787e70fda07e40d687bf107e22f423b922f02a2066c33687d10faa1f3c3e481dd107a0c8404985ad04650a3e01f870883133df420b8d7a809322e434a81f90f7e11dc0c488bd0c7e0494111803f07a20a3c1b785b10f2a01243c0856320d50126024809b0e7d0a3e3368151024a088c01f83d10fa21f543e787c910d6077441e90e726ce46bc2b1861d0b5a0a3c30348478312488c8aa958910fa54ac02481dc9077105c26447818f0221c49b347098e1205d2409c93311fa16923dac63f0a9a1ed23fbc5510cc2441443947c79912547c86747b58cc24414436427584ea09ec61c42759d4609d4765479798be3bb23c3ce87143238da284c5091c6e00c46ac464f86b2193c4af443d815a213c21e4703a47e00240394445a00a11147f345978602154431e90691026216c2cb4619888626420f5c1e903d516fe2df861889cf1c0c27346d981163922354c71114d9188e12a884682af0ac40ab43bf877e3452310c20f0f8d139e38686a8821302d408444918b42139a149c7250e3e308a0abc2ab0b7612449d98bb5294e17c443491dd0c42096436c8cb90c4607dc3da82572b1e23e41178d3905e6055c879913916c21f642ff82928db316ec13380af08862ed4928808b1182094499a958f12e234e4179894d207100960128256892316ec11386ed0dc21b9c24883c104ce2ed47e580af059e1b6401287870aba3d7a3c3c9f10c42022437691dd0b764ecc24882671f9602bc36c8cb9169e2ed49c3801b07821b9c2e484f709c20bcc12b802d065a276c93e88af10120fa47e48fde8db30f040448255011623041288167065e560435ec4ed0979124637680890b7649441338fcb0046124454f821724a21bb404484f701ba2ccc25e82d51c421a6c1874491a4a216ec13380af00461bb47e584f716660b54710830f09222304012462189f61882311c5bb21fe44ba310c4f90be1184e2dd925114c1167669e8d7304de35622a1c3b71a5d142e2a190148a1300cc01e8d4488df048c628850887ff1ca43978c1a821b08248bb810c83e7142c309846f0aee07cc29a852b07fe22bc2f643ff87fe184c237856f0a7614d429582511711142e1ff861308de10040a68fc50a1612d452e450b87fe12d47e2852b0c26053423787ab03c6094422e90070af615bc29a81ef0a763da41ff806701c215dc0f985371db212b4ac088670a16249ca8e84fe8a17142c8f894bc8a170b542988efc87ff094482a850b0c261eac07d814d0a6a14ac31083ff08ba13e48e2452784e239321ffc61320aa0534159852b0a6a184c82a87ab01f6142c31085e70c6a116c29585350a76184c82a846f03e63f142b7840107fe1eac07d85270a1607a431084bd010a13e426f802b1a5a2e4c164859c8c4341cca4085a38bde02742f941b78e7606da293c61308de15dc2b781f30a56149c39d863909d6250a2cecd39077a52347098f8905e62d8a293c613029a3fe2287c4af14b9142e30985352ace1672269c043023253e221fc3510615101e2098cff080b319c42f44038be20abc6358c7501b5) (q (ReplayFast.packedGroup 6 0x2c14073920521e620a41c58b2921420a421a9c31509460d3c1a98a8889470c542519273168d128e25482b1147e129c59a831509461fd454444a9862a128c544834f0e52080c1e684a7166a11e45a444a7862a12ac5a384a729962a2218ac315067a49f42544315862a2a242548745163a0d0c93e474596960c5454484a924fa43cc1a4838b16520f0458644a9968e12b45a5435389522d2c251834506962d1c58e8b0d0d060d4c59490f28e4f0fac82947078e0e1c442da89f48e032e6c2ea8b968d031a04ab64575913621a42ba82568dff1ca450c442b88124ffc0b2842a8def156403946c986160eb43e7461d8562005c1db861d25a519ce69c91eb1719045e97a804314ba4ca408b80528c770664408405b80b624ca06cc04301b1180e26f81a88b4b1b2425e4597814e47122c9cbf917b1158e24689088a872a3c1a58a828a0f403c7768fad1d0e3fa40a18dac8a070a6c13145018c0e436a086c0e7021913fe14582e90e4d074e14e93ea8093074c02444d583a6211a049c1d30125134e0e9881c8977074c43f447f83a6471a0eec1d303b911d60e98700887b074c41b43c98096159c2c94331a962056c02185a483db32d42ae94dd128e1f520e7d36d077907260f685b90562005c2688331083a38340e4808d010e0ef41dd8cb7132a0e241648deb087a12644d641c98c5e07b420e81c909c6073a198c1ed0b7218bc2678f6b112a107423a41ed8562013c2dc85f31276316c31d84210052018c0f683c9066207ec26790c1191212ac1c584ff09660eb4a4890f30fd50cc6014848d13161a14236833111da38721e4c2ad17c107b615885b91276108402780290c76036c66f8c9b038a31ac0df846d03ea12ec26781fa839f191469541b39bd6496a0cbcc1d14ca2cf4391813790c2040e0eb8dd080bb18bc319873705620ab48ee810300ba116c32680db18d604dc1af835911bd04de35189270cf2397c16a4103855a1cdc158824913b6065c140405d855a4774319862f0e6e0ac40e7870b124e0cf4027825106be0f240d981030502179c2f284f300ba01bc33380110562005c1db9329038a0f6426a405da57a150c02e95df033a11fa081c1b3079218cc0e7892706b20d841af82510562013c19e870b055a4774317873709a64af4204852b0a6e14042f380cb0a8607b4081847f026d140695e88971a5d134e31987370562134c635849b02d2266a269c62f0562005c2f385e501a613cc0658199020601bc333847f8562005c1db81c5114613520d9c633039e249c1af82510562036c22185e7077a34e40d9866720710f26158862f08fe0f247bc447f802203fca7c87aa879318cc0e7892706be0944158804f067a18bc00b83c909e6034c4d98121035632bc66892171f0e25dc83343c9839e1c2c3178737079214ac43343c9856218bc319892706b20d841af8251009e1c2c15691dd0b921cdc00b80b5128e14bc2f181ed079226a409b43c98792150c5268b5f154a2e1c073820123ad073e31982b103f619cc33a81cf0d36095c83984b1014910ae2bc925e81b30364052c0a3014a26ba0edc2f11961074e67d8d2703a6348c6508d190082140ca7985971915035e08c80d683a7076c0e98d2718f2343c67d85570855076e0e98d2718f233ec23f8d1f194200ec0ed879d0fda19044368ce304a2318a0edc81503b511fe2dc84550c6627d2215c4472bc210aa0bac55702ea1d1481441d39a4e141c0e9847f08b2421467d8d1f1942010408c8c63082e53dc68c447f9a1e134c66195051002205469381db88fe34620e9c50709a602d42e4856319f6076c0e98f7883b717c42218cc31a1e54143f987e7119232820e9c6ff0a06074c0ed86f70a0213d42748c3d20b229da2b1c50719be11642f884e901b5141e65084d319860ac4136860319dd134e8ee82ad1a4e172405a81570ac6141c05385bb19f643fc3b084d308b2318c64589f51942347c18086688a0f1bfc28381d303b61bdc2808a7320b230ca2b1d1dd02ae02d42e486ff0a0e140c0e981db0dee2ccc2b1845920aa2cbc538905918612cce15691dc8ac7158c27a85f0965f055c26e8f788c4300ec2a98c4e816302b405841b3877a06ca07bc0f70c42546a198c331065200a2327c64f1e3d2b36ac085f0812f025c04c8f54956f224c47f493380be09044994a9f8cfa07ea536c445202129868f282b294971a2c6258640943718cc1444a19840e52ca4c0c9810ec9181e0448017010a01fc3034a159e8614fa504c3d919b527de2ea83a328e527c62ea926693df0a84159496f92de28aa4f2c76304ee09f471749dd9d1638e413e8dc2939329345cb95551721271631984ad1109270e0f9925b2b29193e6f2844b1e55015e02b864e9027015c409402580ae00924e0c0571e9d26e602b8b2e936f015c54f49af80ae27924d6c0571a65269602b89f68513015c14440b180ae02c24cdc057135d18de02b86369183015c460476580ae1d92096c0570259191602b864481eb015c07a439d80ae0e724cbc05719a5259e02b8ea092c7015c66e493f80ae24fa109c0570425064e02b819292c3015c4e4495f80ae2b324aac0571fb1250e02b8f8e8b4b015c2d2493380ae375248ec0571371243e02b904c8e2b015c38a438580ae0e122bcc0570af1240e02b890289cf015c273490980ae3ab247fc0571e05) (ReplayFast.packedGroup 6 0x1f5231dc0170c75042607081092b85238e2b3904904e9228619e88e100dd221e07081d7110e0aa241dc89312a91c1e25192ab14561cbc08642bf9d2e3bac75a82bf1ddd14063458eee87bf103c49942e385c60f7a0c2c35d0a0105660ac81848c6300d441d42458a760912316c72d114116fe316870683d7077c0f5446f8c6216fa109c1e90425064e0f4819280d70d5c0354095812a11ba46dc93f0be1226e3888960815b02b44d6412d8bd204b2109c1df0425064e0ef8192912b0b0c19941bb83760bca409c3bd07760dd41854611a4f218423ddd25b1a1600a23d2c0bb149d1066061867a87df02fc0618a4287db2efca3943ab87da2b7c1f78ba315c907fe1d581ff0baa27c437d90a887db204c1f78ae507da2b842568ae30b0e13bc1488f4322890fbe27684fb05222abc56f43ed87de12c41588a2f07da13ec15687ba87db2b941f68adf0562106451743ef87da2b7c93e833d07de0fb456f862321e60e2c1d187a515c90fbe1588a2f07da2b7c57192732ada43cc19e8aa7140a20d43f183ef267a12f21f7cac316520fbc27d8ae487db12ac1588a2f0c460fb456c82ad1532039ca77908d095a2b8c3948ac9112a226c1408a5d118f26a4697489b84e60e2c8ad48958c460fb456c94ef055a42342e482b1145e081c05a80bb04e60a441c584f509ba2b948c08adc87db0fb4409c4ab15910fb640983ed092e2b6a409c2b1145e03a422f84ad15c61ca4430829109ea2b9429f87e1101e0ab47ca47f7a66209bc90b4797874202ec1434783a1e61e0a3c9ceb91bc11df630d8bc3173e02fc04e8bbd07461c8c156915d16c11d2662b87968e8f38fc57f834b15611cfe73082fb1f151c2617c82f71c7509962dd91e904c91b0e78f94411fb5133671f8aad06962bea19fc33f099919d61e591391141182e1a48a8e8b471ce449b42458a5614d41228dda8b2b19d42ca860a82d3018c1f140ff81fe11b40f9840a802b0054008835d06a205a2268c459094a15742958c9b081e4af4a7d933508d622d406d93f105620fdc2f8848d116512962dc85a2881b134447e889512ea07d21f1c409094a1032062c3d1006e1d1c3a4873f0eba1dcc3f380c5028201c41f14097820a025c0624553882e00d42a987a9207e1fbc42083e50bae54ca024c2ef009119463aa87e729da02fc1f245e38d3a1b1c34c8b668bbb2cac404458f90122ab46ec8bae8a83238c47343df8f7e40fc18992a700122f121adc2f70d164dca198c56f12a5078e3458174831f150429985ee803f004400f801d27e2234a077c6511f7902f604e802505660f7c11984fb1ef200b437686e70d9a02f434390e52b022f6c6c98fb504e62ecc76c957f11be3e0c9c78ee10c7e236a05ec2330dda3ec2016c6ed01de1b8401685e30bba2a7a016cbdb005a0094376818f124608cc27d84f70b922a9c1f48a3703c6019c17988091fbe3fd42c3862520ae02f20f1c02d004a1bb40c7892309ee0a246f9418f89ee1b9c370818f0e0e226a016c6ed01de01ac361802d06b6063a016c4f7005a1bb40128c8f0bde0acc21482bd03c60cc4139402d805a13dc50d815b0dda009411980ef0a5e178c21482b3229a43b412b87112b0e021403f8813061e0bcc2c7880905ae00ac1668b09120e253438442d78046284416b476b8aba16a2016c06b09ee009437680ef005a0a8c361c62f126900b62d3818e804b13dc15884fb0dda13b4270830f05e600b487986ed061e231c3fb82b1055e1b8437380dd0ed613ec0ab8b090f261b0c3be832d0049231e37086e701ba1dac04482b104661bb42e485f721ca0ff417988091fbe20e427687ea8ed70ac42ae93d3119108ce27b84fb013a1bb411984b101ba0a8a119c2330dda13b418782f306de3b02384c2a3143d19ee5ce829087bf13dc37386e10e1215742d487d50c5a4f4a119c6e70dc2103c11983df0aba231a1efc4f707bd100620793a925da50e21efc401196a103c37686cd275250e492d848505e63ebc7c98fa91d86278c1ef8c768803103c37680ef0dce1b842f185dd0ed6183445693a9287219ec200925a8ed7103c0fd87130ed64ea2119c40f13ea13dc37086ed01de1f54119862d055d27d6ac094392afe4ea24f2c18f0be1266e73f830b1011262e9aa8cbe92a7106c99a493b80823502499c2db197d20ce4198d610876524cabe81f491ff14d429685a891931f54463c7090b51228e8798a9b0d1a2bd2450c7290e46311a3b1c9e50ec638ec1378e4e912f2bec60f807114f9031e06386df116921fe34f873c84633a1c4708e891c6e399c1188e82864b0c3c1868131064a0b62433c4a3150a23bc7ab92aa908f17c437682a28b53188c2d4483781c2286240ec623056520560198dac8d8f1b1c3ea4811a536418446346c58d8a1a9a3e7cdc11cde112c743450388ba401c14842ed82320362035c089002e14ac29a806a83770dc4176415f86e24abc05389fd0a7a140c16b8d7d11fe00540af884903751d161398157191912a61208be2894f22840af8d5a89472a544a9435384a22d5a18ac623013a24e2148c291062a49f45a34315862a12bc5444315862a0d4c5a28d1709562cd2148c33d062a0d141a7834b163a2a245868291095e2d1a148c089147e0a445a490f322260e2c59488292ab62914850823d04b242fc5824291862a022451f8729055a)))) (q (q (ReplayFast.packedGroup 6 0x226a1bdcf2d1dde404c8208dae839b0d4c03282b305b639fc111828b04a6092412881cd08060c041bd8d4488073cb48098daf1eb6321413787a91c521fbc201422386e2088c94080230d51100e2018feb08864a0a1bdc1cd04920c04721837b04a608a21bdc35305660a2c64287a90fde0734180886d1cdd088e14e88b3235507361a982b30516094c12482511d2e3bac6ac8c850f521fbc4368ed682cb08741118eb480cb094412981cd06f607343e3835106be0b6c1a9883305660924128833d00ca40e450384f909ee2492032c045061a110c15785f104e60a744e98d5509ce1be446d871502ca01920e6c7c7039a10ae1298cd110660d4c128850906be21fc1ff80b506ba0b6c159828b04a609242e484bd090a10ac3eb844f07ce3564775847d1dbd1f5e3eb8f1e91373f9c78f8c851b2921fe1af835d10660d4c1298251257a12f4215c45b196a10aa3e3c83306a607341298cd104a217243e380b511c214245f29217045a1e643df8d2f04a60d4c1288f871c8e4af441985bb29ae43fc053836508ee06f443f8357132e071c10c47c79066094c128837b114107361a9883304920acc786829d13a652f482a87c706a20d641ab81cd064e0dfc4cb86ef04324ae439e41cda51e07323e3c35305663c3482a88331172226c3e3845904a6094419e830d00de0dee1bd940c91370d4c7868249297a0acc12f91e510ff139c10989d31066060444d890f0dce21fa45cc9d306a60acc14e82db0cce064c273887c913b3a944b4887c906713ac419485d8ace09d241dc51f03e920ce27685f08fa3125c3a547cb9686460459d4721900e1c5e7a590548d7301641ce43819a22235c1c0468996121afc69c40058d761ae4002892682b308340ac885d010a1f2a322c73101be574a263c4c70255065e93e8196862b1c5c344820d0c5e1f4418a84e30c890c5634487170e4218bc106849d113a0c5462d47d1895e18bc31a82ad0e420d741ab833d011206049ca88df038632ba390c7170d1212bc106836106ba0d5c19e81e703d220ec73f880924e61df238bc4f90d130274311835d0c3605ac12483bd1a721a242848fcd1fa2362478b854b116d1a261ae8d39077a188ca0645bd923a0ef22c1c17f0c6e01ea2b9c1190b2d143e140850e83db15749e981ec887704848324289908e0a22194c20317f631b2190c24b25790a9e19082a706510c861c382ad070e0a8405692bd081e09449d483292ace104497a91db1e6e24f422e94ff0c720c844744411802e05ec0bf808500fe1f4446c8959111d0e1e1a280ad05650d1695e824b271e0ca414582a1015a4af4207825105364ea41c3834519a23ed411687990f3e40fc3f784111ffa3f6c79192d7046e0c441898ee1042626bc21d8e311dba3e0a21dd58f25010d1695e825127524e3c1458cd1068a1a1c73d929f05ea1e6421d903f19fe3fec2a08f82868b39ec94f82f50f32202481f84111ffa3c8c2c18345046d104667f8f2908223c7a251c2a112f50ca69c782a1065110ee7948f1f192a3c8a19cd28b1fc90a8673d840f015a4af4052804301aa036422181ab04a24ea49c78cd1007a0a8494f879f0eea1fbc7c18edd20da3f92150c0ad257a103c15082f5129a4ea40c1811685430bec9c740ada57a046412880ad08764e3c64082a10d0e4ea41c38c9304fa0ce21c3c2f71f050ce61c38e14815b4af41288339095a02b221dd2bd0232055c194938e887300948804387992a386a19cc40f284e0ce495e8119054e520219cc08908aa02f488040ada57a046415080ad09da13ac8804329929634241378efa8643552450240ada57a046415084ed09d602b41588c2d190102b6275821701124af405683ab04a20d3c9d440ad89d6125c95e840f2a8e401c28d8c170b7a10e421d8f830a6a14b4056868b10660ca4a4b42a181120ac49d482a10642172415592ab11de5704251432181124ea495e840f0556092ca4082a7127a559c22e85a48543022420784bd2a924af2027c0dd009d077e13189b124c907361ab8359097903761c3845b03be022c1c38421096212ac5ae840f02ae022415881050b920c8468080dd0aee529c1fd857b0ae613e44598339169e434445c81cd1f0a35fc4fd8d131931037606e808b03be108424c8721041e340425884ab16ba055c344881307760ac439e8cb712da095c15092648d13077c045842109321c8404582ab041e07dc68081df084212645ae815704ae3f7487b89351a520e1c25884ab16ba055c04482b10b920c3c34487eb099a399c2fb871725f924d650e8d311a7122e604482b101d64aacace88ee8e2f253c7094387856203742f84383870e37e41c141df84a6077a10dcf3904da3b0a0efc0dd03be0ac438b8af083bf0ac4045855d0be222e410d81df03d244ba45cc71705622e342f88443081e413a38bc0dd0e2e0ac4a53808b0aba169c2f88937019e0c3c70389cb083622e449a849903d232443bc868491730ac42ae85a712e622e249bc2b113720c3c0458d010e2e157449ac2b1293e529c2f8815709f212ac1dd8cb70e7a12644b649338ada1daa491c34f183d23de04482b1153a0d3c5bb486781122a8a34ac0890562219c50244c3875a0b0c9ed9025098516b62d68e00856f0d3c0a882b7089a1a548598bc911ed1e9612990088cf719ec20c87a4920f2fcc57d48fd8ed2) (ReplayFast.packedGroup 6 0x41dc7bd88b1081e23d2171ced7007a39ba16fc0271dae013c7c98cd10e6909e60278f93004e3b5c6688735028a3d240b783711ede009c7f38cd10f321e6c40182df0c3609e42b0858a85bf013c7c981451e92055c0138fe705663fac14c82e31e3d074e0a28f491dae0bc416f8fbb06e23dba0b7c16f004e3f9c76b804f1f2605147a489d30b76535c86781d3250221947da87ab1e3e0c4c17b8fea8627008c00d804f101241dc20782a708123d9c29b860085df0dfc1bc830684f316ec30d8cf5055a164400d908d081e1024153416f804e013c13c892702dd09e602790e482df009c7f38ed7009e3e4c0a28f4913a6055c0b7848323ba476cab386ef1f6a006c3d595751fb60a9c1ad8fea82df3fac0a28f4905323c7c1458687009e3e4c4e985bb02ae009c7f38ed705ee05bca6b928113f23ed432090770f32103c81f89af113505be02780271f263b5c17b8fe7028a3d2414c868719a228440b782791f6a0ce43204279809e3e4c76b82f7028a3d2414c8f1f05161a1c0138fe713a60174a5385f108b21d8413c864120ee1e6420782a7207e4bb444d4279828a3d2414c8f1f0516009c6688fe71dae00cc8248d95081e4bb4153416f809e3e4c76b82f71e3e1a1c0138fe7028a3d240ab8cd10d9a0bbc7b783711f7613ec7bc80f184f23852013c1451e923b5c7f580270d0e094c7c982f70c4603c42ae86a924d503c60a28f49004e3fa476b827d1c2a09ec7dd8f3b0a261f52013c2550ad63fac07885350ade15c4013816e81e3094c12680f082df094c7c940f19b2a3b5c7f58f9313d21e643f9903f028a3d24078852d21fe14bc2b58fe91e3e012c2d08027066205bc14582ab046a0c441898f6f042607d413e8e15038e4a6c957958f05a905be0a28f492ace099c9498fe1003616bc70a40279e3e365476b89e90f3240fc7f481451e923f6c0138cff05164e7c23e40f19dae3654019856b1fd23fac0a2821d0b5209342078f1f04a6012c7c98bd3243627a4100816f0f32106c3a0903f1fb61b0c2b4924124c633fc18c912301e21ef426988828ad705147a485bb0c6615749cd84f70bdd051676b865f1fd2013c7c986f91f761c8c3198feb0ab20bdc2b587930ed6093412a840f1e3e36540a292188f271c8c12a87928ad715b42b588b3294d1e4e6ca865f1fd2013c7c98ed70e463fac4f4879d107e1a1c17b85590c6626e43668beb1fc91cd694f8e6e8e473fac32f8fe9009e279c7f2865f1fd2013c7c98ed705ee33442a08e6e86731e7441f83388df309b476b46a98d9a3fac0278f931dae09546ca8b2713d11a3e06e90508cc31074361465f84e23b5a32dc45b08710bbe31f82e31891024e17780928ca7013c128860b9ab209f46d6460185b20c2a2a1c2b11a090e561ca8ec88a5309f44c284e785ea0b7c72c4385853a0e1215ec5c505790d3682e8543069a182a26ac74908fb4a4c64644619b5a356413e827126b634f2201cfad1d863ccc13e80a71c090dee2888b4f13ae1cd4201837a885714a4a40440383fe2a021bdcafd0d1a2a8218ac68f18fa31b2111cebd06d63e120e6c5fd2132450a03bc85700ed070e3aa8757207e1e6c3618cb11e8106c64f68dac828b36540b88e6e826b356476f8cd71c6d009e6ca8ed71e3e3dbc019831305be009c361409189ee288202bc329228e013402b4065a63a13fa02bc72329a648741b4866b0a9633542b286531082200c3a0879508c2214c3008474809f0194048862f028a0d7c02b868704a226a469a838b009e188c30d81c3095a04d20a2c09104a201940278315028a12f40d884ef12e10516032809104a21bb40278315049218bc31a81b106c60edc4a1928e826b33444d18b1681230244032804f0361024604884f902690246048825100ca013c18a82490c460ac430d81cd06c6017469a822329562384461814484470194128809118b6188c11141cd8122019462d82510c460734111c2a71a5e013c03282ad211a196a0e6c31100ca188c0488cd1009e0924128861b295636247e68cc71e2d04d6032809d0269065e22c80da826b07340cb825100ca0ac47bc8d35009e0924311861b281a13ac50f81350289065e1288065009e188c158833d039a50340cb41cd809e01940d88d38829f0c0475c41459b9a1e4c7074091813a0196027835304a2092412982b3051607341bd80651d2e3bac6ac8c850f521fbc71b9217117e3b5a032c251012235141a9825104a6024412482b3051607341bd806511ce1e7c3f786ed028a3652048c35304a2092412982b3051607341bd855900ca00cc11687990f3e40fc3f780911d0a1bb444d8145989a17c2048c1cd06a60944124825305660a2c1bd8559006608b43cc87bf207e019464282231e12100c14e89d30122390c4b488bd06222274371887c8123100c419835304a2092412982b3051607341bd8559006608b43cc903f190a088c784863f0f3a20fc3cf87750f7e01941c585c906ba183c7218477024a0d9486792811e4a02440a286610cbe419c1ea814f0e3a1352201c1cd06a60944124825305660a2c1bd8559006608b43cc903f190a3c34780840304de10ac6f2440390660d4c12482b3051632147808f0d04a609442014223839a20cc1a982510492094c159828b06f61564019822d0f3240fc64280650606088c7868f01080709bc2e48be5082e)) (q (ReplayFast.packedGroup 6 0x188c66880270162020430d804f07ce33f43f4844f100651a204ec1e31ddd017604e86230562013c02e845b25de03644d480a7011a33f418782ad10122cac027813b043502c60408623054d027604e862301024af204ec6330102009c49d8cd1144a013c3ad87a1013a33f4658409d826a3b0a040c081009e02c4040804f26b202743198256813b027404092ed1a4a15dca4782b1009e3d9c0d0849d1db218d413281fa8343020404e804f0c4602c49ac8f670c5e18d4509825725da34940e48c5b093a0e0c55184f9034102c620e80b083431a247c440b180524d6424c90f6810302041258081083a183404e8635039216dc0588537138611542f940fb9db2068444740b183d2188c33f804f23aa18d43068081039216dc20e82b101f6543c05884cf2ae503ee306808103921c2c158809d002e013c23680fb109e01ec02184970936099446f8aa30a6251141118d4f16e5099618786c9102507a604082b1083a127476c41c9883a1bbc24686b88103013c31182570102342c246857b266a188c04e804f055a18d41e181fb211a49942da852f1b020724409833709c61b2a0e4d46705e620240e48d2f29550726a068540810318d40278029055a49940f481c909660ac400b860d009e020416d85bd05e50206385804f0836360404082b101b6103c04e804f04ca26744f5867a84cb027402789eb02750726158801703d2013c3858029055a49940e4950f01f609943b680451352519a132c04f05620274040802908360ab493281e907f6005c3858d81128e0724a8781ef21b609940d58547081e013c16e802702763b14730413b901202041588aa7146e2504255813b0ef90b76207844f004d099616d82f3066e0eda0e4c60d013a02040f4870b009e106c6c08029055a4994846840f0392519c17985b70e1602744048265171a41ec844827284cb013c2a041e9809e00a4156926508361834846809d14ae1bbc2ba832d04ca543c0f4838906164b4c1798b8d25a61772132c09d0102106c207804f03920e0413282dd171a20242a0c541089e25422a0ced3203a3af229bc04f0a561eea1efcd2500510efe24b8c108707179c02784f9102502060278383010215ec2b74265809e0c1a040c4f90c66108415880170bca177c1c185370496397433e859504ca020415684ab077e25bc38343bf809e110c1ef438384ca020431a862f0bbe17941588017009e1514326830a84cb0ab431a862f0c66177c2f282b1002e013c046802908423f742bd8a028103177c2f282b1002e18cc31a862f009e150401482650c9a020433e841d1cb902062f285e70bbe18cc31786350562005c13285410dea013c0148087010220f446f88d9004633d420e838284cb013c2a08029010e02042ef85e50562005c25886350c5e179c2218ddb154609942a286f51122088a132c5af0bbe179415880170c6612c42a0804f1bb62a8c31a862f0bce0ab4221857d0e1616ec13283bf044516ee2f386f48b5f1504027856f883a00a2111c3b7171a0bcc11145418bbe179415880170c6618d431785e7055a103c221804f049610847ee83c30af619f46768657134e18745c682dd20710f0e2bd804f0c5e18d415683c28a33013c12b44738ab215021edc417004d0c6e0449007022a009c18d8bfd144211cc250856f26a22c8218dc0890756080c1588c0322721f7c42687d921421f84407872d0bfa51cc31482ab16d245ac884856506363004a6585b28637014404483ab020a12b460294090a320f6a08ac11504aa2d5c5908089200e04542d782550a2a09342d2846721e60c6a2d7c2551a02085ca3f8a0904aa165e9aa90010b174c842b5c36b004d045601382a7022a04762b581c0822b1b6408a811d091e0aaca4088ab191915be128947e8ad7105c64944d38ade548424d85a8893f0e2c344892e88fb0e6c3a8445984be1d921e9c3d3073e3f5a1bfc03507cd0b9e17381ac86f33104312435b8bae3cd21a3c2b101120d0c5eb85d717cd0ce68798af8866326dc3b2431981121c6c2ea8d90827b0eac09e8290862f00942f84313888a402a178c6a70d8a1aca0dbc41b093e06da16fc0fd033207d213cc74925f232320e9cdab0d16360a0e0c60b1a7905be649856517763ffa0a2c6531a79014e31e8da8807b03f44b3402781e23fa476b816f028a3d2476b802705b600f47dd815f1eed00f66f68ed6804f05147a4803d1dae009c7f38d9526be1e6481f80530b8a0b7c0e5853d0a5a14d40e084f704f2074c1de4279828a23e47a441c1839605147a480271fce089c76b930f27e20414798947b1fb626f42044053804e05147a49293104609e201ec1451e92029c0788fe9004e3f9c1138ed70232010c2cb81ab1cde00f45ba8799207e07040e38053005604844dd816b049629741288f1f081e3e4c83b83470cc10b8e6ab87dd10d611320e9c2491b2a074c0138fe71dae0b6c9af8b570f320acc81f82798516226a0e9c0271fce05147a48ed704f236540e9836505be0dc47b78e6f05d64d7c3cc87bf08ee3faa16fc0f11dae3fa413d8fba83a705147a4831703a509e615881451e92074c053859709f24bba0e9c0f11fd23b5c0b7c27d1c2903c6013804f13ce3b5c13c8fbb01e2013c7c9816f03a60b7c3cc903f004e3f9c76b82e3028a3d244e98157044e029c8ee929105162ecc78f80430b2e) (q (ReplayFast.packedGroup 6 0x2422189ff01b64c3c0548abd118a071c76691eb0e661cdc5638051055a40b47ee40099ab2035402e905f02e2119400489f31ddd053e12581fa81ab15fc90b814f081e0ac40218059055a023c052817f02f6035431d8607093a03fa0a7c0b50afe128a014c05d1dda009c0a781e7067a0854158801700ba08ec014804300b210740528a5d005603540b581211d0e06ac17a89ba8477017411d8417049636b211dc14f008215fc02e861b202a266448a414f80ba3eb477682390492053a11cc41704a236b20a7c05d1e5609446d6814f1d0d079e02e8fff0aca3bb410a80b50afe128c82f861b03cd053e02e80310c36053c80a4223804e0856000827d0c4607a402e90111d0e36b420b844f05ea08547d6421b80ba4d64a808050842b07a4156805d0c360004a408c930c1609f4ab382491e56387c31841e98c4607a20fdc4c91d2d07a6128805d0002050c15681e9054e0174207956b0c721ceca7f82b12902559c125900708ba1694208849d138507a60fd82ad00ba0004a408c930286559c12581a10ace07a475541fb80ba186c0008c93049606842b3890d004d07a602e861b0a9e09f40f3c6111d0d06865c08e9682b7159c1258e9682871ec47d6413591da0eea000c001026a3812000ce291c2a374c2ad81a105ee050c000810504aa34f41268073009637920a1c33d02850006000881c828738146e98e25128a056a000c28b1c2a000469e8143009e094c1248e271c4a37940f1c5531909050e14580011a7a38546e98e051b82050c71140019c2a374c2ad81a104a209541258e051c4a37946e082f5253e159c3cc879f207e1dd40008238821b01ac084810c83a3155c2098ca719ad06860e88135128a09540d0413584a204d20e8c1a104aa06841288e251c0a374c0adce151c52155c02082f70c821e7441f815a834334f409a8e0502e237020adce292516388a09ac2531ba6385469e8e2517fe19a206cc05d0be101de03580510d5601ac0288905026a01dc6d080d9021e0d3c56081290d6e43cc56784db2829036606c833d05860c2a03bc077030a17540358135120a0e5c06c834f0746456456093db150d04d648281850bfe2b54101813513ee368209acad50406061448284fb16820e8496d91590fc2175c418935109e2145ca0a407780d6036419e870b00ee241409a82c30d7e0cd46d0822f030a17540ad8ad504060e8c0c3418580a2507a0adc71d0baa0e8c3db81d1030d04d648286a500a204a41a78c1f16de47845f8412995a64784560410fa8ae13ec50b407780d60144355406b821e09541458109067a036408788ff00d604d411e815b260a26ac44a871104d2479a035c0d9047a0cf408782ab20560a2c08482db0622004c00d8129247650540b5815b00d64c1486d876b0e2220447da8461038601da087c0d9047a0cf412b833d01b208f4162828b02120ba4087807b026b04d4a0a410f85560a2c174810f25e904d606c8135271504ee5168ad315963d44234413581b210fc16184ef09da0eea094c33d01b20ba4084810d02520b1c155902b047a006c97a81350e221c3473a84ff260e151c0f38257053a4f5409d84ed09de32da09dc0d906220cf42c98191101a31c401a813b173208d494287a8826b036419e82ab025204d44ca830e826b036411e833d1636004c162903101f20b1c31b813501b20cf431b8325113e13bc4f54135865e0c2a094c23d058a056c98282150e2204a40098637206104a69828711047a056c44a82c500f604a4452410d87d212bc4c6410985d2042409a810d06de43ca086c13501b214441f4823d067a43b40ad810d059a3aa4879838f06962e1a09ac0d9067a08f4288813509f604ec5d1830882b30eb4aad413b8716556c50b413581b208f419e90f307162402094c26911fe095a087c33d01b208f40ad82c5260a1c4404285832061043686d860701f201ea084c51107fe036419e890521e60224524815b0716043486d860700ce0422086c3a11605014606c833d00a204a409d810d055a2dbc1a58b5f055a08240ad82b1222a43cc41781350bea019c087810b01c20614367410d827604341568b6a827704a408683ff01b201440ad82b1067a039c10388610276019c04290350bea20bc3ef83cb07160684106815909f2240a0d0d115167904ee094810d07fe039c19e805101b2056c43090db16822cf41a58b0b21e604d60ad90db21be24949c394568253043415880d914ca29a41a58a4d21e6513c1d183a114be29ac2128a3c821b12bc028c12926a20ab448282b1171601441ff9415017e0432028c2b11716081c094935101b20ab4482862300ba0c4419e94ef14161814073862300ba0ac430d80bf230e1d7c850880b21a60a548b5822f00a215a411d8259207e210412b850f0aaa33545764129856204a45c580bb026a13cc2e7834f150d04d609a84bc82530fa4311805d0562036419e8b8b02760ab439d94ef120a282c65d863925be039c30286090ebe1d9c26a90a102520e2c869915b045e1ca419a82c317e104ee1588b8b07fe505408682ad120904d6311805d0562036419e902b093a0fa448293a11716039c09a860d29de0ffc49c91a5142e10aa09ac0d9067a23ca06cc0b101b213ec3e940d9941a12bc55788e48163244450684af1746239204ec2070a7e44dc4454081813a3baa02ec05d1f6a) (ReplayFast.packedGroup 6 0xd4c063808902ae524401289cb294e32444608927196e4cd4153934c804b0d4c012405b818e12b406682b12046016a066c2b1002604643a2838b01160aac063831d019a1cc42f881a5290103360098255018e0d4c493808b00fa46fc02fc39d054d016e00981190e8a00be1c5808b05565204ab3831a8027031c258801300b600bc79e810707b60ac43a4838b018e12b418e405b86a600bc00982b1018e022406e805b071626a400094910fee2b4c18e934d06921ce41aa8b9680b70374017801306a60ac415580c701121d146978b6d15a6016c79f8f8904b64d341a48bef07822e5a02dc2b101ba14841c7854323422fba017c01306a6031c158805b071600bc3a4405b818e004c02d8107095a0ac4a4083531e661d242bf82ab0112072c3c38b4f02e2228a02dc0c705620d4c017c0251371004e15882ab00264a4c29a811302c2492479d811b02ae089c1a980c70112178c12b8169005e017c02d87791156224c18380cd2aee3e22017c2ab252614d492481130236089c1a980c7020a276c12387390e6233f4ac788a71786356c69c90f280270aacab3815706a6031c0828001191a07040a1802f138e358c00987d5029a095c649905f082a03bc031857b07c503be649905f1dbe05bc5254013aace089c87293eb1e6e167c23783710026008c0774107978e36b2066c49f1a71031e1a9802701120ac40db88ef099a033415580c7020e06140b18225049a092c12182410642047499a83f703ce129c9ac86490236044c42487810efe4f0499e8f31026210dc0d4416385560ac48ea81c323c6095c2d4819911d615b40f7851502c60cec0f441c384aa046405694812ace1b62083c2b1019a009c8568089036e23bc18884cd05b60aac207808b03a6095c08381c31ab209c46658d732ace424a0e1c40f004e041401a87851d2e012c03a841b0385041e082810683a7022c20781b7019a041412681d31dda40446d688431d0d074e15882ab019a02240db84cd11de079c045824d0842077c6ac81c104e2044c0e98d7283cf1d143a4811b02264924195830483bf0ac4045824d084202240db88ef048208948018027055623dc26680cd018e0e2c0ef800129021454225956727823cc422e86a10f05077e045824d0842103c01390ad0556044c0e98f3d0f0e0ac40448105108605c47538c2704b618641d78ac483a7029c0ef8161204106de06682ab020a3eb40f38d8303a6103c013840302863ccc0db8ec31e6e0004ab3853504f6053408d81131b923e2463781eb11563c3c38c81672041074e06681d303cf046459041d3804e03341558d83006a050c2018f3300023cdcab38987029a37247d5943904ae4d644898f9a819b013c0ab80cd1e723b0ca48826d13523e22066c2b101ba031c04488ef030a13344ad80cd0e8a22140008157009e1fdc0e980ad0496020c03e853b196a3d9c16289b2819b055c06e804f056204648f188c7049a286c3c688ea818f14ac06380cd009e03740ab802703a604640f38faf1d8650e448b8e6083cf013c08c825702ae0374299852b0562022426688ef030a090469782a109a2129c2058f67029a4cf44da41d385620224000949111de061405687f72a96496a066c55f018f0ac415585330a5a14ac04482550aba16841268253033206dc0c284cd11de074c8ea94810236044c0f380c727e2102c59140c7819a031a0f4c0890d7a38720f3c2c501a203243c681f5066622542728ca283a70e2cab3898708ba04520dbc40304ce3cca0ccc8ff09a905ee03b83e8829f04640a740a982e227ca051cebb144502660bd860680a3084c26c830c80733adc6fd827d1f0100be01c802f1ab10026004805d0c46404479e8eeb004e08a4156836b2ace1112020ceed18b24052014d0111dd609ec7e64009855a0024111802900a2002402e87870a16245c013402980a202a42bf82a1081e02640048027008200a41588017008655ac02c825104962974658816b0f3e1dd40a781ab0332028c015812104e204fc72540a3841a028ca78870f07bd053e05291c4815315fc00480a901ab094467e40a99c8e0c047c34099801200a42bf827126610146004857f00ba014405392930a6a026420780a90496092401382a10f76391ca1c8041082e077c0e982f71b5211cc11840a98afe0144924805d01520264ab3800900520354128850916ea1e7c3f780271f0e391c20b909120dd03562bf80512492017479d94ff014e02a4004802904ae563c404827b111a2caa04cc051014e4924ab380990152053c1289073088603520a7c0090052186c2848b751d721e7c7928d650fde4c9c01340a9a76e238204cc0090492026405440d5801202a60138cfd19950266028805d2ace002401482b108864c3c13d8da480a3088c004c02700a20e2c2bf800903d23564000802900ba417c30d953b082e217c31882770fce1fa474b8ea70fe6200c1248cd50b1a16444628ec31dbe14942b0868708ba3b9c10d8063013210b40db845f27f61e0a028c00900ba3232004ce37001209441248d59004e00fc1e880d5016a017482f861b1d2e087c0258643198e4d04a9988b70c62054414584bb108a27fcab381230e9a027c7534009804e002406a861b007e0144221814e80a3010c02e82b1261e09e2004c0270afe356430d80d50a12017482f8ec302e222dc74b949d0562))))) (q (q (q (ReplayFast.packedGroup 6 0x44473382570a5a247c37585e30f0a1f0a00fc033000605c432d8053282e38dc08d81130556022400f84fb0f0e09ec79d8b4d2492399c44f88ab075e2264553401f8006009c0198025003e0d246654045a42e19547c34025800600cc00985d5068d000e01381050006334404b80250d9a00bc001825728420aac6688089081e02b490b808b0af6018c20593590c9201f407b800113ae09bca06934f26610096017800304ae50841558cd101120114012840f015a022c2bd806308164d6403e947f01ee275c19c402581120114001802f05562a8412b822f19a2009c0198013020a009403c8ad700e61d5c06e86190f363bb40ed80c6808b00bc0018257055633440138105008a01f40458097804a329c03c408b815a007c932407d8236044c01384430192033c039840f015a15ec32488dd026624c2039c105184e0092022c089005e0114278947f075610e461f4045811213ec5a7802f0006095c02287450716022427d82ab002601cc0c38a80808b00040138089089601141d5407380261cb43a2838b005e000400182570556022406181fd25b60eac3f084f1106201140c39141153501162e49153118a117201dc91f0065000e2bf80270066004c01780890562093415580030a2a011401d82db00fa275c1bd807307762254077809701e651fc04540f380260c641bc40978562025a077c02f01120ac40fb8b4f215e022c04bc0dd1349022e0449481187e11041d5407d808a0ac400182ab0afe02242768b4f0e8a0e2c451403b80660224009857f0556011448f803a808b00cc48f8003006613ec14b802f041e047c07981ab1a6a0ac400082ab0afe009c3a2838b00fa01141d6826311a603bc0908f6d027e1fc43b8877310e61d743ce850719622354673809680fb00bc107811f01c2546c0008027002602245498aa90e5a1a340e6826b088e13cc1d54003849a00bc0828cfd000613ec04585431dda3cac6d690ad11f5000e67e8003055615fc0098089061e00ea039c02f020a3c5c6c48fd11d9a012c2ab807280772a4c54185ff28a1000e1c589a9006603bc67e80b5004e004c01790ad007635646d78dad19621e7c3ce8655247e1dd441f85d30246000c1cc8522807733f42bf803b1dda045480a403b8556004c044808b0bae17541d590f300fa00ec550407d802602242ff868d164a01f2077c24d123e03ba08ac1050ab21c0a077c02f020a351471b8e431d12012c37b40cd9c6e1e1c13d92932492399c29a83771261031e2ff872d077251ca045c4fb01a2264203eca9109e22d3a02dce3704fa3a1a029c02f036100ce0178ec300b6014ca1c802f1b063b0c02d8053004e103c7d7803300260ac467e822d0f3a20fc1b5844300c23eb42e9945b1f5101860c781ec80b7156c013405399fa00bc6c18ec300a63c3c1268fab0cd2009a029cec3005e360c0828cfd27ed007e01782b1081e014c02d807d042e0aac50d94a111fe1e94045929302262c8c017923b07b200442548061003e4c8c9c58ab68117103c1558a1b019901f6207805300b602243d284bc80b719e4961805327b2103c01782b10f4a48ec0f6805b0026175c9ab405b805e103c029867925861e9491d859680a7103c0568053125600bc12b4053805e50e4723921705ee15ac06382f7005e175c0138cb10f3a20fc02d841700a618aa02dc02f056240346d59011251a109a017c2510116095403382b100fa009401780ad2afe5604a53948a805f0464155802f1c120464a40402f805e095403380ad004900be02d82b104aa01f4045957f159a0464017407d80ce01f421c802501160464155807d019b1d14a40838b2ace045203ec4eb00fa0464094407d849601f404484fb0116046415580ef040a219c34a874507fa058c09680cc82c7022425e40ef811602244ab407d8116022403e8083aa9612f203ec08b023209540338089010601f401280ad025208143a28c9105a2230201dc4f115350096012803b01120aac0778b571b06364c43385a71fb903be012803b004e004c16d80ef009e36b40b18d5881df009401d8013056203bc22185d7062e36b2077c02500760b6c077802682c7175c66541298252000201dc05b01160464000825104aa009c12582ab007604a60a18157292100ee01d80891b26283416d81290d0e332c087ce9710ba3baa012c025021e016c013808b0232000401d835104aa0b6c0b184431996092c74b8cbf1dd62174343807682c7009c0458119000200ec1a8825505b60224155824b0252332c65f83ab1d2e3bac1a7885c8253004c04482b10896030c0b1820316622a5c1d683b302522b043568ad682c70e2c0b18b0307da0ecc5b841638716061a087c027021e00920b0cdad04f63562087c16105b603bc6c480130562110c2eb8dad01ba055c2f885db021d058600982b102c2110c2eb8dad009e03742f88d83115e19e403b416185b603be6658d58804b009c01280ef02c2055c4d4859c82c3004c6d685d716ae360c6ac8ccb029b0bd46a240ef811604647da825104aa009401380890562092c0778e971dd63b0c1f4868710ba110c4f285c081df022c155811900020e2c009808904fa035455282a516bd0096012805b82321d12012cd891ab2009c6d782fd089d004e02d84f900b6004c08c82ab004a03367049480804b0ac400981190e8a022c03e808304aa) (ReplayFast.packedGroup 6 0x95ca63808d03dd056602e8045294e381c39e804f02b21a142da939b04ae1a3c6f583ad039d0566022804f02b227aa012c05d008a529c703873d005a013c080861723ca08ec3d5855d086a00940c78f5904ae0bbc0d982c51211009601681010c2e011402e8e07047614b48f28173009e009434786cb075a204a0bcc30f003902060138cbf2906332c040417389be00b20b2c05d02e6059400e417380ba11542f84025847a0092030cb9b17822164094402f809e01744d280f104ae00740b98061005e47920b9c05d134a03640b98809009e05dc221856a82cb41540a6401d803a1bb40b24173809e33f20b2c01d0dea036200ec02d00ba0074258868e803b13dc0bc80270aba017470394a70886013c1798165034a0b5400e8409054e05cc10d41a582f2157402782f31ece0a9c10d85a3295617720bcc05d1c0e05949ee85ed293e49ac169817900ba013c3478e330cf240cc0d2417980ba381c0b2949f24d60b4c02782f31ece269415381231722086c019827301d2168c14980b50ce6456a0b9c04f095e12b40bd8ec31cc2361c7c4416584b612bc0b9802705060a54404825b00ba013ca4181650a5615740bc82a11f5e3d8420084eb035a0864123416582e6009c14a816504b6017402782a11f5e3d841198e61092e13ac31f8463287a0a2412785eb29463eac2d581b91f350a860278aa307d23d9c153876b126615c419a4295895a096a141c04f0a61096e12d8173050603c402782570aba134a141c173005a03c402780270a62086c221836b2641096e0b9804f26b214c410d824d054d086e02e85c90066048c5ca85cd172105ce0b98499204105ce2078173083e086c221802c8437009c0278531197e332c15f4173881e017402780270a32106c298821b0be2110c4c58ccb02e5086e28c805d0b4e1bb43474205809e03c43b5825683df04fc45440f1808a0174a53814d005a1154125825501e24154976410f8b0e5122078c02d0886013c1a280f119fa520c6658177021d018602e814c808b13dc016c02d008a0bb402e800101b209540278cb500c207bc153925b093a02f2030c4fb01b1011602e84b104b500b602e82af196a00b42ae821b052a0a22016c02d0962013c02e802d01b201140308cb5055e053412b823d1311018602e804f159a22cc10240458b7e0174027824104ad00b606c802d09f6036a016c05d0002018406c802d050603c40278045287100b6027825701e2111c14182a71b3a4d6468586e10dce00b4235850d237e1c52141c4fb03dd03761418291017603720f8cc05017e0332057c0af044505e60bc8e8482ef05dc775417983e239820bbc5011d8500c63e493830ef60544101872910e219b40bb817906824c0c34882b7024a012c01885670a9618fc03a87550f7e3d143ca82c10d6a11d2001c0032619065e001819681f7000c07d413b800604ea00bc01705bd09e6001827880f7005c03d429f8006143a144c0030511001600b8004852f005c2614295802e23f2141c00307dd0a06001841884df005c2f1426b800619ea133c0170d8d09960018a6084c7000c44b425b8006211a08bc003022d091e00189c88487000c4b74241800627ba052c003014908ee00b85ac8463005c2484227800610a2112c00307b9088e00189ae843f000c14f421b802e251a10cc0031185085e0018a00842b000c2e742138006183a107c0171bb5081600182a283fb000c76c41fb802e1c4a0fbc003123107be0018a1e83db000c94d41eb800619920f4c0031751079e00b86dc83bf000c14041db80062e0a0e9c003236d073600b88ac8387000c4c941b7802e23320d8c0170de506a600192f8831b000c0c641a58006120a0ccc0170d81063e00194bc8317000c51b4187800628aa0c2c003261d05be00192f482d3005c3b44163800641820abc0170dbd036e00180da829b000c159413f80060862099c003146904b600188ba8253000c52c412380062932090c00314a5047e0018a28811f000c047402b802e00aa08dc0170a8904660018a46822b000c53a4113800628e2088c00314f104160018a6a81ef000c52d40f38006298a077c00314c903760018a6e81a3000c52840cf80062952066c00314d103260018a4e818f000c51d40ad800628ca04bc00314fd022e0018a268113000c521407d8006290203cc00314f901ce0018a7a80c7000c51840178006005a02dc30108e5015e4c284e70729014e0048032807708741108282806700cc27d803a806700cc60c8ba3184100ee0018a6700663064397803b182a2cfc0c58dd0806700cc2768c208077135c01d4033895e00cc569403b863a13841d18c208067080c55a87dd10d6206c3bd87e3139a273c24b8c0f095a307c4918056805f12c449540258e7a242200fc1510cde10f4323831e80270c0480a400386a600ec15880130006009c019802f003e32c43cf87ef004a05c46d7906f08860c5c8434025803e004c000826f1c96055c02d401f800600cc01793d0802700cc017801f1ab20534009801f005e15ac6ac4013805e007c32d8dad0bae004a00fc65b0556000c0198171003e559c3c3401f8066000c0b88e370cb6505c00f80d1004a014c16d83bd1cd9014e019800302e215ac71b4025803e033c0648033000605c432d8053004e38dc08d8113055600bc158878704f6033411392931e76)) (q (ReplayFast.packedGroup 6 0x22d20a5c23d03a210842d3857f0296061418782c1031628543a3423d83a207ac11e8dc9030a38345ad423d881e2c7a0e8c40f0886074458f41f99e223e642038fa083a3110c20781d08297103c0a584fb01b6110c0e8c91f004e332c71b8d591dbe0744777414b881e33f4614405d80ba01da09cc303235504ae00f85d500a5041681b8120803f007c56b8297095e307200fc01f02d60a5c60e84ad1b41007e0828201052e3074029801f0e5a27441df401f8272041403489d913aa014c396847b0fba206c435801f05b6052c61181f918220da40dc812b2406534c31e95650ce107e614b84971839007e02981390bfe041423d87d92142434c3ee87c923a21cb410089d913aa0084a3885490ace16c411e868703f2007c93d423d80a6041409c8b9b052e30744ec89d51846131c1df4139852e307409c84ad1845052e14b84ad183904e6082805308f61f743968b7100d201b41008297183a27644ea83a70b020b4c5a1821105aa052c5cd94ab06822f4411e82df14320b740ec87fb03ca04e400742df852e307408280bf09e6301a16ec0530e5a041450c955501c230341fa8f590372258c608414b820a014c23d87dd0f92206c3968b7100d201b44ec89d505b6052c0f292f7024a049c9c1920317a2184c60842d5816e038c50c42d380a616142bf810508f61f7443587c916e201a403382d305b6052cab28c0d0c2e040416a8bd10cda113418f90b328be1d4c7bd42d586a22ecc8f3414b829605440a98bd118221a0c28242d383560414029847b0fc21e243ee877b173635b405d9310852f49f416a8ad705a614447ce834917360c244928297142d0b5625a82d3820a308cab688350fc642040828053233e0422167c34f02a60da4901908b0019083e06c81a301b50026004820e81670024059413b801204ea162c009120d0b0e00486748583002426642bf8012163a15ec009067d0ade0048c2c84c7002413142b380121c02120c0090481089e004822685630024a5042af801223ba0c7c009031d0ab60049454855700245ee42a580121cf2099c00902650a8e0048b148543002454e4295801230d2149c00915cd0a260048afa850700245aa428180122bd2067c009019d09ce0048aac84cb00245dc425b80122aea127c009151901e60048078848f00245e0423b80122bca119c009174108960048afc843f0024623421b91e21c2477b42198daa0e4479340f9871603e20a6c32712bd006600c8ed48207377c1758db881f3012469c40f3869e080ca2580f908f203ca07cc72d0fea03e4606814d09ea2cdc08187f501f230340a684f5166e1cb4430414da996302207cc3a30baa080c1f64077803a12b4017804f00ee524202ec0f9003a017415387d10299083e1218187244a23ba105c44304660362102cec304fa100c970800083f73b0c7308cfd0db507be1808e6083d712ac00e41e989de0ef20f3c23d08cd02ce30b8101047a479c82a9517031e0af40598df11bd6073c2d08bb2839f046c167820e834b00240a641898cd612240ec80b082ab036c000413781b602fc00040f5895a02f206fc1210e5a04da05ec04909f60e2c27b8003000207a487981ea809312c427b80bd04a202f41af804f16f2037c27d892f0d761afc1ac80f50e6220941b086cd09da04fc024849b081a009c0aa8667165206247238a6d0f6a424a05ec645003a069425c80bc82ab0e346d28a20809312c40aa403f807e01220e6c55728b506e61a78328817b013c05e403f807e0b9a0d9c05d110906b602e94a6834b12dc00e41a389ea00720bec3a506d905ce01a865082d3078419240938aa2024a0b2c5630ddd0256278801c806f00dc04a41598ab2246a078c02d201d01ce221828080c313ec257800902fa01cc03088ed003a053414d948080c301ccae1835d06ae0834885895506c2103c004833d095e199c404806110120cf400e82531a7e161c1f940738306072c12987c5281a0e2c1ae8009067a12bc1068393096a442c31680b500e620dc0ce818080e704841cf80728153079c2bc40458a4e38e2012c99706460aa200ec045004a017400e89a4804b01140124033967a02ec0774025805a137c05480250936056400e805d0b9200cc14980f10416249455787ca81e3056400e85c9183a304c59e878b01dd02a6078802d0886013ca1c816507b6009c8068e851c8e049c0544165804a03c40279439090a05940b48d971f0e391c093863d0902205ca814169804a03c40b28485005a15346d4845508b636740008d451c8e277c8fe4165804a03c4242802d088636646d88d4713c236d20acc4f9005900760ac804f003a1b8c187415982b2013c374830f0039056601685e1004a17a40fd805d029a073430a8241008a126c10240458932009200ec02d004a13dc00e805d005e0fe41324025804a01140b240f980ba2692058d59b2b89009602e814d004a0114058805d137102c6058804f01e2017407c82571a162ecc01290e5043e479c25a82db008a00b422185c913160d1427c8d8b124a2abc11240f981e2011402791e520aa342c2dc939b04ad02c62588025804a011402e82db005a110c02780f101f2342ca5382270ed60e1c058898a81f3011402e94a704090096012902101f20174022802d0d1e13e41dd40f980ba0114703804f02b2008c0d18a1101f2097c58d870d02d2) (q (ReplayFast.packedGroup 6 0x7c06f927d067a12d4558903b29b202d45c28df503cd01be046802100e608243959113226a2024087810900dd03465d28b8f0092491a046c02100e6444cadf85fd0bee1bec37e82090e5644d400780e101a203d423884fb011903d601080e1001e01cc104872b222644d4adf86fd0df617dc2fe84f701a31cac5b28bab174a10c4a6791e502022edc5d883eb0f56122421181d5104101ce00780e1025213dc064400f81c20084007812901a213ec03940d180420384007883926f617f42ff882b01a21c8408c400f8e56082488995bf223202fc83c882d105220ac41a91350dfa1bec2fe85fb0bf247243e6881f0f66201c0eb81d901c60394822845108a60f5420b854d020a047c265842f1bd220143a780f50f220aec358800f0c95047e42a87ff085d041610e82210509003e2a6841707aa04143d080f526be0a141108367001e047c21788010fe620fc3f381cd117e04ba08fc4cb07ae216c0e64105900a218c21781cd099503d63d787a104ba4d7c14240e18baa00dc00e83a31f9d037e01080df01c22c643958209222627c489a85fd160210c458740e181be2c642ea802104122c4469c91fa81bf008405d887909be1b445db4037871643cc010c021177a13ec13280df16250086010833d006e2aac090820704ca1cb450a83a30baa2ad4a3987db0df6212c36b868b016712d4404402181660994090824901c20694103847b28e21f6c2fe87b3174e3d6412c87971626008414383a309f62ef2010c2650242081c07094710bfa2e9c23d87dd103617e42fd8b590e5a0b540d280b3049203d4010840f12f225f400e80b50172533c77681450342417c5d687b92432012c16740e181c209942ea8bbd0bae2e7c27e810481c30484132847b0fba081c0d2811f0c3e02cc129801d0abe17545de85d7173e1744010840f1292286407080e501d22e9c82a9517299e185c013843303622eb42328d711011047e13285d5177a047c05e8808823f099409094cd08f503d612880b2804302cc01082650242194c4a44021972a02cc132812100e22aac1ab836116fe2024030866d0e4a161c103847b16262d6401083150fba1f843ec86fb0bee17fc2a887c90f121f345b0847d10c2041450a824903ae076444381b511024b3a059c12104ca00dc55580b3101221642598b94816700dc25a8aaa806f0484132816b006e2ae423d87dd0f921cb416a8b7f02a2069414580f5023e01a4036897d03ca21dc8599383074e159c3a14037834a03d409080b302420804132815b08f61f840d2902b175a054c0ee872d143203d408f806912f225f401b81e482b7089c07a811f00ce05ac3f585a704ad02ce07480b281eb09940908201172a1fd440480f5177a1754098c3a307d9047e1328121040205ac07f87eb023e17d43ef91390716012429f8bbc823f05ac07f8ab9024208043f2888b16c202ce0598ba681ff01dc6c140d9895e047a06bcc850096267a046c3a10521021e55f8be8810314c416d81bb19b101de0408077010e07ac22e408780ee023412880810886103c04381eb004e332c7368662812b288c17a8762810f023403b840f0102094422180270002332c01781432902333c1704077811a021c12880810886103c22d8027199601dc0e18e6d0e7e09ec7c4408d84a20204221841d083e103c046802700563b7c7da856502ee09d2046c41f1dd5020604680d70002107420f840f005e0944125809502860eac1a7808081af036c0e580430352083c3a44077804e3ccc03b802a812b110c04a9481030a1d2204ac4431c1a401c05390728103009c0008fb5192621740d0407796f6332a017c01d095600ba027c4f3124900be0278077034a00bc0d180d720aa065c0008081012a0bcc13540d7809e05e2017c02f0103013c1878077803a12ac00e89c50dda035c0d280d9035a00bc22182db0102092c7ac802725da0a9c665802b00ed020601782db01b2110c06b81a5009e009c07f8ccb01023b0a07fc04f010250e206bc01d095a069414c89d3036603fc027896904464a041b88531004e035c1058f9e81ff013c5d940d7836625a400e804f0446223c940817b022e0dc41538001137e13bc1214081803a12b424b84af03661d2c153817a8057009c77782551dd6152c0158e372906020420792c10b0e0164a97816b030633f49278ee8810338dc77782551dd600ac07f80d701023bb44ff85d3225a238488340ff84aa09440bb408184aa020477540d7a906013c67e81748103056c2d9402b804e3bbc12a8eeb0a9638dc01588bf0fda1fa441f880303e602040278ec2810338dc77788bf0fd2200c12a8eeb0a963bb404086d305fe2484147402b84aa010c20782a700b20294a97802b030612d424e817f02ee266c69280ff02610206040854d01ae22fc3f6883f0fd2200c0f98251040a3e240a181cb0001035e06b8e871c6e09f40008e3706d60b6c4708e7f02be1e1a06bce870886505c3e78e3701ae072c13d8e6683e70be4315868b0b11020612a8e850102013c00e8fab092e12ac02982a71dd6349492d86550a5607cc22184a48103095480985571d0a0204775822919260a9c02c840f2a5e02940b5950900f5020612a823d0102324c22194fc847b02042219007030a010c13c408184a2035412a808083a3205477641af85320692020cf2b008206bc808415782ae) (ReplayFast.packedGroup 6 0x10412a81a5051600b400984ed025600bc00e8eed19263eb482f8f2b1b260b6c77c40658e721a8a02dc1a5002613b40958053003a033410382c308d21f6c60587b31eb2096414381f109e60852020c01309da007c02980410afe12b450a80cc8093069427684590662011e10883ba8083007412b802d802613b400f812b005e0074129802d04a236cc6b48d5f0a9e159c0768841207e06941458ef91ef633fc11b82db0752011c6d183111b1212bc1db83630e7219dc22c84a10e9500b601680cd002613b400f812b00a600bc00e820707460b0c3ef884d1e2a3cac82f805c805b12b4009c02f003a010427d812b0092094c12880131abe3a6c779957b00b9004e016804109f601241af825104a6003c095822b00b600b4024835f001e010427d812b005e004a02dc02f003a3524745805d1c89012602084fb025606ac017804904aa01940488e611f6e016c7d94091808213ec095802f202a01040d584fb0256012412a802f008a01940488d49122e366a048c559034a0a2c017801d13d21e6481f80911c8a05c443a86588123012c90c8343046901960178045003a357c74d8ec91c76012c0b883e0809300b4020801d04ae0124187802d096a0194020802d09f6007412b8049075a0b6c095802f022e3ed4048919310a241dc559879f05e2260c3f7821925b23c82048c2db005e2bb48678ff10626332a032c04109f604ac0178ef31c7600bc764801d1d3640547fb88450fde22fc76d404989f604ac017800f2956015c02484b52356045c04a8eec80933b447c582f51ccd0106020825104aa012401680ad1f6a02f4056802f003a04ac03282db061e23e457682f110ba41dc76d4065808a003a024c44303ee0552020c04104a601bc020802d0092069412980b3017a0eec165806504cd01260208253005e003c2989195123e3cca022c21b1d9207bc7db4041805a00bc00e825706c20d7c0d2800f01f20a2c02483bd076a024402280411ab9011600780530bae011427b813c808b1a5c0224091805a03e40d2828b00920ef402980c90bae0242064c02f20be003c064805d1abe40541808d488193003c017801d1d363cbc1808e4480bb0694145856725290126017801d00923f346c4812b1da23c6407687a3190900b660d80cd0412014c3959113226a042493e401d803a12ac00e84ed019206bc016805c819306bc064401d835e0074064c02d2901031e6388191082e32947e68f5d04da3b92016c24900de072c06d81a5053208fc120824d049200b422d8f9101660dd406382cb2add031e2e3855f023502ce185808c805b00b422a802d08ae2314a40402d849200b40c6806e805b2314016948081631c7c2ea8f46815b01dc0a740a199fa003a046c531001d01be179830f001d018e0318037050208240378225111220d43f1853e80df018c037823b011a13ec127408d850200dc05d86d080df013426f83aa80c7013427583aa809b0134031806f0449018e01b804d00c60a0410480bf111217648e5882b01ce03a440382a10e2e0a4a031c037009a13b411285d9095a0a2438e8063049e1e2c26b823a80c7084402684ad051213b411285d9006e02fc0d28207156a0e8c8c087dd0fc21f6c11d87c90ece1ecc0cf91ad050e0a4c12c861702023d648f3849703ea08bc15582ad2876096a026c037009a018c27d84ef0bae084c0988af8811700040c28fce80e72bfc2768af680c700dc05f81a500c601cc2eb803723522e8c27d8aea80e7175c03181ab088601cc24c8511003a00dc00081df2a5e009c8568e87222620bc42680f10a0e189411c80a080e7018c0398ba309f62bba039c5d7006e110c045807310321bc2045c511003a082400091e503be54bc1f5923b1a1636b4013818920223cac77684171e3901ce01b840f0bae46a4104872b22260d6c83c91c92b7e20ac0ec80e301ca411437e85fb0bf21ecc403810508a611442a6811f08461c9c245406f89f6018e01b804d888604da01bc04d022613b40568037155e022a026c133006e0134031808b02fa4512026c4d7015a00dc045813309c207fc089403789de00dc27d8112806f2e8c0564021840e0f343ee886b10361dec0a9914729a606e4901800d009a01b42c083f50ede41b2007c00f0956003c01084ad1011008600784ed00de00dc00f87f500422ac2037c06f006e01cc2c38a1480e7003c03780370746081c27682b307d901be01b805300de0084139807100e60afc00784ed0746091a039c497001d00de01b806f895a003a01bc00f01b2202406780370246161c1d340378956003a010c4af001f008401b800f00de532c40480491746091a037c00f004201bc55782a280df003c13984f9001e033c0108233017e2abc15180b3041a1a1cab6882f106a17d43f1810b2102019c81682bc801f003c01b80730092008493e90f3074201ba041c0770105003e01b80730092202400780210192023434080c90042003c04680b101ca031c0b585d70ba2119401340c9818e12cc09140c780421cac06880c9018e450441a87e325b5032600785d701a2032427e807281a3008401b80730092202400785d7003a444c4168b7910d6069455783f1260a2c1c27e8b7c811b09fc879407381c204a40078e8d09f2037a037c4fb0699003e07080210e5600dc00780730412444c88c9135011a0344037804916ca)))) (q (q (ReplayFast.packedGroup 6 0xdf41864049800a1a1c14d800900b60d8c16d802b04c2029c14e84ed1aea0c3402882c9059601340248019089220ec0b2404d859213b410884dd09e6224c28d81df12ca257a024c12b005e036c492828c803300bc00c402b814e02d414e802f219e09a429a802b09da125c03284eb0256285c045402b800a1a1c14d800900b600ac1b180a704d214f418681690af204fc4e0402b8536002402d80050d0e00741a8802b09da010e25e896302ce15e409f402b801e00bc5c68e3d1f9a36240d3841702550026024802b05360024026804304d214f404c8251000a1a1c0fe808305b202ca021c04d001200ac7588251053a0a6c0028687005e0eb40ce837101f60ec4007888f00c20a9404181c900ae010c095404d89de00261288009001e465429840098056094414d80050d0e00740048705009a1364134888f075e0dc407d82a5066a147c24b88a8809b098437583ba801315cc0158eb104a20a740028687005e07240008143054e01aa002c005095a0022002c005096a002200bc02f13b9004e01781c0800b0024026801304aa001400b826f04aa00bc0834017834a00bc14e8106800b004c12a804d04a600242cf8599034a005c01784950d3a1a6414e88c9113e116475280050615004e00b800900260074033835f04ae045c0fe816f009e01cc1b882690a6a14f416c91d5119e0a9a039c00910de019e00b801d00ce095c08b804f0166005c8d584fb2329019e009825100f10136009801d00ce0134039825700f301040048017034a0a7403c8ea510d101e60048017034a0a74372886880e70134038c2530141013600b838b001200bc16d835f00e23ccc05e80270f0e05c4026806306720dac9a4407180120d7c00e806704ae069414e85990b3e01c400b83710faa001600285c303322572038c86f001101be879807c80cb528c1534061822e029403d405b803a095a00bc01700930944037402b815602ba00bc06f034a0024009802f04a61a7c34d835f06b2031c1c28667001d0026015800900dd00460178748801300ac024801100120694017801d11a2095c158801705521c4467e9481229a003c0e581ed1acd005e0158009009200740598257056223fc0d2829d06e24abc13482d70766005a015c01300560044004825300c20d7402a804100b30d740d2829b12d6060202ac055001d012601580110012004c024825300c20d7400783bd00ab399c766830105690126024801100120694009802f003a01bc1de83bb135601641b88f590552009c3c394811e66036c0e98443258e015202cc30b0779015632a9320809300bc27c82b700aa3eb474390ad202a0654078402b871600441cd800f06ba0c3a008c01300920164008802b00e20e8c04b402b87462bfa008c02f0022004c024826300b200ac7e7405989ee13ec06e815480ab002401782b71b59012600480111b12011e0178160802300240088047005e000c0e04047808e00441c58009002600bc6d6804900aa01e404e821e80ab1754a5b809680930a542ea8c3680230694009838b0022098c8f28049006e045410191390bfa1f84a398831005644542768110809301c4a5b8ae8808f06948f2801180aa004412980090026016425e84ed008e124c02d83510a36012202dc00f235625da023c4bd09da069402a801104a6002400980471d62016c382839d03d20d444c083770a3a0f6202dc4ed027200bca31890b242e06f416d8e471f0e48bc91888e680b3069402a829d091e123424b889f034a0a6c15284590269011e276825f008e18da02ac01104a600240098041805e3cf41ed8106805717541628071012d0046004802b003a095c0d288ff0036002401780111b063eb413185d503f63eba008c01d0012095c47f857f002600bc5518187002201c432e810680570694004801d04ae23fc00d857f002600bc0158187002201c40e0402b805e2c8200dc01d23aa1d2c357801b199212a2008c187055e0e2c50a92dd00e500260048055008200ac08b801104a20694017801d002e00048f28371028626fc121400980aa0104015811700220944004801706e20ebc0464009834a0154020802b022e00441c5825504a200bc00e83bb06e2098400482450abe073a004c251005e00245904055808200ac08b804f805e5202004c009030e03a4075402b802202b40088041034a00bca40829b002e0ddc447401780020e2c1dd84ed21e6076a008c25500260044027801700fe09440d2802f003a52040c782a7053606dc6924017841a021403f816b035609440d2802f003a00ac0c79463054e4bb46928cfd0a6a0574957801708761e1a027c041075a0354007401184aa004c15380410026013c0088059075a003c1d8816f03fa09440d2802f00b64b1c02a80810145016e1d6800f076200bc00e8f5906e2015c27c82b680b3045c0b7825504a200bc00e82a700b2288c1348535031e102202cc01d09f6063c02ac3eb1ece0abc0438187016203aa027c04103fa069404780fd00aa23b2021c02f001e2a8c01383cf0a5225fa020c02d0086010405681a5005e1d2413c829b01510106016952f00b209541538012805b00bc6464013805a0104009802f009e0a7c646404f805a010412a81a50516004c276812b0886013c017801d1da23f3478c854f11c63efa016c013005a0e2c02d804104aa019433c84b9022e) (q (ReplayFast.packedGroup 6 0x1e00d8019005e519400e807704ae00440d2828b081e001c02581e300160a6c14e8025077a0edc7528021033a21f46eb83112a6205ca012c3031dea38e401f8eb6801706941458019081e004400e807704ae006c00381e3009600bca328aed030a38e4221885f0fce40fc11a83111dea00fc75b83030a71001e0179465034a0a2c00e8e99004a0614716844310be1f9c3f887ad0eee00ac7478007060600a2003c5b1016a00d41de83b703560d9412e80070016027c04d954f028208040b6847e805738b409c80299d2200fc74e4025805e00746e382f1001a18840d587f10eee00941818e9d1c5a209c748402584ee007419e91ab1d2238b40498e9c8037006400e8011034a0a2c207827d04e2006c012802903c6377401582db2356040a015c1a50516078c017801d081e193c6654029889e005e0178aed05b646ac01c82eb002d00967e681e30049006e00c801d00220694145840f00363f340f18e67122e3c6a011c7a9003f1fbc1bf401b803200d40179465003a01dc12b81a5081e06142218ccb10be0b6c1de802100360f2479e401b84e20074780401980ee00442078d890032006c0c28443003e332a010c18501a6032c0df8f3b0a260a6c0ab887c803f01dc0088d8905b600bc0838d4502be0bac6bd401b84fa000200cc0771ab10046008802f28c6007403b838b034a0a2c01380470042142400c827b00a100667958eed1d0e321417d9360802b0e2c0164011802212cc03b841b04a6052c0004011871600bc05a8c8c801f01140074005800a0692007cccb004d003600681a5000a12ac259800e801b004410181a5000a00bc00a80bb016e02fc05c8019003e24a4141892d096212641e281db16a21f7433581531bb206e41b4881b098a121c00680690aca152c00d401f802249f200dc12702b2422c06285cb1db500560d28005095606940028011002a01dc03780c1003a095c05a81a5000a103c145802f1926051497881a0803306942558004802b02d40d28005081e0a2c017801d04a6106c07f94970f1e42b40fc827d1d2a283a008c16b016a06940028077081e0a2c00e833d04ae169c121801103160b1c118801501860064465834f01b90066017801d05e2125425f8dee802b0d3c0444011834a001419e801d04ae169c121859b0b4202d4017887b01760d3428182c721c1003e01b80bb21e62a2a004c02f003a0dca002c00f000a0044129830e800b003c00480050d0e005412988ff0cba003c0048019015a005406d844303a60b6c00f87fd2096162a00ac009003202b400f80150536010200ac009003202b40e9801f005e007400a8f5909824b1c1544015801200640b180a70a26003c056801d04ae0d7406d81ed03a60014343801f002a006c25e84ed131e07d428f805e8037125c09f81f506ee180a00ac029002900660e58008801f00240388011030a55bc004807103960042004c04f0032003c00480050d0e23fc1588253003614c414e801d06e20b5c134401b85e6003a00cc02d009e0014343800911fe0ac412a8253003e02ccac7826900460b6400d802f2642000413e935680130064015801f07b6003c00f8005009e00240a280308033007c002802b0b0e013c004801107160a2c01782db1c8e3e1c345901b28720d74181921700c606f442881250f3233ac81f8019038100ae0278009003e00bc0154031869650e200ccc850571004600c8010805704747634029891e0a9a010c02f0051007e0028687005600ec01080050d0e00ac029801f0256175c2768a0724fa302407780e90dfe13f4019401f800a1a1c0158021006213b4021801f00a60e8c0a44043803e014c002802f0bfa3eb407983a307a604ec1ae800e80430014343802b004215fc01dc00500a6533493e83a708f600dc25780ee804300747ac80050d0e00ac93e800900422eca018c57f05160074018825100763d6400c913d004100ee02980050b021c94343802f003a07446d68f2b01ae3214025816b0f5212f43fc8759090a490403a8f4701e500c60028687005600bc7d6402180860b6c00286870056014c392801907160a2c12c835d06a20084077821315a22f2c1e382b9286a0b8c0a886930fba1f642a581e500da32143e487cd0f521e9c9c18775107e1f04092945f08ee066c0a3402180320d441ae80050d0e00ac12c84ed004213bc1dd402189da04ac16d838b075a125c00280530e4a1a1c1e387dd0fb61f7c3f187b3109a00ec010812d006e03dc01882168043001402987250f2e189c54380211671010e00c800900b6010c27681e88087003c00280ef040e010c0958d6b003d010e00286870056014c392838b078e1f643e6800f00860e2c02c8357076213a45e58bed2372304a021c29b000a1a1c00e8363097a258c27d813e80570a2c0864019803205ac004829b051600ac0c0835d0326003c172804307360152021c01d0a120e6c6c48e6701ae3c141758e928057002402d4019803200b2012c02f003a2cb474940198012016c00c8351001e00941938666804b0a6c004805b005600641a88043001e0a74002868700920094333404989da0d440f0851f121641ec0a6404385360014343801d00850066015829b0012016c14580050d0e00bc00e836305b6012402680270032113c7758d591dda01460f18e9680330014343801905a207d40e3813e809b) (ReplayFast.packedGroup 3 0x6a00cc1a505163d8c0134009805e3f346c480091c21002e003801d00ee00440d2828b005e103ca31800b1f9a36247df8f1900463212005c40f00ee007401781a505160044003800b0032006e7908e45122e3cba00cc077003a095c284840f005e06941458011000e002ca3184b300323fc47458917202d00660c28443034a0a2c01785670032366c66583e504ea0b6c3f3868725ca0d8a00cc18508860694145802f190a01743d4903f0d0e1fbc3cc885f045a0b6c4d083bd076e0d8c16681c501a600f2005d4631da23bcc74d8edb1abe061464284430809001e0138011034a0a2c00e80190036001c7e681e31d25))) (q (ReplayFast.packedGroup 2 0x2601790ad034a0a2c00e800f0011002e0178c3e80133a6c6af8ee30b82101c76d4007805e001c776800b000e00bc03b8011034a0a2c20794630012007c00d80191fe238ac00b8ccb017e4fda00fc077000e00bc2078d9b202a245c6a44019805e518c0d2828b0036321400c87a9003e386200dc02f003a) (q (ReplayFast.packedGroup 1 0x1e25981a5051600bc03b840f000e106c12991e5029642b40058009001e00bc00e8027000209f40d084071dbd003e03b80070836094c259814b0025) (ReplayFast.packedGroup 0 0x140038003000e13ec00a800d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34251 : (runProg 6 (evenMask 217) (s34251,get4 s34251 0) p34251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h40 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R (R (R Z7781 u40 40) u104 104) u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),Z4688,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1810,Z5757,Z1810,Z1810⟩,⟨(R u63 Z2820 63),Z6973,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u84 Z177 84),Z3880,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4906,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2107 u42 42),(R Z6098 u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4116,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1308,Z5088,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6562 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7300 u40 40) u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4410,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1494,Z5518,Z1494,Z1494⟩,⟨Z2652,(R Z6819 u98 98),Z2652,Z2652⟩,⟨Z3445,Z7630,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4728,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5787,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2880 u40 40),Z7014,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3971,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),Z4965,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2274 108),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3117 108),(R Z7191 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,⟨(R Z1366 u31 31),Z5123,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2509 49),(R (R Z6646 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z7360 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4466,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R u22 Z1514 22) 32),Z5556,(R u32 (R u22 Z1514 22) 32),(R u32 (R u22 Z1514 22) 32)⟩,⟨(R u84 Z2689 84),(R Z6850 u105 105),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3496,Z7658,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z951 84),Z4764,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1923,Z5869,Z1923,Z1923⟩,⟨(R u49 Z2926 49),(R (R Z7058 u74 74) u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u22 Z264 22),Z4016,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1260,Z4992,Z1260,Z1260⟩,⟨Z2312,(R (R Z6322 u40 40) u104 104),Z2312,Z2312⟩,⟨(R u127 Z3162 127),(R Z7229 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4320,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1398,Z5155,Z1398,Z1398⟩,⟨(R u113 Z2536 113),(R (R Z6731 u74 74) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7441,Z3318,Z3318⟩⟩,⟨⟨(R u110 Z706 110),Z4556,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5585,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,(R (R Z7696 u98 98) u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,Z4859,Z1064,Z1064⟩,⟨Z1996,(R (R Z6002 u40 40) u104 104),Z1996,Z1996⟩,⟨(R Z2990 u42 42),(R (R (R Z7111 u40 40) u74 74) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z300,Z4064,Z300,Z300⟩,⟨Z1291,Z5026,Z1291,Z1291⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z6466 u40 40) u104 104),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u110 Z3211 110),(R Z7262 u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z551 79),Z4366,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1440 84),Z5427,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2594,(R (R Z6763 u82 82) u122 122),Z2594,Z2594⟩,⟨Z3393,(R (R Z7571 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z743 79),Z4608,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1733 u42 42),Z5648,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2787,Z6921,Z2787,Z2787⟩,⟨Z3618,(R (R (R Z7741 u40 40) u98 98) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R (R (R Z7802 u40 40) u104 104) u122 122),(R u1 Z9 1)⟩,⟨(R u15 Z767 15),Z4698,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,Z5764,Z1814,Z1814⟩,⟨(R u127 Z2834 127),Z6980,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3885,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4912,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z2214 u44 44),(R (R (R Z6142 u40 40) u74 74) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3073,(R (R (R (R Z7157 u40 40) u74 74) u104 104) u122 122),Z3073,Z3073⟩⟩,⟨⟨(R Z375 u40 40),Z4132,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5103,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6590,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4422,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z5528,Z1499,Z1499⟩,⟨Z2668,(R (R Z6832 u40 40) u104 104),Z2668,Z2668⟩,⟨Z3456,(R (R Z7636 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4737,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1879,Z5812,Z1879,Z1879⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7021 u40 40) u104 104) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3980,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,Z4971,Z1181,Z1181⟩,⟨(R u108 Z2278 108),(R Z6226 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3126 63),(R (R Z7196 u82 82) u105 105),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4173,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1377,Z5129,Z1377,Z1377⟩,⟨(R u49 Z2524 49),(R (R (R Z6652 u40 40) u104 104) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7380 u40 40) u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z669,Z4482,Z669,Z669⟩,⟨(R u22 Z1518 22),Z5564,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2694,(R (R (R Z6863 u40 40) u104 104) u105 105),Z2694,Z2694⟩,⟨Z3505,(R (R (R Z7667 u40 40) u104 104) u105 105),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4803,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1934,Z5879,Z1934,Z1934⟩,⟨(R u49 Z2932 49),(R Z7073 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z277,Z4028,Z277,Z277⟩,⟨Z1267,Z5012,Z1267,Z1267⟩,⟨(R Z2317 u46 46),(R Z6346 u122 122),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3166 127),(R Z7236 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u42 42),Z4334,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u32 Z1406 32),Z5162,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u49 Z2542 49),(R Z6746 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R (R (R Z7446 u40 40) u98 98) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u110 Z713 110),Z4572,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5611,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2753,(R Z6902 u82 82),Z2753,Z2753⟩,⟨Z3575,(R (R Z7705 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3859,Z146,Z146⟩,⟨(R Z1074 u86 86),Z4866,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2002 u40 40),Z6022,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3023 63),(R Z7125 u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4074,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,Z5034,Z1295,Z1295⟩,⟨(R u110 Z2384 110),Z6486,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3218,(R (R (R (R Z7272 u40 40) u82 82) u104 104) u105 105),Z3218,Z3218⟩⟩,⟨⟨Z562,Z4376,Z562,Z562⟩,⟨Z1467,Z5464,Z1467,Z1467⟩,⟨(R u49 Z2610 49),Z6777,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z7586,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),Z4620,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u42 42),Z5652,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2796,Z6933,Z2796,Z2796⟩,⟨Z3633,(R (R (R Z7752 u40 40) u98 98) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R (R Z7830 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z4708,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1821,Z5778,Z1821,Z1821⟩,⟨(R u127 Z2847 127),Z6990,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3902,Z194,Z194⟩,⟨(R (R Z1150 u24 24) u31 31),Z4920,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u108 Z2225 108),(R Z6174 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3094 u44 44),(R Z7175 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4140,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨Z2454,Z6618,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z7341,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4440,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 Z1503 32),Z5543,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2672 u20 20),(R Z6839 u98 98),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3463,(R Z7644 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z4746,Z934,Z934⟩,⟨Z1899,Z5829,Z1899,Z1899⟩,⟨(R u88 Z2892 88),(R (R Z7040 u74 74) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3996,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4978,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6298,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3137 63),(R (R Z7217 u82 82) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4178,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,Z5136,Z1387,Z1387⟩,⟨(R u113 Z2528 113),(R Z6706 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),Z7411,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z683,Z4496,Z683,Z683⟩,⟨Z1536,Z5576,Z1536,Z1536⟩,⟨(R u49 Z2707 49),(R Z6871 u105 105),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3527,(R Z7675 u105 105),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4818,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5954,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R Z2961 u105 105) u122 122),(R (R Z7097 u74 74) u98 98),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩⟩,⟨⟨Z288,Z4036,Z288,Z288⟩,⟨Z1282,Z5017,Z1282,Z1282⟩,⟨(R u110 Z2330 110),Z6414,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3188,(R Z7246 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z518 15),Z4348,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1422 84),Z5179,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2546 49),(R Z6751 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z7458,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4580,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5616,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u22 Z2766 22),(R Z6908 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3593,(R (R (R Z7717 u40 40) u104 104) u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R u22 Z1083 22),Z4878,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2025 u104 104),Z6043,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3037 63),(R (R (R Z7131 u74 74) u98 98) u105 105),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4088,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1299,Z5047,Z1299,Z1299⟩,⟨(R u110 Z2388 110),Z6522,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u63 Z3232 63),(R (R Z7281 u82 82) u105 105),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,Z4392,Z579,Z579⟩,⟨Z1478,Z5472,Z1478,Z1478⟩,⟨(R u113 Z2624 113),Z6784,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3415,(R (R Z7591 u98 98) u105 105),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z752 79),Z4636,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1772,Z5670,Z1772,Z1772⟩,⟨(R Z2803 u86 86),Z6937,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3641,(R Z7766 u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z810 u96 96),Z4718,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5783,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2855,(R Z6999 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z201 1),Z3938,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),Z4957,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6194 u82 82) u98 98),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3105 108),(R Z7185 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u88 Z391 88),Z4152,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1350,Z5114,Z1350,Z1350⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z6631 u40 40) u104 104) u105 105),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),Z7351,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4456,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z5549,Z1510,Z1510⟩,⟨(R u84 Z2682 84),(R Z6845 u98 98),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3488,(R Z7650 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z4750,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1918,Z5853,Z1918,Z1918⟩,⟨(R Z2906 u104 104),(R (R Z7050 u74 74) u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u22 Z259 22),Z4004,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1247,Z4987,Z1247,Z1247⟩,⟨(R u108 Z2287 108),Z6306,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3151 127),(R Z7225 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z462,Z4186,Z462,Z462⟩,⟨Z1392,Z5151,Z1392,Z1392⟩,⟨(R u113 Z2532 113),Z6716,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R (R Z7427 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4504,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1549 u96 96),Z5581,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2732 113),(R Z6885 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R Z7688 u98 98),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3837,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,Z4825,Z1023,Z1023⟩,⟨Z1960,Z5986,Z1960,Z1960⟩,⟨(R Z2986 u42 42),(R Z7105 u74 74),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z296 u86 86),Z4048,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1287,Z5021,Z1287,Z1287⟩,⟨(R u110 Z2376 110),(R Z6446 u122 122),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3200 u46 46),(R (R Z7254 u82 82) u98 98),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z543 79),Z4356,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1429 84),Z5189,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2550 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R (R Z7472 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),Z4587,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5630,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u22 Z2773 22),(R Z6915 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3614,(R Z7733 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3874,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u22 Z1093 22),Z4899,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2095,(R (R Z6075 u40 40) u104 104),Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z7137 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4104,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1304,Z5053,Z1304,Z1304⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R (R Z6542 u40 40) u98 98) u104 104),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u63 Z3237 63),Z7294,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4405,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1482,Z5509,Z1482,Z1482⟩,⟨(R u113 Z2635 113),(R Z6808 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R (R Z7598 u40 40) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z759 15),Z4648,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1796,Z5702,Z1796,Z1796⟩,⟨(R u63 Z2808 63),(R (R Z6964 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3649,(R Z7775 u122 122),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,Z7794,(R u1 Z5 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4692,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1811,Z5758,Z1811,Z1811⟩,⟨(R u63 Z2821 63),Z6974,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u84 Z179 84),Z3881,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4907,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R Z2108 u42 42),(R (R Z6102 u74 74) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7152 u40 40) u74 74) u104 104) u105 105),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,Z4118,Z349,Z349⟩,⟨Z1315,Z5092,Z1315,Z1315⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6566 u98 98) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z7305,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4412,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1495,Z5519,Z1495,Z1495⟩,⟨Z2655,(R (R Z6822 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3451,(R Z7631 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4730,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5788,Z1871,Z1871⟩,⟨(R Z2881 u24 24),(R (R (R Z7016 u40 40) u104 104) u105 105),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),Z3974,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),Z4966,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 Z2275 108),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3119 u122 122),(R (R Z7192 u82 82) u98 98),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z411 1),Z4168,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1369,Z5124,Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7363 u40 40) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4468,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z5557,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u84 Z2691 84),Z6854,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3498,(R Z7659 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z4766,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z5870,Z1924,Z1924⟩,⟨(R u49 Z2927 49),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u22 Z267 22),Z4018,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1262,Z4993,Z1262,Z1262⟩,⟨Z2314,(R (R Z6323 u40 40) u104 104),Z2314,Z2314⟩,⟨(R u127 Z3163 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4322,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u32 Z1400 32),Z5156,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2537 113),(R Z6735 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z7442,Z3319,Z3319⟩⟩,⟨⟨(R u110 Z707 110),Z4560,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5586,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6898 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3560,(R (R Z7698 u40 40) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),Z4860,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1998 u40 40),(R (R Z6003 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2991 u42 42),(R Z7116 u74 74),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),Z4068,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1292,Z5027,Z1292,Z1292⟩,⟨(R u110 (R u106 Z2381 106) 110),(R (R Z6467 u40 40) u104 104),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3212,(R Z7263 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z555 79),Z4368,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1443 u96 96),Z5429,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2595 49),(R Z6769 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,Z7576,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),Z4612,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1734 u42 42),Z5649,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2790,(R Z6922 u98 98),Z2790,Z2790⟩,⟨Z3619,(R Z7746 u98 98),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,Z7815,(R u1 Z12 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4700,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1815,Z5766,Z1815,Z1815⟩,⟨(R u127 Z2837 127),(R Z6982 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3886,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1129,Z4917,Z1129,Z1129⟩,⟨Z2215,(R (R (R Z6143 u40 40) u74 74) u104 104),Z2215,Z2215⟩,⟨Z3086,(R Z7170 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4134,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),Z5105,(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6594,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),Z7332,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4424,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨(R Z2669 u20 20),Z6836,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3458,Z7641,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z882 22),Z4738,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1893,Z5813,Z1893,Z1893⟩,⟨(R (R Z2885 u24 24) u40 40),Z7034,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3990,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4975,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6230 u82 82) u122 122),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3127 63),(R Z7199 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4174,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,Z5130,Z1381,Z1381⟩,⟨(R u113 Z2525 113),(R Z6662 u105 105),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R (R Z7381 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z671,Z4484,Z671,Z671⟩,⟨(R u22 Z1520 22),Z5565,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2700,(R (R Z6866 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3506,(R (R Z7670 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4813,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1943,(R Z5887 u82 82),Z1943,Z1943⟩,⟨Z2935,(R (R (R Z7075 u40 40) u74 74) u104 104),Z2935,Z2935⟩⟩,⟨⟨Z282,Z4030,Z282,Z282⟩,⟨Z1268,Z5013,Z1268,Z1268⟩,⟨(R Z2318 u46 46),Z6402,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3175,(R (R Z7238 u82 82) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4336,Z512,Z512⟩,⟨(R u32 Z1407 32),Z5163,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2543 49),(R (R Z6747 u74 74) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7450 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u110 Z717 110),Z4576,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5613,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u22 Z2757 22),(R Z6905 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3578,Z7710,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z150,Z3860,Z150,Z150⟩,⟨Z1075,Z4867,Z1075,Z1075⟩,⟨Z2015,(R Z6026 u122 122),Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R Z7126 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4076,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1296,Z5035,Z1296,Z1296⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z6490 u122 122),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u110 Z3219 110),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z565,Z4384,Z565,Z565⟩,⟨(R Z1468 u31 31),Z5469,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2621 113),(R Z6778 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3410,(R Z7587 u122 122),Z3410,Z3410⟩⟩,⟨⟨(R u79 Z749 79),Z4628,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨Z2800,Z6934,Z2800,Z2800⟩,⟨Z3635,(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R (R (R Z7831 u40 40) u104 104) u122 122),(R u65 Z20 65)⟩,⟨(R u79 Z789 79),Z4710,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1822,Z5779,Z1822,Z1822⟩,⟨(R u127 Z2849 127),(R Z6991 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3918,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4952,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2235,(R Z6182 u82 82),Z2235,Z2235⟩,⟨(R Z3095 u44 44),(R Z7177 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u88 Z382 88),Z4142,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1343,Z5111,Z1343,Z1343⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6622,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3259 127),(R Z7343 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4448,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 Z1504 32),Z5546,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2673 u20 20),(R Z6840 u98 98),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3464,(R (R (R Z7645 u40 40) u98 98) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z937,Z4747,Z937,Z937⟩,⟨Z1900,Z5832,Z1900,Z1900⟩,⟨(R u88 Z2898 88),(R (R (R Z7043 u74 74) u82 82) u98 98),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4981,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6299,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3138 63),(R Z7218 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4180,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z5137,Z1388,Z1388⟩,⟨(R u113 Z2529 113),(R Z6710 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z7412,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z688,Z4498,Z688,Z688⟩,⟨Z1545,Z5577,Z1545,Z1545⟩,⟨(R u49 Z2719 49),Z6881,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,(R Z7676 u105 105),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4822,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5962 u82 82),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2966,(R Z7098 u74 74),Z2966,Z2966⟩⟩,⟨⟨Z291,Z4040,Z291,Z291⟩,⟨Z1283,Z5018,Z1283,Z1283⟩,⟨(R u110 Z2331 110),(R (R Z6422 u40 40) u104 104),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3195,(R (R Z7247 u82 82) u122 122),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),Z4350,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1423,Z5185,Z1423,Z1423⟩,⟨(R u49 Z2547 49),(R Z6753 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7459,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),Z4584,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5621,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2767,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2767,Z2767⟩,⟨Z3594,Z7730,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u22 Z1084 22),Z4879,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2027 u104 104),Z6058,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z7134 u74 74) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4092,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1301,Z5048,Z1301,Z1301⟩,⟨(R u110 Z2389 110),Z6526,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u63 Z3233 63),(R Z7290 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z582,Z4400,Z582,Z582⟩,⟨Z1479,Z5477,Z1479,Z1479⟩,⟨(R u113 Z2632 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z7594 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),Z4640,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1782,Z5671,Z1782,Z1782⟩,⟨(R Z2804 u86 86),(R (R Z6939 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3642,(R (R Z7767 u98 98) u122 122),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,Z4720,Z811,Z811⟩,⟨(R u108 Z1852 108),Z5784,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2859,(R (R Z7002 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z206 1),Z3950,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),Z4962,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6198 u82 82),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3107 108),(R Z7186 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u88 Z393 88),Z4154,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1355,Z5117,Z1355,Z1355⟩,⟨(R u110 (R u108 Z2492 108) 110),(R (R (R Z6632 u40 40) u104 104) u105 105),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨Z3264,(R Z7352 u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),Z4460,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z5550,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u84 Z2683 84),(R Z6846 u98 98),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3489,(R (R Z7653 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z4754,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1919,Z5859,Z1919,Z1919⟩,⟨Z2912,(R (R Z7051 u74 74) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z261 22),Z4011,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1254,Z4988,Z1254,Z1254⟩,⟨(R u108 Z2288 108),Z6307,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3152 127),(R (R Z7226 u82 82) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z470,Z4188,Z470,Z470⟩,⟨Z1393,Z5152,Z1393,Z1393⟩,⟨(R u113 Z2533 113),(R Z6721 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),Z7432,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4506,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5582,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2733 113),(R Z6886 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R (R (R Z7690 u40 40) u98 98) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1025 22),Z4828,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u110 Z1970 110),(R Z5990 u98 98),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2987,(R (R Z7106 u74 74) u122 122),Z2987,Z2987⟩⟩,⟨⟨(R Z297 u86 86),Z4050,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1288,Z5023,Z1288,Z1288⟩,⟨(R u110 Z2377 110),Z6450,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3201 u46 46),(R (R Z7255 u82 82) u98 98),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z544 79),Z4358,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1430,Z5190,Z1430,Z1430⟩,⟨(R u49 Z2551 49),(R (R Z6758 u82 82) u105 105),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R (R (R Z7473 u40 40) u104 104) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z739 15),Z4588,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5639,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2774,(R (R Z6916 u82 82) u122 122),Z2774,Z2774⟩,⟨Z3615,(R (R (R Z7734 u40 40) u98 98) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3875,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u22 Z1094 22),Z4900,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2096,(R Z6078 u105 105),Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4108,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1305,Z5054,Z1305,Z1305⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R (R Z6543 u40 40) u98 98) u104 104),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3238 63),Z7295,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4406,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1483,Z5511,Z1483,Z1483⟩,⟨(R u113 Z2636 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,(R Z7604 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z760 15),Z4676,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,Z5704,Z1797,Z1797⟩,⟨(R u63 Z2811 63),Z6968,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3651,(R (R (R Z7776 u40 40) u104 104) u105 105),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R (R Z7800 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4694,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1812,Z5759,Z1812,Z1812⟩,⟨(R u63 Z2826 63),(R (R Z6975 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z181 84),Z3882,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4908,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2189,(R Z6118 u74 74),Z2189,Z2189⟩,⟨Z3068,(R (R (R Z7155 u40 40) u74 74) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,⟨(R (R Z1335 u74 74) u82 82),Z5093,(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6570,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z7321,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4418,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1496,Z5520,Z1496,Z1496⟩,⟨Z2658,(R Z6829 u98 98),Z2658,Z2658⟩,⟨Z3452,(R Z7633 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4732,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z5807,Z1873,Z1873⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7019 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3976,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,Z4969,Z1168,Z1168⟩,⟨(R u108 Z2276 108),(R (R Z6210 u82 82) u105 105),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3124,(R Z7193 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4170,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,Z5125,Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R (R (R Z6650 u40 40) u104 104) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R (R Z7370 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4476,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1516 32),Z5558,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u84 Z2692 84),(R Z6855 u122 122),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3500,(R (R Z7660 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3799,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z961,Z4767,Z961,Z961⟩,⟨Z1930,Z5871,Z1930,Z1930⟩,⟨(R u49 Z2929 49),(R Z7066 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z269,Z4020,Z269,Z269⟩,⟨Z1264,Z4999,Z1264,Z1264⟩,⟨Z2315,Z6338,Z2315,Z2315⟩,⟨(R u127 Z3164 127),(R (R Z7232 u82 82) u105 105),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4324,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u32 Z1401 32),Z5159,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2540 113),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z7443 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z711,Z4568,Z711,Z711⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5593,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2745 113),(R Z6899 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3561,Z7702,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R Z1071 u86 86),Z4864,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1999 u40 40),(R Z6006 u105 105),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3018,(R (R Z7118 u74 74) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z305 15),Z4070,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1293,Z5028,Z1293,Z1293⟩,⟨(R u110 Z2382 110),(R Z6470 u105 105),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u110 Z3213 110),(R (R Z7264 u82 82) u122 122),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z556 79),Z4372,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z5430,Z1447,Z1447⟩,⟨(R u49 Z2597 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R (R Z7581 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),Z4616,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1735,Z5650,Z1735,Z1735⟩,⟨Z2791,(R (R Z6925 u40 40) u104 104),Z2791,Z2791⟩,⟨Z3620,(R (R (R (R Z7748 u40 40) u98 98) u104 104) u105 105),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,(R (R (R Z7820 u40 40) u104 104) u105 105),(R u1 Z15 1)⟩,⟨(R u79 Z785 79),Z4704,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,Z5767,Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R (R Z6985 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z187 84),Z3894,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1141,Z4918,Z1141,Z1141⟩,⟨(R u108 Z2223 108),(R (R (R Z6144 u40 40) u74 74) u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3092 u44 44),(R (R Z7171 u74 74) u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4136,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),Z5106,(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6598 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7333 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4432,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 Z1501 32),Z5531,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2670 u20 20),Z6837,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3460,(R Z7642 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R Z888 u20 20),Z4741,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,Z5814,Z1894,Z1894⟩,⟨Z2886,(R (R Z7037 u74 74) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z233 65),Z3992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4976,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6235,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3128 63),(R (R Z7201 u82 82) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4175,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,Z5134,Z1382,Z1382⟩,⟨(R u113 Z2526 113),(R (R Z6670 u105 105) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R (R Z7382 u40 40) u104 104) u122 122),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z676,Z4492,Z676,Z676⟩,⟨Z1532,Z5573,Z1532,Z1532⟩,⟨(R u49 Z2701 49),(R (R Z6867 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R (R Z7671 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4816,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5943,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u113 Z2953 113),(R Z7079 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,Z4032,Z284,Z284⟩,⟨Z1273,Z5015,Z1273,Z1273⟩,⟨(R Z2319 u46 46),Z6406,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3177,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z513 15),Z4338,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1410,Z5164,Z1410,Z1410⟩,⟨(R u49 Z2544 49),(R Z6748 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z7451 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R Z718 u74 74),Z4577,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z5614,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨Z2761,(R Z6906 u82 82),Z2761,Z2761⟩,⟨Z3589,(R (R Z7715 u40 40) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,⟨(R u22 Z1081 22),Z4872,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2016,(R Z6030 u74 74),Z2016,Z2016⟩,⟨(R u63 Z3025 63),(R (R Z7127 u74 74) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4084,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1297,Z5043,Z1297,Z1297⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6494 u98 98),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u110 Z3223 110),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z567,Z4386,Z567,Z567⟩,⟨(R Z1470 u31 31),Z5470,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2622 113),Z6782,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R Z7589 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),Z4632,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,Z5668,Z1770,Z1770⟩,⟨(R Z2801 u86 86),Z6935,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3637,(R (R Z7757 u98 98) u105 105),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R (R (R Z7832 u40 40) u104 104) u122 122),(R u65 Z21 65)⟩,⟨(R u79 Z791 79),Z4712,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1828,Z5780,Z1828,Z1828⟩,⟨(R u127 Z2850 127),(R (R (R Z6994 u40 40) u98 98) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3922,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4953,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2241 u105 105),(R Z6186 u82 82),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3096 u44 44),(R Z7179 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u88 Z385 88),Z4144,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1344,Z5112,Z1344,Z1344⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6626 u122 122),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3260 127),Z7344,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4450,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1505 22),Z5547,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2678,(R (R (R Z6841 u40 40) u98 98) u104 104),Z2678,Z2678⟩,⟨Z3465,(R (R Z7646 u98 98) u105 105),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4748,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1901,Z5835,Z1901,Z1901⟩,⟨(R u88 Z2900 88),(R (R Z7044 u74 74) u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z247,Z4000,Z247,Z247⟩,⟨Z1235,Z4982,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6302,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3139 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4182,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨Z1389,Z5148,Z1389,Z1389⟩,⟨(R u113 Z2530 113),(R Z6713 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z7423,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z692,Z4500,Z692,Z692⟩,⟨(R (R Z1547 u86 86) u96 96),Z5579,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2727 113),(R Z6882 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,(R Z7686 u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4823,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u110 Z1958 110),Z5970,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2976,(R (R (R Z7100 u40 40) u74 74) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z294 u86 86),Z4044,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1285,Z5019,Z1285,Z1285⟩,⟨(R Z2347 u105 105),Z6438,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R Z3198 u46 46),(R (R Z7248 u82 82) u98 98),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z531 15),Z4352,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1424,Z5187,Z1424,Z1424⟩,⟨(R u49 Z2548 49),(R (R Z6754 u82 82) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R (R Z7461 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),Z4585,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5623,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u22 Z2768 22),(R (R Z6911 u82 82) u105 105),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3595,(R Z7731 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u22 Z1085 22),Z4881,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2028 u104 104),(R Z6062 u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3049 127),(R (R Z7135 u74 74) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4098,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1302,Z5051,Z1302,Z1302⟩,⟨(R u110 Z2390 110),(R Z6530 u122 122),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3234 63),(R (R Z7291 u82 82) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4402,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1480,Z5503,Z1480,Z1480⟩,⟨(R u113 Z2633 113),Z6790,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R Z7595 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z757 79),Z4644,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1788,Z5676,Z1788,Z1788⟩,⟨(R Z2805 u86 86),Z6943,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3644,(R (R Z7769 u40 40) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4724,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z1853 108),Z5785,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2860,Z7007,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z207 1),Z3954,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1159 88),Z4963,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6202 u82 82),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3114 108),(R (R Z7187 u82 82) u122 122),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u88 Z396 88),Z4156,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1361,Z5118,Z1361,Z1361⟩,⟨(R u110 (R u108 Z2493 108) 110),(R (R Z6642 u40 40) u104 104),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨(R u63 Z3265 63),(R Z7354 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4462,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1512 32),Z5551,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u84 Z2686 84),(R (R Z6847 u98 98) u122 122),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3493,(R Z7654 u105 105),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),Z4758,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1920,Z5863,Z1920,Z1920⟩,⟨(R u49 Z2920 49),(R (R (R Z7052 u74 74) u82 82) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,Z4012,Z262,Z262⟩,⟨Z1257,Z4989,Z1257,Z1257⟩,⟨(R u108 Z2293 108),(R Z6310 u98 98),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3153 127),(R Z7227 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z471,Z4314,Z471,Z471⟩,⟨Z1394,Z5153,Z1394,Z1394⟩,⟨(R u113 Z2534 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u96 96),(R Z7434 u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z697 u46 46),Z4508,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5583,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2738 113),(R Z6890 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7694 u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1049,Z4836,Z1049,Z1049⟩,⟨(R (R Z1973 u98 98) u104 104),Z5994,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2988 u42 42),(R (R Z7108 u74 74) u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z298 u86 86),Z4052,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1289,Z5024,Z1289,Z1289⟩,⟨(R u110 Z2378 110),(R Z6454 u98 98),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R Z3202 u46 46),(R (R (R Z7256 u82 82) u98 98) u122 122),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z545 79),Z4360,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1434 84),Z5419,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2568 113),(R Z6761 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3375,Z7486,Z3375,Z3375⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4592,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1724,Z5640,Z1724,Z1724⟩,⟨Z2781,Z6917,Z2781,Z2781⟩,⟨Z3616,(R (R Z7735 u98 98) u105 105),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3878,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u22 Z1095 22),Z4901,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2102,Z6090,Z2102,Z2102⟩,⟨(R u127 Z3057 127),(R (R Z7139 u74 74) u105 105),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4112,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1306,Z5055,Z1306,Z1306⟩,⟨(R u110 Z2394 110),(R (R (R Z6544 u40 40) u98 98) u104 104),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u63 Z3241 63),Z7296,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4407,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1490,Z5512,Z1490,Z1490⟩,⟨Z2645,(R Z6817 u122 122),Z2645,Z2645⟩,⟨Z3437,(R (R Z7615 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4680,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1798,Z5753,Z1798,Z1798⟩,⟨(R u63 Z2814 63),Z6971,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3654,(R (R Z7779 u40 40) u104 104),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R (R Z7801 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4696,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1813,Z5760,Z1813,Z1813⟩,⟨Z2829,Z6979,Z2829,Z2829⟩⟩,⟨⟨(R u84 Z183 84),Z3883,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4911,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2212 u44 44),(R (R Z6130 u74 74) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3071,(R (R (R Z7156 u40 40) u74 74) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z374 u24 24),Z4130,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1336 u82 82) u122 122),Z5102,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6578 u105 105),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7322 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,Z4420,Z618,Z618⟩,⟨Z1497,Z5522,Z1497,Z1497⟩,⟨Z2664,Z6830,Z2664,Z2664⟩,⟨Z3454,Z7634,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4733,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1874,Z5811,Z1874,Z1874⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7020 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3978,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,Z4970,Z1171,Z1171⟩,⟨(R u108 Z2277 108),(R Z6222 u82 82),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u63 Z3125 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,Z5128,Z1371,Z1371⟩,⟨(R u49 Z2515 49),(R (R (R Z6651 u40 40) u104 104) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z7375,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4478,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1517 22),Z5562,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u84 Z2693 84),(R (R Z6856 u40 40) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3503,Z7665,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z969,Z4799,Z969,Z969⟩,⟨Z1931,Z5872,Z1931,Z1931⟩,⟨(R u49 Z2930 49),(R (R Z7072 u74 74) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z275,Z4026,Z275,Z275⟩,⟨Z1265,Z5001,Z1265,Z1265⟩,⟨(R Z2316 u46 46),Z6342,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3165 127),(R Z7235 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4332,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1404,Z5161,Z1404,Z1404⟩,⟨Z2541,(R Z6745 u74 74),Z2541,Z2541⟩,⟨Z3321,(R Z7444 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u110 Z712 110),Z4570,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z5594,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨Z2750,(R Z6901 u82 82),Z2750,Z2750⟩,⟨Z3572,Z7703,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R Z1072 u86 86),Z4865,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2001 u40 40),Z6018,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3019 63),(R (R (R Z7121 u40 40) u74 74) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4072,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,Z5033,Z1294,Z1294⟩,⟨(R u110 Z2383 110),Z6482,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u110 Z3217 110),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z557 79),Z4374,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,Z5441,Z1452,Z1452⟩,⟨(R u49 Z2598 49),(R Z6773 u105 105),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z7585,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),Z4618,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u42 42),Z5651,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2793,Z6930,Z2793,Z2793⟩,⟨Z3632,(R (R (R Z7751 u40 40) u98 98) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R (R (R Z7821 u40 40) u104 104) u105 105),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z4706,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,Z5776,Z1818,Z1818⟩,⟨(R u127 Z2846 127),Z6989,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z189,Z3898,Z189,Z189⟩,⟨Z1148,Z4919,Z1148,Z1148⟩,⟨(R u108 Z2224 108),(R (R Z6166 u74 74) u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3093,(R Z7173 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4138,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),Z5107,(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6603 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7336 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4436,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z5542,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R Z2671 u20 20),(R Z6838 u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3462,(R Z7643 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z4742,Z917,Z917⟩,⟨Z1897,Z5816,Z1897,Z1897⟩,⟨(R u88 Z2889 88),(R (R Z7038 u74 74) u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3994,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),Z4977,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6266 u40 40) u104 104),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3136 63),(R Z7216 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z429,Z4176,Z429,Z429⟩,⟨Z1383,Z5135,Z1383,Z1383⟩,⟨(R u113 Z2527 113),Z6702,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7397 u122 122),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z677,Z4494,Z677,Z677⟩,⟨Z1533,Z5574,Z1533,Z1533⟩,⟨(R u49 Z2706 49),(R (R (R Z6868 u40 40) u104 104) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R (R (R Z7672 u40 40) u104 104) u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1004 84),Z4817,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5951 u122 122),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u113 Z2956 113),(R Z7080 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z286,Z4034,Z286,Z286⟩,⟨Z1274,Z5016,Z1274,Z1274⟩,⟨(R u110 Z2329 110),(R Z6410 u98 98),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3182,(R Z7245 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z517 15),Z4340,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1413 32),Z5170,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2545 49),(R Z6749 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R (R Z7454 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),Z4579,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,Z5615,Z1659,Z1659⟩,⟨Z2765,(R (R Z6907 u82 82) u98 98),Z2765,Z2765⟩,⟨Z3591,(R (R Z7716 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z156,Z3863,Z156,Z156⟩,⟨(R u22 Z1082 22),Z4874,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2024 u104 104),Z6042,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3031 63),(R (R (R (R Z7130 u40 40) u74 74) u98 98) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4086,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1298,Z5046,Z1298,Z1298⟩,⟨(R u110 (R u106 Z2387 106) 110),(R (R Z6507 u40 40) u104 104),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R Z3225 u122 122),(R (R (R (R Z7277 u40 40) u82 82) u104 104) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z573,Z4388,Z573,Z573⟩,⟨(R Z1471 u31 31),Z5471,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2623 113),(R Z6783 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,(R (R (R Z7590 u40 40) u98 98) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z751 79),Z4634,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1771,Z5669,Z1771,Z1771⟩,⟨(R Z2802 u86 86),(R Z6936 u98 98),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3639,(R (R (R Z7758 u98 98) u105 105) u122 122),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,(R Z7852 u122 122),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),Z4716,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1834,Z5781,Z1834,Z1834⟩,⟨(R u127 Z2852 127),(R Z6998 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3934,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4956,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6190 u82 82),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3097 u44 44),(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z390,Z4150,Z390,Z390⟩,⟨Z1349,Z5113,Z1349,Z1349⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R (R Z6630 u40 40) u104 104) u105 105),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3261 127),(R (R Z7346 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z643,Z4452,Z643,Z643⟩,⟨(R u22 Z1509 22),Z5548,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u84 Z2680 84),(R (R Z6842 u98 98) u105 105),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3467,(R Z7649 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z939 u20 20),Z4749,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1911,Z5837,Z1911,Z1911⟩,⟨(R u88 Z2903 88),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u22 Z250 22),Z4002,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1236,Z4983,Z1236,Z1236⟩,⟨(R u108 Z2285 108),Z6303,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3140 63),(R Z7224 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z460,Z4184,Z460,Z460⟩,⟨Z1390,Z5149,Z1390,Z1390⟩,⟨(R u113 Z2531 113),(R Z6714 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z7424 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4502,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5580,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2731 113),(R (R Z6884 u74 74) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R Z7687 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4824,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u110 Z1959 110),Z5978,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2978,(R Z7104 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z295,Z4046,Z295,Z295⟩,⟨Z1286,Z5020,Z1286,Z1286⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6442,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3199,(R (R (R (R Z7250 u40 40) u82 82) u98 98) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z539 79),Z4354,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1428 84),Z5188,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2549 49),(R Z6755 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R (R Z7471 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),Z4586,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5624,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u22 Z2769 22),(R Z6914 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3613,(R Z7732 u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3873,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u22 Z1086 22),Z4894,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2029,(R (R Z6074 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u127 Z3050 127),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4100,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1303,Z5052,Z1303,Z1303⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6534 u98 98),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3235 63),(R (R Z7292 u82 82) u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4404,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1481,Z5506,Z1481,Z1481⟩,⟨(R u113 Z2634 113),Z6791,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R (R Z7596 u98 98) u122 122),Z3420,Z3420⟩⟩,⟨⟨Z758,Z4646,Z758,Z758⟩,⟨Z1789,Z5700,Z1789,Z1789⟩,⟨Z2806,Z6960,Z2806,Z2806⟩,⟨Z3647,(R Z7770 u105 105),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4726,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z1864 108),Z5786,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2870,(R (R Z7009 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z211 1),Z3966,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),Z4964,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2273 108),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3116 108),(R Z7190 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z401 u104 104),Z4158,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1364 u31 31),Z5121,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 Z2499 108),(R (R Z6643 u40 40) u104 104),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3266 63),(R (R (R Z7355 u40 40) u98 98) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4464,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1513 32),Z5555,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u84 Z2688 84),(R (R Z6849 u40 40) u104 104),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3495,Z7657,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z4759,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1922,Z5864,Z1922,Z1922⟩,⟨(R u49 Z2921 49),(R Z7057 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u22 Z263 22),Z4014,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1259,Z4990,Z1259,Z1259⟩,⟨Z2295,Z6314,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R (R Z7228 u82 82) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z480,Z4316,Z480,Z480⟩,⟨(R u32 Z1395 32),Z5154,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u113 Z2535 113),Z6729,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R Z7437 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z705,Z4510,Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5584,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R (R Z6891 u74 74) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z7695 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,Z4839,Z1063,Z1063⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨(R Z2989 u42 42),(R Z7109 u74 74),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z299 u86 86),Z4062,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1290,Z5025,Z1290,Z1290⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6458,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R Z3203 u46 46),(R (R (R Z7258 u40 40) u82 82) u104 104),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z550 79),Z4364,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1435 84),Z5421,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R Z6762 u82 82),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,⟨Z3392,Z7567,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),Z4600,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1725,Z5647,Z1725,Z1725⟩,⟨Z2782,Z6919,Z2782,Z2782⟩,⟨Z3617,(R Z7739 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3879,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u22 Z1096 22),Z4903,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2104 u42 42),Z6094,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3061 127),(R (R Z7144 u74 74) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1307,Z5056,Z1307,Z1307⟩,⟨(R u110 Z2398 110),(R Z6558 u98 98),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u63 Z3244 63),(R Z7297 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4408,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1491,Z5517,Z1491,Z1491⟩,⟨Z2647,Z6818,Z2647,Z2647⟩,⟨Z3439,(R (R (R Z7617 u40 40) u104 104) u122 122),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z762 15),Z4684,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z5755,Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R Z6972 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R (R Z7780 u40 40) u104 104),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34251 ok34251)
