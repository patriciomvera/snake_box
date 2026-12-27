import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s18971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774711499985092648) (lf 57349) (lf 57349)) (node (lf 96218878664843) (lf 111060070252556) (lf 96218878664843) (lf 96218878664843)) (lf 64327135158293) (lf 9445854497302812360888)) (node (node (lf 24740957921293) (lf 864793388137316410) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 107764085456946) (lf 1515577) (lf 1515577)) (lf 1827031) (lf 3162371)) (node (node (lf 14295474325) (lf 1004393986301149204) (lf 14295474325) (lf 14295474325)) (node (lf 1597507) (lf 8707773037675025088580) (lf 1597507) (lf 1597507)) (lf 136904835915977) (lf 3195235)) (node (node (lf 1319067) (lf 1004418178778546244) (lf 1319067) (lf 1319067)) (lf 1053955576127045770) (lf 132507192107241) (lf 7084369458605781860368))) (node (node (node (lf 1089541) (lf 9150485872852442087464) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 8117450174931155845132) (lf 11611234445) (lf 11611234445)) (lf 134704470319253) (lf 16846332125)) (node (node (lf 774698310208405636) (lf 954873077803089992) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16711622839) (lf 111063291478076) (lf 16711622839) (lf 16711622839)) (lf 1990885) (lf 3195157)) (node (node (lf 10738647188) (lf 1004411579695415334) (lf 10738647188) (lf 10738647188)) (node (lf 954873085387358340) (lf 9003074085033454960744) (lf 954873085387358340) (lf 954873085387358340)) (lf 9150666052579047833768) (lf 3424633)) (node (node (lf 4362346525) (lf 122609640079442) (lf 4362346525) (lf 4362346525)) (lf 6241755149) (lf 16577880275) (lf 954842291477512208))) (node (node (node (lf 4765048839) (lf 9150485876150976970798) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 120956211920916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 999917328870719638) (lf 1153058959936684220)) (node (node (lf 1140957193) (lf 954876376337989708) (lf 1140957193) (lf 1140957193)) (node (lf 9224227823600260169882) (lf 13556711498) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15638241477) (lf 3522863)) (node (node (lf 14698373275) (lf 12819300408) (lf 14698373275) (lf 14698373275)) (lf 1646665) (lf 16846250187) (lf 109964249628744)) (node (node (lf 11544100996) (lf 9932275720) (lf 11544100996) (lf 11544100996)) (lf 647245) (lf 16712114405) (lf 8855211860285916020764))) (node (node (node (lf 1006739467) (lf 131948912148532) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 11140792358) (lf 33538930286613) (lf 33538930286613)) (lf 120410684874907) (lf 2023615)) (node (node (lf 14161207443) (lf 9150666037728258162766) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 129757942218856) (lf 12684992669) (lf 12684992669)) (lf 16040911047) (lf 3260741)) (node (node (lf 88521223348365) (lf 15838576703) (lf 88521223348365) (lf 88521223348365)) (lf 5973286921) (lf 16175177901) (lf 7600815242275805528080)) (node (node (lf 1035927981531660455) (lf 107758045659144) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 102158438020455122562727954) (lf 66528440295513) (lf 7896107269240841109532)))) (node (node (node (node (lf 155655) (lf 900812289283096616) (lf 155655) (lf 155655)) (node (lf 102816082649227) (lf 127552744914956) (lf 102816082649227) (lf 102816082649227)) (lf 64327403610181) (lf 1153058410180968632)) (node (node (lf 81000834017446539126980612) (lf 8855337977568157040698) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953558569) (lf 127555295051826) (lf 35737953558569) (lf 35737953558569)) (lf 6241853473) (lf 3318163)) (node (node (lf 1237139) (lf 1004400583371014164) (lf 1237139) (lf 1237139)) (node (lf 680003) (lf 990899676335767620) (lf 680003) (lf 680003)) (lf 132506789388489) (lf 3309929)) (node (node (lf 1826977) (lf 1099000917779185732) (lf 1826977) (lf 1826977)) (lf 7315497035) (lf 132507124990184) (lf 837748700628860944))) (node (node (node (lf 1409392645) (lf 9150548923247225389096) (lf 1409392645) (lf 1409392645)) (node (lf 15906218125) (lf 1062926485121859596) (lf 15906218125) (lf 15906218125)) (lf 134704470204565) (lf 16846135485)) (node (node (lf 3154255887) (lf 7896134315027861192776) (lf 3154255887) (lf 3154255887)) (node (lf 1116998273120780456) (lf 127555966140476) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1990891) (lf 3326231)) (node (node (lf 12349341844) (lf 1099000915765919782) (lf 12349341844) (lf 12349341844)) (lf 1630279) (lf 8255283307) (lf 3219847)) (node (node (lf 532513) (lf 122610311200856) (lf 532513) (lf 532513)) (lf 59928551661581) (lf 16309182643) (lf 7822347307946563190800))) (node (node (node (lf 13355901063) (lf 900822184887795764) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 7748515297854340235284) (lf 133603213598867) (lf 133603213598867)) (lf 5973401685) (lf 14093889000144529899582)) (node (node (lf 87970662170764) (lf 963886874261880908) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738222026781) (lf 14093582418) (lf 35738222026781) (lf 35738222026781)) (lf 1941733) (lf 3424565)) (node (node (lf 33537051025421) (lf 14966882372) (lf 33537051025421) (lf 33537051025421)) (lf 5973286983) (lf 1941613) (lf 116553870311459)) (node (node (lf 15302230148) (lf 11945787400) (lf 15302230148) (lf 15302230148)) (lf 630857) (lf 8121147479) (lf 1080949679992504348))) (node (node (node (lf 9597722763) (lf 1080980466318344244) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 134151559610406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9224371956933029609626) (lf 9445859000902036996286)) (node (node (lf 1220629) (lf 9150566962934502342742) (lf 1220629) (lf 1220629)) (node (lf 516143) (lf 7231970454783723536440) (lf 516143) (lf 516143)) (lf 15503777959) (lf 3211591)) (node (node (lf 121508719763613) (lf 16376389748) (lf 121508719763613) (lf 121508719763613)) (lf 13490503876) (lf 16175194347) (lf 774698304234946576)) (node (node (lf 1384489) (lf 129749620555784) (lf 1384489) (lf 1384489)) (lf 8929188018558074372242) (lf 66528305946681) (lf 954848888547278876)))) (node (node (node (node (lf 1138821) (lf 9150404808059149271080) (lf 1138821) (lf 1138821)) (node (lf 1053944578930204810) (lf 7231952416195958210572) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 51132995510293) (lf 2056411)) (node (node (lf 86321394720907) (lf 8855337980866691924032) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524816023605) (lf 107764488110136) (lf 66524816023605) (lf 66524816023605)) (lf 942181) (lf 3211529)) (node (node (lf 12282159251) (lf 1004418175557320724) (lf 12282159251) (lf 12282159251)) (node (lf 1728707) (lf 8707854102468317904964) (lf 1728707) (lf 1728707)) (lf 136905372803273) (lf 3342701)) (node (node (lf 1826971) (lf 1062972120894373958) (lf 1826971) (lf 1826971)) (lf 42336231399437) (lf 1990771) (lf 7822284257551779889168))) (node (node (node (lf 1155205) (lf 7822284272944942678060) (lf 1155205) (lf 1155205)) (node (lf 131403384971407) (lf 93468420816916) (lf 131403384971407) (lf 131403384971407)) (lf 1098995421161226388) (lf 17248919773)) (node (node (lf 13892722831) (lf 8043735289215570313288) (lf 13892722831) (lf 13892722831)) (node (lf 94905178124558541550665754) (lf 115461874925636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7315726437) (lf 3490079)) (node (node (lf 10537361555) (lf 1004411579963850794) (lf 10537361555) (lf 10537361555)) (lf 118211393167559) (lf 8255266891) (lf 3539327)) (node (node (lf 1319057) (lf 1062972122370768988) (lf 1319057) (lf 1319057)) (lf 61028197556295) (lf 13724918087124272316500) (lf 8855391997673941401616))) (node (node (node (lf 40134926016521) (lf 900825483422728244) (lf 40134926016521) (lf 40134926016521)) (node (lf 133053390676114) (lf 8117513229723985657876) (lf 133053390676114) (lf 133053390676114)) (lf 5973385289) (lf 2105567)) (node (node (lf 3422724115) (lf 981902372551442508) (lf 3422724115) (lf 3422724115)) (node (lf 35738221977629) (lf 134154512400466) (lf 35738221977629) (lf 35738221977629)) (lf 1892455) (lf 3375425)) (node (node (lf 51131384569877) (lf 14966997074) (lf 51131384569877) (lf 51131384569877)) (lf 57729259986953) (lf 110016382146554406048989228) (lf 6346382602065745772560)) (node (node (lf 88859811120682653817520134) (lf 13556596744) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 925769) (lf 16712130743) (lf 9150422815860589019164))) (node (node (node (lf 11476787339) (lf 9150449851752004452406) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 103365502009386) (lf 135802102669491) (lf 135802102669491)) (lf 6241869853) (lf 8657969217)) (node (node (lf 10182981059645553156114) (lf 122605478772744) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1564847) (lf 8117450199120411656248) (lf 1564847) (lf 1564847)) (lf 66528037642281) (lf 3293515)) (node (node (lf 121508719730829) (lf 122607492595762) (lf 121508719730829) (lf 121508719730829)) (lf 50033081294923) (lf 16040943823) (lf 9150359758868735950864)) (node (node (lf 57728185999369) (lf 6789149493632830849036) (lf 57728185999369) (lf 57728185999369)) (lf 51133264076883) (lf 113643749955258445145505848) (lf 1116978477548535836)))) (node (node (node (node (lf 1204359) (lf 9150449844055423057960) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 8707691942095406694412) (lf 59927477723179) (lf 59927477723179)) (lf 134705007206611) (lf 16846250203)) (node (node (lf 95117487743109) (lf 1116998268757835840) (lf 95117487743109) (lf 95117487743109)) (node (lf 106115288719529) (lf 129754720993336) (lf 106115288719529) (lf 106115288719529)) (lf 942147) (lf 3195149)) (node (node (lf 14429905047) (lf 1099000914557960212) (lf 14429905047) (lf 14429905047)) (node (lf 97926681079912863791333380) (lf 990907372917162066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9150666052579048063176) (lf 3277173)) (node (node (lf 1564815) (lf 1004423676739420234) (lf 1564815) (lf 1564815)) (lf 6241755205) (lf 16577896691) (lf 7600959357463881646096))) (node (node (node (lf 1613957) (lf 1116987273641558060) (lf 1613957) (lf 1613957)) (node (lf 1071961176664227982) (lf 107762072190996) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 48934106488855) (lf 16443482301)) (node (node (lf 13892706439) (lf 9150548940839411433544) (lf 13892706439) (lf 13892706439)) (node (lf 7010609527555859234970) (lf 129755526299716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7315693637) (lf 3309867)) (node (node (lf 12550627475) (lf 1004423674591936554) (lf 12550627475) (lf 12550627475)) (lf 7896134315035445444742) (lf 15906726091) (lf 900827138327379996)) (node (node (lf 352291) (lf 9395339272) (lf 352291) (lf 352291)) (lf 999912930287337614) (lf 13724904574675183108148) (lf 6715371533333206204444))) (node (node (node (lf 9740205152082650513412) (lf 109956263641140) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864371) (lf 103365233573926) (lf 64325255864371) (lf 64325255864371)) (lf 67626206978123) (lf 2056415)) (node (node (lf 10403094675) (lf 1117024657037197388) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 16375513176) (lf 12685107357) (lf 12685107357)) (lf 16040927463) (lf 3547567)) (node (node (lf 86322065875085) (lf 14967079004) (lf 86322065875085) (lf 86322065875085)) (lf 57730333745221) (lf 16175177963) (lf 702640711807500304)) (node (node (lf 127005338443943) (lf 15838576648) (lf 127005338443943) (lf 127005338443943)) (lf 1728595) (lf 16577781943) (lf 8855301932278463594524))) (node (node (node (lf 13624500363) (lf 9150485880549023481910) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 129753781469226) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832853149) (lf 2105537)) (node (node (lf 10537312403) (lf 122610311200776) (lf 10537312403) (lf 10537312403)) (node (lf 869299194305118368) (lf 8707854098070271393852) (lf 869299194305118368) (lf 869299194305118368)) (lf 108807751488355205353373736) (lf 3375457)) (node (node (lf 8117414157133615939724) (lf 1099000916973879352) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 129207314800843) (lf 16040714415) (lf 79169937899536)) (node (node (lf 15637881001) (lf 101164465455116) (lf 15637881001) (lf 15637881001)) (lf 51132995625029) (lf 141303956283625) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 90117) (lf 783718699239850024) (lf 90117) (lf 90117)) (node (lf 129204361732267) (lf 115458116829196) (lf 129204361732267) (lf 129204361732267)) (lf 51133264076869) (lf 1153058410315284664)) (node (node (lf 42333143965709) (lf 7822284280641524072506) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558581) (lf 115460666966066) (lf 35737953558581) (lf 35737953558581)) (lf 1827023) (lf 3187075)) (node (node (lf 14295408773) (lf 1004396185324437524) (lf 14295408773) (lf 14295408773)) (node (lf 565315) (lf 945863679793578052) (lf 565315) (lf 565315)) (lf 136904835915945) (lf 3309923)) (node (node (lf 1319063) (lf 122608700555332) (lf 1319063) (lf 1319063)) (lf 1053962173196812426) (lf 141303419347177) (lf 7379517363785671557136))) (node (node (node (lf 872488965) (lf 927833887450169384) (lf 872488965) (lf 872488965)) (node (lf 15906218155) (lf 8707745985290935238668) (lf 15906218155) (lf 15906218155)) (lf 134705007206597) (lf 16846332093)) (node (node (lf 774704907479523466) (lf 963880277192048712) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953526441) (lf 115461338054716) (lf 12953526441) (lf 12953526441)) (lf 1876163) (lf 3277077)) (node (node (lf 101165808402580) (lf 122606687289382) (lf 101165808402580) (lf 101165808402580)) (lf 1026930679425286276) (lf 9150666052578913616040) (lf 3449251)) (node (node (lf 270365) (lf 1004423677276291154) (lf 270365) (lf 270365)) (lf 7315496973) (lf 16577880243) (lf 963849490866470928))) (node (node (node (lf 11208351879) (lf 864791188308672564) (lf 11208351879) (lf 11208351879)) (node (lf 102816619585683) (lf 127553281785876) (lf 102816619585683) (lf 102816619585683)) (lf 1108007568553951382) (lf 1153058959399813308)) (node (node (lf 87970662170764) (lf 963883575726948428) (lf 87970662170764) (lf 87970662170764)) (node (lf 1548349) (lf 127556905664586) (lf 1548349) (lf 1548349)) (lf 1908965) (lf 3162419)) (node (node (lf 8043618171440365453450) (lf 12819333180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 4899528773) (lf 16846250155) (lf 927851487487967304)) (node (node (lf 15302230184) (lf 11140382728) (lf 15302230184) (lf 15302230184)) (lf 647241) (lf 16712114389) (lf 900805692213329948))) (node (node (node (lf 2885787659) (lf 136347495530548) (lf 2885787659) (lf 2885787659)) (node (lf 64325524332597) (lf 120957419880486) (lf 64325524332597) (lf 64325524332597)) (lf 9224371956933029675210) (lf 1958111)) (node (node (lf 12013756563) (lf 8043744303011894837332) (lf 12013756563) (lf 12013756563)) (node (lf 864795044787617948) (lf 134155988795496) (lf 864795044787617948) (lf 864795044787617948)) (lf 16040911015) (lf 3293509)) (node (node (lf 103914654638229) (lf 15839256684) (lf 103914654638229) (lf 103914654638229)) (lf 7047028745) (lf 15906676909) (lf 7822176171160722800656)) (node (node (lf 1035923583082487942) (lf 1062957271447273480) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 133605361344659) (lf 70926621122665) (lf 8855337961075482624028)))) (node (node (node (node (lf 155659) (lf 6863008542915004121128) (lf 155659) (lf 155659)) (node (lf 837765199746654346) (lf 129751768203276) (lf 837765199746654346) (lf 837765199746654346)) (lf 48933972254741) (lf 8255135803)) (node (node (lf 81000834017453136398098442) (lf 1116994970222952506) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 66524816023607) (lf 129754318340146) (lf 66524816023607) (lf 66524816023607)) (lf 1585337443753328672) (lf 3326211)) (node (node (lf 1237127) (lf 1004410478975811604) (lf 1237127) (lf 1237127)) (node (lf 1614019) (lf 1044942872669519940) (lf 1614019) (lf 1614019)) (lf 132506789388457) (lf 3178861)) (node (node (lf 1269911) (lf 1004413780866187334) (lf 1269911) (lf 1269911)) (lf 5167996941) (lf 140753663541484) (lf 7822257235954015617040))) (node (node (node (lf 4630618117) (lf 94563100688428) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 8707854071681992327180) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1098999269653364932) (lf 17248985325)) (node (node (lf 9731956875) (lf 8855365006862502707272) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 129754989428796) (lf 1531963) (lf 1531963)) (lf 1990851) (lf 3440925)) (node (node (lf 3959660571) (lf 14966669354) (lf 3959660571) (lf 3959660571)) (lf 47834057990151) (lf 7315742795) (lf 3383707)) (node (node (lf 1319069) (lf 127558314950744) (lf 1319069) (lf 1319069)) (lf 59929625468941) (lf 9224480056519836713138) (lf 8855364976076177129488))) (node (node (node (lf 13356032135) (lf 102259682132020) (lf 13356032135) (lf 13356032135)) (node (lf 102266796662930) (lf 882786896731209748) (lf 102266796662930) (lf 102266796662930)) (lf 66526426882133) (lf 2105595)) (node (node (lf 10738606222) (lf 981901273039798348) (lf 10738606222) (lf 10738606222)) (node (lf 33539064504365) (lf 120960372670546) (lf 33539064504365) (lf 33539064504365)) (lf 16443547845) (lf 3326265)) (node (node (lf 33537319477261) (lf 13289119814) (lf 33537319477261) (lf 33537319477261)) (lf 4899528713) (lf 62129722712109) (lf 117660831105100)) (node (node (lf 1368103) (lf 12348489736) (lf 1368103) (lf 1368103)) (lf 925773) (lf 16712130803) (lf 7379535384781250838556))) (node (node (node (lf 10403029131) (lf 7379562420672666271798) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 8707908129171172032550) (lf 1499191) (lf 1499191)) (lf 9224371956382669815962) (lf 8658034801)) (node (node (lf 29139004465171) (lf 122608700391487) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581247) (lf 7453331383668640809016) (lf 1581247) (lf 1581247)) (lf 9076870068535266164902) (lf 3162443)) (node (node (lf 103914386137229) (lf 1004410480989077554) (lf 103914386137229) (lf 103914386137229)) (lf 127556839325892) (lf 16175194343) (lf 7379472327789397770256)) (node (node (lf 31338833174537) (lf 1062977062656868360) (lf 31338833174537) (lf 31338833174537)) (lf 8929206032956583854226) (lf 70926621024345) (lf 963856087936237596)))) (node (node (node (node (lf 1204357) (lf 837761894768394280) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422538) (lf 7453313345080875483148) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 64327672045589) (lf 2056379)) (node (node (lf 95117487743115) (lf 9150485886046581620800) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524279119913) (lf 115461069619256) (lf 66524279119913) (lf 66524279119913)) (lf 876647) (lf 3293449)) (node (node (lf 14429642899) (lf 122605479329812) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 9003002007648207601732) (lf 1613893) (lf 1613893)) (lf 136905372803241) (lf 3285391)) (node (node (lf 1237135) (lf 1099000917913403462) (lf 1237135) (lf 1237135)) (lf 59929625469003) (lf 7852679251) (lf 8855301925681393827856))) (node (node (node (lf 13221601413) (lf 900814488574951468) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 97866467393556) (lf 855780147877691534) (lf 855780147877691534)) (lf 1098999269653250196) (lf 17248788669)) (node (node (lf 11745222795) (lf 8855392028460266979400) (lf 11745222795) (lf 11745222795)) (node (lf 103916399648939) (lf 13154058308) (lf 103916399648939) (lf 103916399648939)) (lf 7852597349) (lf 3162407)) (node (node (lf 10537361547) (lf 1004413778987139114) (lf 10537361547) (lf 10537361547)) (lf 127007486189767) (lf 7181262891) (lf 109964249595939)) (node (node (lf 1581217) (lf 1099000919389798492) (lf 1581217) (lf 1581217)) (lf 43435743043599) (lf 13724918087124272316468) (lf 9150539902853831098384))) (node (node (node (lf 9740061023700435124228) (lf 105558217064500) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1089973376620322962) (lf 93469628776486) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 8120901717) (lf 2105535)) (node (node (lf 5570207763) (lf 1080981565829988428) (lf 5570207763) (lf 5570207763)) (node (lf 106115557187757) (lf 14764703832) (lf 106115557187757) (lf 106115557187757)) (lf 7047274567) (lf 3440961)) (node (node (lf 51131384569869) (lf 1564760) (lf 51131384569869) (lf 51131384569869)) (lf 5973286981) (lf 13429734148749316948012) (lf 6862891436130552741904)) (node (node (lf 88859811120685952352403462) (lf 14093533192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 598033) (lf 16577880279) (lf 7379562406379015110684))) (node (node (node (lf 13624270987) (lf 900819986133090358) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 107763548586026) (lf 135802102669479) (lf 135802102669479)) (lf 6241820701) (lf 1056833)) (node (node (lf 10182981059645083369476) (lf 1564680) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11806208975238779568160) (lf 8707746009480191049784) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 108807456308923179341512744) (lf 3162451)) (node (node (lf 6936696433977169445004) (lf 1004423675128807474) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 58829979639883) (lf 16040943791) (lf 819734300642934800)) (node (node (lf 12416524455) (lf 8560036924712169029644) (lf 12416524455) (lf 12416524455)) (lf 48933972369477) (lf 136905775554793) (lf 9150512887853136592924)))) (node (node (node (node (lf 1204363) (lf 900812289551695912) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 8707709956493916209164) (lf 59926403964941) (lf 59926403964941)) (lf 121510330785941) (lf 16846250171)) (node (node (lf 95118293082253) (lf 8855365002464456196160) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953526455) (lf 134152767569976) (lf 12953526455) (lf 12953526455)) (lf 106994141370981130044981282) (lf 3293453)) (node (node (lf 12416376981) (lf 1004396186532397094) (lf 12416376981) (lf 12416376981)) (node (lf 97926681115941660810297348) (lf 1098993765584666706) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9150666052579048063144) (lf 3309941)) (node (node (lf 1826959) (lf 1062972121162809418) (lf 1826959) (lf 1826959)) (lf 7315497029) (lf 16846332147) (lf 7822320286348798918672))) (node (node (node (lf 1105927) (lf 8043735273822407524396) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 111060607123476) (lf 1466419) (lf 1466419)) (lf 47834326425623) (lf 15906611389)) (node (node (lf 13892968591) (lf 8855419050058031251528) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029098) (lf 134153572876356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7852564549) (lf 3359023)) (node (node (lf 14698111123) (lf 1062972119015325738) (lf 14698111123) (lf 14698111123)) (lf 8486430125394151096454) (lf 15906726059) (lf 109964249595956)) (node (node (lf 417827) (lf 828739301008310280) (lf 417827) (lf 417827)) (lf 1071978770998050958) (lf 13724918087123332661300) (lf 756690504405811228))) (node (node (node (lf 9740205152083120300038) (lf 954873077803057204) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538661834773) (lf 107763280150566) (lf 33538661834773) (lf 33538661834773)) (lf 51133398212635) (lf 2056383)) (node (node (lf 12013707411) (lf 7896161339924160348238) (lf 12013707411) (lf 12013707411)) (node (lf 106115557073053) (lf 127558113624156) (lf 106115557073053) (lf 106115557073053)) (lf 16577798375) (lf 3178821)) (node (node (lf 103914386186389) (lf 15570108479) (lf 103914386186389) (lf 103914386186389)) (lf 48933166948361) (lf 132507057873069) (lf 7822122127965194256400)) (node (node (lf 100616656707719) (lf 16375513096) (lf 100616656707719) (lf 100616656707719)) (lf 63228026216531) (lf 16577650871) (lf 9150449837458353291292))) (node (node (node (lf 7453250302387237781643) (lf 1116992771199696950) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925142) (lf 134151828045866) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832803997) (lf 17249018097)) (node (node (lf 14295408787) (lf 134155384815624) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231151800) (lf 9003074060844199149628) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 136905372803303) (lf 3490145)) (node (node (lf 8117414155484147122316) (lf 122608163684412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 129206509461643) (lf 8855513644349823500462) (lf 954842291477315600)) (node (node (lf 127555698237606) (lf 103363488743436) (lf 127555698237606) (lf 127555698237606)) (lf 64327672045651) (lf 141303956283577) (lf 6715389554328785485864))))) (node (node (node (node (node (lf 155653) (lf 819747494782468136) (lf 155653) (lf 155653)) (node (lf 102815948431499) (lf 9395961868) (lf 102815948431499) (lf 102815948431499)) (lf 64327672078421) (lf 1121531563521933496)) (node (node (lf 42334217707533) (lf 8855301948771138011194) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772813353) (lf 11946098738) (lf 31339772813353) (lf 31339772813353)) (lf 761945) (lf 3219847)) (node (node (lf 954848892909928580) (lf 12819005460) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 581699) (lf 8117513256112264724548) (lf 581699) (lf 581699)) (lf 128108608430249) (lf 3178857)) (node (node (lf 1319055) (lf 1004423676336767044) (lf 1319055) (lf 1319055)) (lf 8634058124478159274122) (lf 1153054011731837160) (lf 819734302119346192))) (node (node (node (lf 1409359877) (lf 1080956277062467624) (lf 1409359877) (lf 1409359877)) (node (lf 12684992653) (lf 8117477196528920117260) (lf 12684992653) (lf 12684992653)) (lf 121510330671253) (lf 16846266589)) (node (node (lf 774704907278172292) (lf 1080973869248512072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16711688377) (lf 12617187388) (lf 16711688377) (lf 16711688377)) (lf 1925351) (lf 3293461)) (node (node (lf 12349259924) (lf 1004423674323501094) (lf 12349259924) (lf 12349259924)) (lf 8412670170696942895236) (lf 1925227) (lf 3539321)) (node (node (lf 4362346513) (lf 1062972121699680338) (lf 4362346513) (lf 4362346513)) (lf 59929625468997) (lf 16846315731) (lf 1080943082922934288))) (node (node (node (lf 13355835527) (lf 900819985864507444) (lf 13355835527) (lf 13355835527)) (node (lf 133603213631667) (lf 129752305074196) (lf 133603213631667) (lf 133603213631667)) (lf 1108007568553853078) (lf 1126034063100707004)) (node (node (lf 87970662170764) (lf 1080977167783411788) (lf 87970662170764) (lf 87970662170764)) (node (lf 35738222026805) (lf 129755928952906) (lf 35738222026805) (lf 35738222026805)) (lf 16443613413) (lf 3227955)) (node (node (lf 1286173) (lf 14966816828) (lf 1286173) (lf 1286173)) (lf 57729259987013) (lf 15772246187) (lf 1080973874818842696)) (node (node (lf 125355869667460) (lf 1062940778772611080) (lf 125355869667460) (lf 125355869667460)) (lf 925775) (lf 16443547861) (lf 85767007666204))) (node (node (node (lf 5033271307) (lf 1080977167783411764) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864341) (lf 127554489745446) (lf 64325255864341) (lf 64325255864341)) (lf 8191345281055680184474) (lf 1958079)) (node (node (lf 14161240211) (lf 9150548947436481200212) (lf 14161240211) (lf 14161240211)) (node (lf 532543) (lf 134156257230956) (lf 532543) (lf 532543)) (lf 16577781959) (lf 3342661)) (node (node (lf 121506840682645) (lf 15839518828) (lf 121506840682645) (lf 121506840682645)) (lf 57730333745161) (lf 1080994218402152620) (lf 8855193839290336739344)) (node (node (lf 1035927981128999046) (lf 108857557303304) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 8929206034056162730178) (lf 66528306077785) (lf 9150485866255372320796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084369471799921393704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944579064430763) (lf 134149814779916) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 64327403610133) (lf 2056435)) (node (node (lf 81000834017453136196747268) (lf 900825483691229248) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524279136297) (lf 134152364916786) (lf 66524279136297) (lf 66524279136297)) (lf 843877) (lf 3350935)) (node (node (lf 1499287) (lf 1004411578487455764) (lf 1499287) (lf 1499287)) (node (lf 1630403) (lf 1062957271447437380) (lf 1630403) (lf 1630403)) (lf 136904835899593) (lf 3244397)) (node (node (lf 1269903) (lf 122608834773062) (lf 1269903) (lf 1269903)) (lf 51132458688581) (lf 140753663541480) (lf 864770298393133072))) (node (node (node (lf 4630683653) (lf 954857684640104492) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 9003074034455920082956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 990909030104334484) (lf 17248985309)) (node (node (lf 9731956871) (lf 9150512912042392404040) (lf 9731956871) (lf 9731956871)) (node (lf 33539064487979) (lf 134153036005436) (lf 33539064487979) (lf 33539064487979)) (lf 1089999768121016514) (lf 3490077)) (node (node (lf 6107144219) (lf 1004400584847409194) (lf 6107144219) (lf 6107144219)) (lf 98531217785703672605851654) (lf 7315742763) (lf 3473791)) (node (node (lf 10805813393) (lf 129757338239064) (lf 10805813393) (lf 10805813393)) (lf 5302214727) (lf 2007157) (lf 9150512881256066826256))) (node (node (node (lf 891803995751956615) (lf 954865381221548084) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 133053390700723) (lf 8117450179329202356244) (lf 133053390700723) (lf 133053390700723)) (lf 5973401673) (lf 2105591)) (node (node (lf 10738606220) (lf 1080980466318344268) (lf 10738606220) (lf 10738606220)) (node (lf 33539064504349) (lf 127557442535506) (lf 33539064504349) (lf 33539064504349)) (lf 2007269) (lf 3359035)) (node (node (lf 33537050976269) (lf 13557555274) (lf 33537050976269) (lf 33537050976269)) (lf 57730333745223) (lf 62129722466349) (lf 963883583041880142)) (node (node (lf 30239724216359) (lf 12616957960) (lf 30239724216359) (lf 30239724216359)) (lf 630801) (lf 16712130791) (lf 837755297698627612))) (node (node (node (lf 11476770955) (lf 864791189114060854) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 97867943788586) (lf 31339772796967) (lf 31339772796967)) (lf 1810525) (lf 1056889)) (node (node (lf 46732801187861) (lf 14965997631) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564859) (lf 7748479288848530505784) (lf 1564859) (lf 1564859)) (lf 1908841) (lf 3195211)) (node (node (lf 121506572181645) (lf 1004413779524010034) (lf 121506572181645) (lf 121506572181645)) (lf 15570903238) (lf 16175194319) (lf 774698305845559312)) (node (node (lf 57728185999399) (lf 81373255860236) (lf 57728185999399) (lf 57728185999399)) (lf 8929206034056095482002) (lf 66527500640313) (lf 981870486714155036)))) (node (node (node (node (lf 1597573) (lf 7379562412976084877352) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8117396131735627300876) (lf 1417261) (lf 1417261)) (lf 64327135043605) (lf 16846315739)) (node (node (lf 95118293049483) (lf 927847081589702720) (lf 95118293049483) (lf 95118293049483)) (node (lf 66524816023593) (lf 12348751928) (lf 66524816023593) (lf 66524816023593)) (lf 942183) (lf 3326217)) (node (node (lf 12282159239) (lf 1004423673115541524) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943860034904130) (lf 1044943972181147718) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 132506789159081) (lf 3482023)) (node (node (lf 1564823) (lf 1004418179181199434) (lf 1564823) (lf 1564823)) (lf 51132458688525) (lf 7852679219) (lf 9150449830861283524624))) (node (node (node (lf 1220741) (lf 954857684640301100) (lf 1220741) (lf 1220741)) (node (lf 1071961176664260774) (lf 101165002326036) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 48934106587207) (lf 16443613405)) (node (node (lf 13892706443) (lf 9150539933640156676168) (lf 13892706443) (lf 13892706443)) (node (lf 103916399583387) (lf 120959433146436) (lf 103916399583387) (lf 103916399583387)) (lf 7047258181) (lf 3162411)) (node (node (lf 12550643867) (lf 1004418177033715754) (lf 12550643867) (lf 12550643867)) (lf 113812943986823) (lf 16040960235) (lf 900827137522073616)) (node (node (lf 12953329809) (lf 1099008066416705644) (lf 12953329809) (lf 12953329809)) (lf 131405532684431) (lf 13724918087124272185396) (lf 9150548910053085855760))) (node (node (node (lf 9740205138888510980100) (lf 954868679756480564) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538930286643) (lf 97867675353126) (lf 33538930286643) (lf 33538930286643)) (lf 8120901705) (lf 2056439)) (node (node (lf 5570453523) (lf 1117010363385823308) (lf 5570453523) (lf 5570453523)) (node (lf 12953559227) (lf 15570108504) (lf 12953559227) (lf 12953559227)) (lf 7047274535) (lf 3506497)) (node (node (lf 85835946946058649289785356) (lf 1826904) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7047028805) (lf 13429720636300764741676) (lf 7084252365015470014480)) (node (node (lf 100617059377319) (lf 720904) (lf 100617059377319) (lf 100617059377319)) (lf 7583899665) (lf 16577880247) (lf 864776895462899740))) (node (node (node (lf 11476885643) (lf 7896107283534492270646) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669463) (lf 11409227818) (lf 135802102669463) (lf 135802102669463)) (lf 6241755165) (lf 2105593)) (node (node (lf 83418980840616371454885892) (lf 122608700391432) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11806492703664705601568) (lf 8707773031077955321912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 108807751456828358694338600) (lf 3277139)) (node (node (lf 8117288054694580748428) (lf 1062972119552196658) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 99740291179273090748661770) (lf 16040911055) (lf 864770297587728400)) (node (node (lf 15637749927) (lf 93467883945996) (lf 15637749927) (lf 15637749927)) (lf 64327403610195) (lf 136905775554745) (lf 8043735265026314502172)))) (node (node (node (node (lf 1597587) (lf 7822320299542938452008) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 7453367388276404027404) (lf 59927477723149) (lf 59927477723149)) (lf 134704470319301) (lf 16846119099)) (node (node (lf 95118293049477) (lf 9150539929242110165056) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639145) (lf 107764756545596) (lf 12416639145) (lf 12416639145)) (lf 1892581) (lf 3326221)) (node (node (lf 12416458901) (lf 12819152934) (lf 12416458901) (lf 12416458901)) (node (lf 97926681115943859833552900) (lf 9003002015344788996178) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8855486620552901755048) (lf 3342709)) (node (node (lf 8191210140627507527822) (lf 1099000918181838922) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 5167947789) (lf 16443662547) (lf 8855337954478412857360))) (node (node (node (lf 2617319431) (lf 900815588086579246) (lf 2617319431) (lf 2617319431)) (node (lf 32439284441139) (lf 115458653700116) (lf 32439284441139) (lf 32439284441139)) (lf 135804116164807) (lf 1153058959936815324)) (node (node (lf 1187857) (lf 9150566955237920948296) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029082) (lf 13288276038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906709733) (lf 3457327)) (node (node (lf 12550627467) (lf 1099000916034355242) (lf 12550627467) (lf 12550627467)) (lf 8486466154191170060422) (lf 16040943819) (lf 900827140072210486)) (node (node (lf 11611218053) (lf 1044912086343319560) (lf 11611218053) (lf 11611218053)) (lf 1071978770998018190) (lf 16712114419) (lf 7379472334386467536924))) (node (node (node (lf 9740205152083120300036) (lf 1080973869248479284) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325524299827) (lf 111061815083046) (lf 64325524299827) (lf 64325524299827)) (lf 121510733439179) (lf 2023663)) (node (node (lf 14161191059) (lf 9150539936938691559502) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 129757136912476) (lf 12953559213) (lf 12953559213)) (lf 15638257863) (lf 3195205)) (node (node (lf 121506572230805) (lf 15570821224) (lf 121506572230805) (lf 121506572230805)) (lf 57729259970569) (lf 15906726061) (lf 9150287701274697891856)) (node (node (lf 127005875314855) (lf 103359999082504) (lf 127005875314855) (lf 127005875314855)) (lf 50033618214931) (lf 9150697582724241866934) (lf 900805692481929244))) (node (node (node (lf 1155085) (lf 9150539923744552026166) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 101167015591986) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 121510666338460) (lf 17249018049)) (node (node (lf 117108525670547) (lf 12818939916) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027620231151776) (lf 891820484265033796) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 132506789404873) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 1004411581708681284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1053962173398212802) (lf 1974385) (lf 1080943082922737680)) (node (node (lf 32438747504683) (lf 107761535320076) (lf 32438747504683) (lf 32438747504683)) (lf 64327135158341) (lf 136905641238713) (lf 6862963506918730334248))))) (node (node (node (node (node (lf 90119) (lf 864783491727261736) (lf 90119) (lf 90119)) (node (lf 129205167038635) (lf 120955675049996) (lf 129205167038635) (lf 129205167038635)) (lf 51133264076821) (lf 1153058410315186360)) (node (node (lf 42334217805837) (lf 9150449853951027707962) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279136309) (lf 120958225186866) (lf 66524279136309) (lf 66524279136309)) (lf 8657805401) (lf 3285391)) (node (node (lf 10256777044238822162438) (lf 14966489108) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 614467) (lf 9002956971651933814852) (lf 614467) (lf 614467)) (lf 136905372803301) (lf 3211625)) (node (node (lf 1564833) (lf 1062972120760156228) (lf 1564833) (lf 1564833)) (lf 5167996997) (lf 1153054011731837160) (lf 9150404794865009737744))) (node (node (node (lf 4630585349) (lf 1116985074618302504) (lf 4630585349) (lf 4630585349)) (node (lf 15906349229) (lf 8707773006888699510796) (lf 15906349229) (lf 15906349229)) (lf 134705007206549) (lf 16846266557)) (node (node (lf 774704907479523460) (lf 1117002666804346952) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16711622825) (lf 120958896275516) (lf 16711622825) (lf 16711622825)) (lf 1990887) (lf 3326229)) (node (node (lf 12349341846) (lf 1062972118746890278) (lf 12349341846) (lf 12349341846)) (lf 1026937276495052932) (lf 7449976939) (lf 3187075)) (node (node (lf 270353) (lf 1099000918718709842) (lf 270353) (lf 270353)) (lf 51132458639373) (lf 16846315699) (lf 1116971880478769168))) (node (node (node (lf 11208417415) (lf 954863182198259764) (lf 11208417415) (lf 11208417415)) (node (lf 133602945163411) (lf 134150351650836) (lf 133602945163411) (lf 133602945163411)) (lf 9076798001593970114710) (lf 1153055660864929980)) (node (node (lf 9731948684) (lf 1117005965339246668) (lf 9731948684) (lf 9731948684)) (node (lf 35738222026797) (lf 134153975529546) (lf 35738222026797) (lf 35738222026797)) (lf 15906676933) (lf 3309875)) (node (node (lf 15944730714125) (lf 13154902084) (lf 15944730714125) (lf 15944730714125)) (lf 40136939708425) (lf 9224444023324234301610) (lf 113262784528460)) (node (node (lf 15302197380) (lf 11408850952) (lf 15302197380) (lf 15302197380)) (lf 647185) (lf 1117027414004498644) (lf 954848888547082268))) (node (node (node (lf 5033517067) (lf 1117005965339246644) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299797) (lf 129753513033766) (lf 64325524299797) (lf 64325524299797)) (lf 9224371956933029675162) (lf 1827007)) (node (node (lf 14161436819) (lf 9150566961834990714964) (lf 14161436819) (lf 14161436819)) (node (lf 516155) (lf 6936804531906789441586) (lf 516155) (lf 516155)) (lf 16577781927) (lf 3162439)) (node (node (lf 121506840682637) (lf 16376127604) (lf 121506840682637) (lf 121506840682637)) (lf 128106595147973) (lf 7584210991) (lf 9150341744470226436112)) (node (node (lf 1035927981531652230) (lf 127550328864776) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8043744303020015894674) (lf 66528306077753) (lf 927827290380402716)))) (node (node (node (node (lf 1106053) (lf 819747496258879528) (lf 1106053) (lf 1106053)) (node (lf 1053937981860438154) (lf 8707664920497642422284) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 64327672045637) (lf 2056427)) (node (node (lf 81000834017453136398098436) (lf 7822320312737077985344) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35737953542185) (lf 103366441533496) (lf 35737953542185) (lf 35737953542185)) (lf 876645) (lf 3178761)) (node (node (lf 1761431) (lf 1004413777510744084) (lf 1761431) (lf 1761431)) (node (lf 1663171) (lf 1098986069003272260) (lf 1663171) (lf 1663171)) (lf 136904835899561) (lf 3309933)) (node (node (lf 1564827) (lf 1004423676470984774) (lf 1564827) (lf 1564827)) (lf 59928551710789) (lf 140753663525096) (lf 7600923328666862616592))) (node (node (node (lf 10000375941) (lf 7822257251347178405932) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 91269397528596) (lf 131403384971431) (lf 131403384971431)) (lf 1098999269653364884) (lf 17248985277)) (node (node (lf 11745239183) (lf 7896161336625625464904) (lf 11745239183) (lf 11745239183)) (node (lf 32439015923739) (lf 111063828348996) (lf 32439015923739) (lf 32439015923739)) (lf 1876069) (lf 3359007)) (node (node (lf 6107389979) (lf 1004410480452206634) (lf 6107389979) (lf 6107389979)) (lf 98531217821732469624815622) (lf 7449960523) (lf 3506559)) (node (node (lf 12953329821) (lf 134155384815704) (lf 12953329821) (lf 12953329821)) (lf 5302181903) (lf 66528305913909) (lf 7896161305839299887120))) (node (node (node (lf 22541129293831) (lf 1080966172666970164) (lf 22541129293831) (lf 22541129293831)) (node (lf 133053122240658) (lf 945837291514511380) (lf 133053122240658) (lf 133053122240658)) (lf 8120901719) (lf 2105583)) (node (node (lf 1543675923) (lf 1117009263874179148) (lf 1543675923) (lf 1543675923)) (node (lf 35738221977645) (lf 129756465823826) (lf 35738221977645) (lf 35738221977645)) (lf 1876165) (lf 3350935)) (node (node (lf 51129237020685) (lf 14966931530) (lf 51129237020685) (lf 51129237020685)) (lf 48933166964745) (lf 13429734148749317144620) (lf 1080981571400237142)) (node (node (lf 88859811084653856798556166) (lf 13153894408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7583932433) (lf 16712130775) (lf 8855274910680699322396))) (node (node (node (lf 13624254603) (lf 7822284278442500816950) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957927) (lf 101166478721066) (lf 101717107957927) (lf 101717107957927)) (lf 6241869901) (lf 8658034753)) (node (node (lf 10182981046450943836164) (lf 134155384815679) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564855) (lf 8117414170323392626744) (lf 1564855) (lf 1564855)) (lf 66528037642343) (lf 3260747)) (node (node (lf 121508719730837) (lf 1004418177570586674) (lf 121508719730837) (lf 121508719730837)) (lf 15570903236) (lf 16175194287) (lf 8855211853688846254096)) (node (node (lf 57727112241161) (lf 91268860657676) (lf 57727112241161) (lf 57727112241161)) (lf 1744981) (lf 113643749955258445950812216) (lf 1080949679992700956)))) (node (node (node (node (lf 1138823) (lf 864783492532666408) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 8560117989505461846028) (lf 33538124898317) (lf 33538124898317)) (lf 121510330785989) (lf 16846315707)) (node (node (lf 86321394720901) (lf 1080969471202000960) (lf 86321394720901) (lf 86321394720901)) (node (lf 11511308765289750364200) (lf 127555697705016) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 942187) (lf 3178765)) (node (node (lf 14429642887) (lf 1062972117538930708) (lf 14429642887) (lf 14429642887)) (node (lf 97926090784102505085681668) (lf 8707854105766852788298) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136904835670185) (lf 3178869)) (node (node (lf 1826967) (lf 122609103208522) (lf 1826967) (lf 1826967)) (lf 59928551710733) (lf 7718199347) (lf 900799095412162576))) (node (node (node (lf 13221666949) (lf 1080958476085723180) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 103364025614356) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 65426915254343) (lf 16443613373)) (node (node (lf 11745222791) (lf 8855401035659521736776) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393259) (lf 127556503011396) (lf 138001394393259) (lf 138001394393259)) (lf 7852630117) (lf 3244331)) (node (node (lf 14698127515) (lf 122606955724842) (lf 14698127515) (lf 14698127515)) (lf 8486466157489772093634) (lf 16846266603) (lf 963877532305375248)) (node (node (lf 319523) (lf 747674506507681800) (lf 319523) (lf 319523)) (lf 1071978770998051014) (lf 112434528969722038816768052) (lf 9150666003643397701648))) (node (node (node (lf 79791760605864921497911300) (lf 1080969471201902644) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579221) (lf 101166210285606) (lf 31339638579221) (lf 31339638579221)) (lf 51133398278219) (lf 2056431)) (node (node (lf 10134659219) (lf 1117012562409111628) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 15838576728) (lf 12685107373) (lf 12685107373)) (lf 6912794663) (lf 3522881)) (node (node (lf 85837127663781805736280076) (lf 14765514844) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4899512329) (lf 13429734148748914294828) (lf 7379400270195359711248)) (node (node (lf 96218610196615) (lf 15570108424) (lf 96218610196615) (lf 96218610196615)) (lf 925713) (lf 16577781975) (lf 7896071240443822080028))) (node (node (node (lf 13624369291) (lf 8855337975369133785142) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 127554758180906) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832853205) (lf 2105585)) (node (node (lf 10182981059645553156100) (lf 14965997576) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11806492703664705568800) (lf 1044938474623008828) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 108807751488355205487591464) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 1099000916571226162) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 99740291233316286277107722) (lf 16040911023) (lf 900799095143563280)) (node (node (lf 128105521160359) (lf 97865930522636) (lf 128105521160359) (lf 128105521160359)) (lf 48933972369429) (lf 136905775456441) (lf 9150539909450900865052)))) (node (node (node (node (lf 873778601320824964) (lf 7896107275837910876200) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12684992683) (lf 882782498684698636) (lf 12684992683) (lf 12684992683)) (lf 117112149942421) (lf 16846332141)) (node (node (lf 702640716170477700) (lf 927851479636213832) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 136901614297257) (lf 108864268189756) (lf 136901614297257) (lf 136901614297257)) (lf 1925349) (lf 3178773)) (node (node (lf 101165808402580) (lf 1004410480183771174) (lf 101165808402580) (lf 101165808402580)) (node (lf 1026937276696404162) (lf 1098999263142838360) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9150634525732254580904) (lf 3252619)) (node (node (lf 2214830097) (lf 115461539430482) (lf 2214830097) (lf 2214830097)) (lf 7315628109) (lf 16443662515) (lf 927820693310636048))) (node (node (node (lf 4764803079) (lf 7896107279136445759534) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 9932832788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1108007568553951430) (lf 1153058959936815292)) (node (node (lf 9346855575561) (lf 9150666034429723279432) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150619963546) (lf 129755660517446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16443580645) (lf 3506479)) (node (node (lf 14698111115) (lf 12819251250) (lf 14698111115) (lf 14698111115)) (lf 8486466157489704943750) (lf 16040943787) (lf 900827140743299136)) (node (node (lf 15369347241) (lf 1062926485121237000) (lf 15369347241) (lf 15369347241)) (lf 8781650092016033906830) (lf 16443662549) (lf 774704902915325980))) (node (node (node (lf 1138699) (lf 116553870311476) (lf 1138699) (lf 1138699)) (node (lf 64324987412501) (lf 115459861659686) (lf 64324987412501) (lf 64324987412501)) (lf 121510733373595) (lf 2023647)) (node (node (lf 12013723795) (lf 9150548944137946316878) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 134155183489116) (lf 12953559197) (lf 12953559197)) (lf 15638257831) (lf 3227973)) (node (node (lf 121508719730843) (lf 15571083368) (lf 121508719730843) (lf 121508719730843)) (lf 7047159881) (lf 132507057823917) (lf 756683907336044560)) (node (node (lf 819750800968704134) (lf 1044938474622779400) (lf 819750800968704134) (lf 819750800968704134)) (lf 102158438002440724053245970) (lf 2039929) (lf 7822320292945868685340))) (node (node (node (lf 24740152582155) (lf 7379562422871689527354) (lf 24740152582155) (lf 24740152582155)) (node (lf 9076653868811560468630) (lf 103366038880306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827035) (lf 17248952513)) (node (node (lf 10537312389) (lf 14966423564) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231119008) (lf 8117477227315245695044) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 132506789404841) (lf 3162467)) (node (node (lf 10551816850932691550222) (lf 1004413780731969604) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 981897982089117834) (lf 7584194665) (lf 1116971880478572560)) (node (node (lf 90068884532266470469812234) (lf 108861046964236) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 46734814781461) (lf 1153058410315284712) (lf 7084324435803647606824))))))
set_option maxRecDepth 524288 in
private def p18971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11aa233c47f08cd119623f846488d311fc2344b43861e2d0a60ec30d183930661508c18980713246014bf786222fda621c4cd02510b7e0d782de8df3120437c4b7185de2dc2378c0370de131062b7858c987f032c02181e2987b20640f284df06d530ee06e810498732edc18d46a58dee1a940794c37821e0482596cb2d047d30d608682a9024930ce0d58120986306c406541e1826a05ca0efc1df03c2003c24e81c6985f16dc616c31b18571b8c38d4c2981a2302a613c1b305f930965de871a9847131c1934c21827e2d7a60fc04b06d5307602584e9067d306e05b80b3003d0c6e181831a98330bbc2e8810d04f5122e339848a97370f2c5cd4b3b94822a9c0a68a06949f04f459d4a4b94960fd420684091491292e527840107fa292a527ca4f082a2c0a1f4c31107d1305e25e851e8577184c15d4c1589be147a609c56b0ad212b2608c2ef021a09da390c7230e41303e26f851a976b133c5da4c0d8c9a195431e4c0b860600b40798bb706350fa62d483e8981304cc04a8172980f19dc2b0863e980b2aec52383ff15a10fa607383e8980700c411481c4857b0bb415e4c0183022ffe0c5811e97fb00e41934bfb8356062c0bb4bf981ba0faa5fbc47f09020f925fac4e709c619a211fc1bb047d2fce18880dd07d12fc630982bc971f19dc5c74bef86220fa25f6c4f517d701645f4c7090d271bdc3494be7821a09f215fc2ed057d2f961768613057d2f8e09a817897c3151403c8210819306b404d80c884730bc411c4bdf899a07224fac9f513f608645054bdd896a13d258ac235161715dc2b984ac862f0c0c18b4a258372018c0ff48338f2e1f74040883294432884585835115f91ad610d86b494430d741a38b14872728941c98a21071e28aa1c9ca2507260e345114bdb86ba12d418d4bd983e609ec0f34393872628965138a25074a28725ebc3a1073a0e2c57f4bd5939603044fc4bd38caa192c3034bd194b607bc55b4bcf821e110a588c39507222c425e6c02b17852f2e0c0818b02412f26176859b0b3e0aea5e3c1b900ce07fa5e2c22517712f0e25c831c8d6b0ea425c852d060606e4031802b03fe1ad418e46e38dee1b8a5e0c1810316049a5dfc4cf0072071a5dec6f70d492eee01881c0977300c40e44bb78dca1a9e36786a6976b00e40e2481989d220622b3c6790c8502a62b382e9015208b216fc2df176719e417e4647813602543238043003d2ec64fe822515392dee0318b7a975f12dc2aa4bad972e19d43344bab861a120c240833e8d87103407940cd8e4e1b0a063c0cd030a031a094c035038d0496092818302512ea607383ec974f009c18c8055174b1a4436e4ba389860712305c2e50c152e860138318973f0c3402280bb067d2e761378818848f007c088824704f52e6e1eb83c50f3d1aee39586ba9733061c0cc80c4972f183c30684ac814f14f42bd40a38146004405342ff85d60bfa5cac4bf0b86146a5c9c4bf0bfa146a1ddc48301760eea5c8c06f07051bee36a86fd0df5182e0d482f6856304340d9829b024d04be305812f05612e3e2b48668971b00dc1914b8b838e00e401a8432971316a4073824e82fb166425685cd0b8d05ee0bd818102f92de624d8b790aa92e1e12f841501a203d25c2c4d700820cba394c1b1024d1a463948690970715bc2c5460987b210aa302c6090c9a18125c0c6770c792dfe0f7805896fb0eac2aa4b7b80460e8c060808896f31c2c39386fe8d4706ac09146878dc21a1c35180ee96ef0ad40ce4b7586322dbe2aa871f8dbe1c3638f870c8d6b2dbc35a4b738d0e1c642dc4b718bb6046413d4b6f8e4e1b6a5b6c4bb005a105418e4b6b8b0616043344b698802034c07a46f98bb6046422146af834605fc24586af0e561be25b3c7130d4517e62f985f90cd100ce019832296cb15b42c54b63830a060c11c865d04f92d862b7823896bf18442334b5b8986070a2abc30f16b5154e02381e4891f155c24785528b1f047408d819c8b131624327858e96bb14ac1c9855496b7151403c838081af036406b819c96b307cc0e04b5789920722596c6c30e4e1c5a359c4f516ae1aca1ddc579077508de17882368c8f05640b08095033a035c59646458c8a192c3234b2d813e007c0ac816116591bae24183ba8dcf1c9c37546838d061b9a5abc7270e091bc618586f096ab1c9c35a46ed8dd21bb25a9c64f0cae18fa365c10f03391a3634686ca8deb1a1c37a470789ea1a16342870696a313d424a85b08dd31a143744b4f8bca28325a6c4cf03912d2e4fd822714151bc62658429064d08ce17882328d131a2437846c58e4e1aca35bc6c50e3e1ada441c4d509e9045e0898117003d044608a8111003d04260858109003d0bf617582fc90e3184409b84669033012c0f242f585ca0bd2408c0db049d0a16142829105060a3c4084285910621c4142881891070a1c149880c85970b2c44147af8f66113c3d74b4981b62d1e2cf824e968b06ac0868126968704cc09b8382968312cc2f385b0967f06140c68178967b0d141ae835913c92cee329864b040a0afa59ccaab0afe2aa259acb3507960f4459bc3d70f2d2cd659a87a507a6229259ac3c916670f343ce4b318ca61944597c043165b011c0ce4b2b853a04340924b2980660c9a593c02f020929461f9840314a12c96181840b062d2c8e10e821913e9) (ReplayFast.packedGroup 6 0x30a620a8c289a37167406e842117dd346601f80589a2f018c0444d159a220c62684c03f1a11344e2a2807904253446372869500b132ce65984f49a1f14b43544d0d83e604a2612c0d104be33fc61286c29a170bb41778cf899ff12cc12f859519fd342634780589a0f14442ff4d0582d61902681c017013d34062608c2296db11745b64cff8bca10342db4cfd8996108c594425385da0bbc07385a904a533ee0798c250b6d33e62cf824c99ef13241148bb899eb018c0464cf38b3a33c625f85c699df05b45934ced86a2134c675c03f060933a61a284d317b9339e2f4877e8d8f08fc35286c699cb06540c3812699c716745e34ce1832a061c0904cdf899a071a2d1c5a70b4532d600f8c1b1969080e2df85c51615076611b8239040607642564cdd8c9a19742c342f983660be266dc35917b9187601e802700b22e9418b4141828218742334cd98cea170c3014cd7815602b400f4cd585ae2f92669c5d904fd2cc63278b3104712c5e2e485ee95ff0e4c38a8aff07522c5a070c0e501c206723d6c3cd07821eb2668c2ed026a0672470c135057d237646e83c70f651ede66887b7078e2382668c3d7078a1eb2667c57901760ef2615cc2b0b6132ae6558318999b14ec1074c9585b23252625c1a918951e661e083cd07921e62665cccb11b20f044704ccb87960f444534cc7998e1edc1e587a6999304d45f84cc7879a0f5c46c478785061e1a291c59f0b8d1486290849d0a45331607d8103003d330e01e81d0996f15e465b4cc1832609fa65fc4cf184509de13b85d504a132f606d824a997704642224cb9983608e265bc0bb047132c614c82ff0c9a193c6584cb5840208da659c685093532c60ea8239032609f2602c0bb180932be0448cad8d3a1b92655c4f519531a1436e4867826203e40bb461b8c36081c15f4863831a032a3bfc86310ce1dfa653c56101452c962b0858a8eff2c943bf4ca58212049a651c49f0952171a650c4cd0385327e0e081c30022127c1074243840a090a64ec60f0421326e0d5817882af0bd40ab86ad8d5a1b52036c06d0062028264cc1ab02e5325e33b85611705090e121801e9767130c28f41b5836a2eca64ac13517c9324e32686550c8532462aa87118d3a1c42647ca0713fa0e345004c8d8ba619a22d1c5a30cd1322e33f82fc991314ec2648564990f00d40e44c8580560232641c5430425320630d82be98ff19fc6134c7d8cf2309a365c4810d9531ee07f80f9003d3006600817498f3026c0578c6898ef08cc11c8573042131d604c80c698e7044413e4c718cfe31860d98c6098df157c2564c6d8132024c00f4c6b830a064c08f4c698362030a633c10d04f53196017809e98c702b40654c6185460bfa62fc18518bb064c09048678782219c62dc0b11861316626f81e298af131c18f4c558992070a629c13708d13146274833c989f0cc41de8c4d8cba1112625c67305e931260748120988f04340914c45956a0e745034c2f873627f2602c579046d292e5258c0497cf27544e7840913b52f6e1128bba97b3130418f4bcd820204825e1c6e30d152e9e01a8ba18986071a5c7c4bd0a351ac60bf86b0970f15b41de4b7d897630ba5bdc4bd181d2dd62b6858496c726e44ec821b138d2d465048ae1043629da592c3cd10c52c5607385a904a12c4600780190209191e01786468e632f640f1424785de091a397c30316e91cb62598b508e570bbc5f3472785e22c52391c303174d1b0e01286c28e3312dc5be4715872e2c42389c3a917991c0e0138bda8dfb183c5c746f786062f0a36cc30317410cbe10d8b7a85ef061c5b142e9805a2e1a172c2e505ed08b6174822c83ff06e40ff4305860a0cba0e8c1b703a1073e0db81ce83a706dc0e94375860e0dd2120c1bb04810bce17282f286330c0c18c46d7805a2c9218ac30306290c76181831c87bf0c241ef432d860a0cb2367c6d90dad1b0636c86c082ff1bf40bf46ad8dfa1ab2083c6cf020d0036367800c8d3b1b3c34e46958d9e1a5234dc6f70d351af638a86bc8d931c8c36446cd8e561b32380c7130e311aa639386a88d031c9c34046f38e4e1bca324c72d0c911bfe39886488d631cbc324449b8e02126a354c6ff09351a2e381849a82ff1ac40bf41078d52041a006c68b00191a06340800c984700dc212832686ef0c1c1bb43e186120f82528c40b14a130861858c2297fb11fc610448b8352122a15dc2ed05752d7e23f8b5e96530c2c5944bf986162ff25e7c481179d2fc61768bf0978f0c445fc4b9d89d22e72305c6730c152ea62998bc6972316a45d44b6d861e2e42173c30316d904be173812e970b0c145c24b8d86162e32019c30b00652d861788b6090e311e44384b59806a2d6211ac2f104690efe24183be864b0c2c192432386160c8a231c47f08c50c861858320864f0c2c193431f86160c7a1c2c30f07090dfe187837e86fb0c3c1be43b989060ee21dbc483076d0ef624183bc84f30bbc13c427d85de09f213fc2ef04fd0f9618883e485830bb416042b985da0ae21f6c31107d90f9e18883e6867b0c3419e44478902111a222c4810889110e240844284ef0bbc13b427b85de09ea19fc30d067d0cee186833a866f0c3419b4339861a0ce21c0c30f07010e0e187838287d70c441f5443f890210fa220c48108810bee17582fa85f30bac17c446b88fe)) (q (ReplayFast.packedGroup 6 0xec47d81ef09e6015c05481ce8c1326bc240847f0856269c268c457089e238a1f0c40f080626ba1eec02b096a125426a84d306e6103c6158d6686e712042418929183a264a195c3a7005612d4181848108fe0cac4ce89af0806359c36d86e706e20f741888b911aba25dc0dd86a911ae120c1b9847102021fca1eec47f0856269c22b88e686ef120423f8d6086e3120423f84970b220ddc6b089a6865700ac25a86590ca211fc2078d670dc21c04195842b11ce11c42d887f70b2216542c9864105b224cc4b7432b881e12d4240847f01ba0fb42c885b0860f00344af848108fe26644d984b300f60c1c1f7832b06e226141c8831d0dba1a141ee89a301ba26a41f685e519b612840f48b8a87bb26640068307065618241b8c95f136612cc328865f1aee268c2ff89a90bca0dc41b288f886e301ec240848306e210d44c78c1d124a23e41bac03d03de2fb21b8c48108fe120c47488df06e22352183c3070657008c47c4307936635744d1859312be12cc4cc806506ea0cac1ed898507fa0e44240847f0906232446588c1063a0f741b983070db50f6e01b8c2086eb35744d189b1072e26cc4af86510cbe17fc4d483f50bca233a195c1b9127213241118c8680f7120424184d509a6249460e898e801b257c006807b0de21a241f083db13090c1e373830706560dd21edc3910056257c25a8bf713460194183848108fe120c35c88c9119623043a4831d07b60f741b986db06571a04354803b0656134235ccbf713460fcc4d443e18d12196435c84b50dde0f845fb840313410f861ca8bf700fa25cc1f089a48ddf0fe46a546b9872a2fdc03e86590312064423f898108ae352c23987ed02f20b846b2468997ee01f44ca899912fe0e9c1fc868913360f860c4819108fe232c23883e10fd11a265fb8995133225fc1fc83a70cb2194423f85491b02232c41a847111ee1fa21f0c63702f101ee5fb807d0312064423f8915121e05d4488845700f61fd41f8891280f7243c48a8bf7122219642398d4a801b241c1f7807d12be066c0c88429084222dc03d892d001a35fc10d852d07c236141558a250d6a1ae44c0897f130a1a241bb43e18a5a12c403181b9084210a41f7895907560f844ca897f12da165c015831d0db61b94379898a87c325cc4c0845706ee1bbc37a83e112d525ce1d5802b063a1b7c3868b5c801b257c1f78429084222dc49680630372360c4d489a3133226141848533096a00ac1c8831d0db61b943798d891b0a25cc06a859707be00343548435007613462688bab131d360e4af83ef0852108445b892d00c606e403e8191033601ec32c8d87132a265c4bf84b500560e9c18e86db0dca1bcc6c584971316360c4b6498b88422654184899707de03541ef800d086a00ec4c5830d1989362e379830900c606e46c48d8512da03542cb83df001a1aa421a803b09a22eac4c54d898cb206446c44d878cb206442998d871302115c1bb86ef0dea0f846c1896a9b13356415f4d878a660e5425a802b063a1b6c373837712a136162cf893381b60942496c659032224bc4998935127212d401584571af21b6c36f86f30e1a0f845ae892d1276360e2cf80db04a218dc15f48b7884210a41f786510902197c23f88b71afe360c4c1898112fe261422b87150a5623441bb844f0dde235c37a860705420f845a4896a9b07256418187130dbe1c344af84b1129e2d765ae8d81842a35926bfc95f0ca2120432f847f133626c44d689a5130e0e4422b84b50056234418e844f0db6235c379860705420f845a48974916f088c6b244d799ea32b437b432d89020f1445b40418082135c1964d7d844a35a26bdc4c7184535e61c8831c9aef107c6ae471984361c626bac48108fe120c1bf837d003635ce25483ec9ae308ac6b24d6f88fe120c03c8545070935b62cf82509ad711fc241837f06fa004424f83269ad313345dc4339890211fc24183370672129400b83849acf0e9c18e4d65806a2f7a6b1c1970312049a4d5c1970312048247bc2e10c850d4622a83410902120c4d588f706ba0d444c1898d06720cdc007849d0645358606e83ec9abf13240944d5d890211fc1f34bf78b3a2fda1f3c0dd07cd2dce5b986e09ab7089c62a4d59844e355e2648c869aab11fc2418c8f8a720df25ebcbd7191d31460258c509aa719ec3034d51853a09f26a2cca909e51a963528d449a9f137c137437780ca0e541bb4d4d855609426a5c3d908da352a5b4c267029a2da26a5c46308ae0e544654d4988ae232a29dc53b0ac9351e5de8d458e3616e26a1c539070135062f285b09a7f15141c14d3d80ca0e5c0444d2784ce349c0a6871b177a2da269dc52d04362892137c26f03c9330e26a8cc29a7309bc1274d37821e110269ac3a9063134ce102813d057134c6017810500360292697c01b0141055e0d0815687c303542cb83e0852f09b414b4d2d801609022f7c66f0bde1c9617286cf8d9e1c92363c0d1005a1b1a695c2ed05de09342508d2b178a23f2695cd0b1a56152432d86530c7d34ae4b18cf711f934a6009801b013d267e20583ff133d349e20085930b71349617682ef19791c66296871886ef115c1bb4d2380ae2fa427946ed8dda0dd2690c59d17dd347e68c891d974a0c6a0efc91d03be07cc6724d1d82520482688c1f1004e34420efc2ef05e2077a0e2c00f0389) (ReplayFast.packedGroup 6 0xc6a0c8c00d1ade01ec481895f08b212c40e78305122206446b5890b005600ec1f98339063506466b789030a5a086c2588423121600ac1d48190860b10645fb41cf80f6121448a419180761cba03dc95f08b212c40068d6f08fe120c298807b086e073c0c88351125e0cac4c081b90a5a0c2424d86e906fe0df400b84a5175625f41a68435060a00fc47a435192be003422c853100f606440e784371ade0ddc1a883f312690d466b78351127a12c401583a906b20c6437087011a810dde4af8459096200ac1d4800d0a6201ec0e78359043614b43974191839e10dc2588d6f092e16440c8802b07520d6418c86db16aa0ddc2c9859706a225dc49e80db1a9a34ea1bbc4b100560ea46b7893504361cba0e7c437039e26846b7859306a226ba0c8c4370cb206444c085930b2e26244b58639057e36120e7c9831ade24dc1818437096235bc0dc852d13420d444d783fd0e261b6c35484d509a6073a1a8c07d0bc10ce6296821b07522dba0cdcca917b901ee298895f1ade0d4403d8937125e00ac49c83ab09621204241835908060c6437086dd0e021a140cd85b1127a310c0f4848b19d213544988c1d1235066e497802b12720eac25884950b22122c1bb81e9126a310c2c9896880f70d44298895f096206e40cd8499092a16441bb807b12d2310c0f484ef130626041d8870509ea0d041a6833912f913be2c88377092a12c401583a9091626842cb89711b0a26a41fc84d185561ad2245c35919b632a418c419b86a214c44af86590ca218f429681b90962310c0f4819b06ee122c4c0832b0a4a0c241d883390e0a0d0427a448b8a5a086c258802b0752134426a84d30916073a0cdc1e90a5a06e42588d6f0cce198c0cd81970cbe11fc24184a7095216742cf8385002e2eac29284d109aa134c27744d189621342292c9810656260c4be830909360d3438344ef924208dc39844d187520c0c296821b03722de203dc52d037212c4277830309a201ec4d183fd0b262f0c38944ef8a5a086c0dc84b113020cac277898486a314c41a844ef86120eac2c98b7886a335bc4af83510bca24dc4c189a909a30c0c20787190e3e1c4a1a8cd6f12be0d4449b8983043600ac1d484d106820d1419c898c89a314b4258872e86a3257c2588d6f06a224e44c2821b0a5a00ac1d4848b86b21cba1a8cd6f12d224ac1a88d65042a13341d5895f0bbe12c40dc852d09160ddc2e383ef0aaa1c2c38786e3062a260419583090761122e2c8894900560d6429681b909620c0c18c86db0dbe1aa438684ef0aa11166006895f122e116425a8531130d11664af800d122e35d44d28d6f1276122c22c807d08fe120c1be8525093e14c44c3802b09a21b6c18c831b074e0ff44d889b50bc318e46b844d18372134410a8c868a6311fc241837d093e196432886f1184618f2297c01b02091166240848309aa134c22c44d186122d543548a250b2e164c15589751b0a26d2245c341067226441a689ac89131b9434e8d16876314b45aa86a91a76165c2c982ab12d636144c4400d801a26ac1d88cbf005625221f0c4cf17f10ec61d8896513560f8410a8d5687c300344d58d7b07c2252421b895f09661222020c3ad008112264a7895100ca0e442c983fd1ab20c744a286db0dca1b845aa869d0e0202346ab822312562ea416685b8890f0c74656808c87c30ec400689650c6a25a21d8c9ab001a257c1d883e1084e25a21f0c4b1129e25a46b28035042a1344244894907c225521d8c00d0762121c245894e89a3133c193448b92be12c4295839719220e5c032847f011a051423e4489872e14ac5b74487876226ac006847f043a25140b7847c876316b44af84b1001a26ac21b83ef084a25244a7895512a20ec42f285931855116e1ae86d888b3264460e892688af0d7468844398fee02043d94437883635721d8c3b107c30e441ac831887bb06a433982e50df6122a1d8c983132e26bc4d083fd1af10e56656831886eb06ec35485970b2a244420c891886e30dcc21189191226164c2f28cb280770d74478400d80fa06240c8800d00762454487817506e10dce240848309aa134c4808c1d12190dc61ca891912be194432f89130bfe17941d983b0860f0d94478403b801a0c1c01d837106e60e546bb86510cbe11fc2ff837507ba0f8422b83f111cd0f864d38405119d0f761d88101076711c43f843b188fe235a1bac39508fe268422b88d686e70c1c006803b06e20e546bb895f06e60dd42f289a108ae11fc32c865102021fb40a9897b1ab218f21bac9af134e115c240847f089e23421b9c48108fe0dcc4d789a707e213421b9c95f0cb217944d083fb1a950dc624289968657120424184d509a6247c60e897c80770c1c006803b12fe257c4c489830bca23ac32f86510bfe120423f848311ea008c1b2832b123e30744be836b115a22f445c83b307621224243845b08b210e421b86b08657260c1b289890bca12cc26a83748077197c00686510bfe0c1c4af803b065617944aa432b87ba0caa0e7c4810906248c60e898c8077257c01d84d509a60dca01dc95f135e0d6401584b507c2359c36d86e7133a0dc436e86850dca1a5434183030cbe19442ff832b0bd617842f689790c120ddc25384a10076073c6868928839f113c5c2403b91de1b144af8373132606dc35485330a5e14c437f86c11756))) (q (q (ReplayFast.packedGroup 6 0x104c2088aba8f73202c16487b89213272c54b81ef14ad241e4de81ed136d203e41388170516203a481c90313d607b44e2490383e207ac5354901898615d241ac1b11069238e47188a491ff2ff46a148fb866a0da2271c4e303c523e65728415148923de56c8415147d23d655d8ab3081a28e2478c8f1068523b647688f186c20d4c4e748ad93aa2b540f78a6089b3136425e851c86ab22b41aa8363139d22b64eb8357156d0e363fb886301960e34456412b859204aa40fc821089e207a414c455105122ae1e088aa91df08bc45448ed93aa0d5c55947738b521dca355c6ab11da275c1ad8ab691db0d9459e89ce91d70e241cd8aae91d329c410d8aaa912f085c5918a7882af225c1e583d1111904ae095815691cf28641c58af491c70f1444f48d995a62acc560803b1591234e54a8ad50bce2b6244bc89707922242468c30d06160da23bac22507251c56270877487270e4c57f871507560e9c580475385a20b143a946cf8d9e2c5a3cac6570c9e08a4112863e8f0f158c256477381ce0faa38cc7730e321e523b9c78705220a2c3b947878f0e1dfa465c799086e1e5a45ec3d7079a225a458c2dd0acd221e19a804c8fd3003c68147478cae193c3f447418e821d0c1e48746910b0b34443487f859a21fa42bc4e1067d1f6605883b88f931f2442b8885059a1f62239c53f042511c62388473116122ee00d8250916f138419b42478cae193c2df863e822b045412347f783061fda432c59f10c9213e1488878907f1154227883e8f9f08ac15e82128d5b036c356474187860f043a046ad8f9e335a0aac6ad02a91f4616882c50fa11f3e255824e8f931f3c3e482c9109d1f3e16882c50f9d226e33286570cc6193c44d473f8a7a0e0239cc73f0e720b4439d476180d601a40ce45e18bc222dc3b0408f8cca198c1178231011d09a6332866304d21ecc5bb48b787821d7a456c045067522a629f820e90531134414489b97ea079a438c25104fd218e0c0886290cb0a64218408b8306022a15acc3f04fd09a629f820c81db04ac2d780ed04d20ad40aa483598ba31a2411c10d053a1ca22bdc4a7095215ea3fbc19301951fd628a85888fe7060417e47ed83ce07ea3f4c5bf0c7915d626c851a86e7136428c42f78aea0dca14cc3110b5212b20eac2991962075417b47bd8b3a171a089c445022610fa3d9c071041d1eae23c8c528f3f020c3de45e1879a1782089c11307d51e06234846302762fba355ca210d55023e047819c8eeb0cc42bd4749883633ba119cc1d173e08ca397c865078e1df238cc781050e1dd2389c06f01411c2e58a827e8e07236422788d28dff012c0f146fb807a1bba37ac7ab07821e92379c3c711351b2636785f08d57279c59e89e0811f06340478232856b1b2435540c38162032a047c2b500ea31da045c1930185000e047800301151bbe0138057174a1b62374c181031a030a373c25f18511b062ca86b981a20902358cd4506311abe01a81c08d43002c04641d996160762123c4ab048d1a2625c872e8ce712dc69345518812154222cc4d908b10f7e1e983de860f097c183466780522da217fc0b7166109f633f82fe822b045413e465f83de330a32cc10d1aa1194618187128c130c0c38145eb8842338a23fc47f10e1116e25a845a8bc7133c5e245e1878e208a2c2c35b08160c6a2a8c4bb06b60c6a298c45d0705149663b820a89df00d40b7810489a7035c082449b8bb632ea24cc4d909b619a2245c4c303f50d2e0d58bcc86870d0c1ab834b15f90d0e4f2834313c1120e0c5818302e9117e29e838488b314d425e84ac887701140ce443787920f4c1e1879e87db0f4c1e883c90f4909f60ed827c87bf0f341eb88a4876327540608a04875f168c128438d890602c40ce4345889e0d12134c23d04d10dde2a2807908f20e0a1bacbbb03f233dc2c441b585ba06d21b9c57109590dc603b845f07050d4632786570c790d3633a85fe868b19b458b43398de60f7a196c59d07d90ca6266832886571334018832983e6071a183c0d10b2a2cb467f430585b219020cbc0db0209062606983f701e500360cb8189189200320e7c1f3177d064634886a0825b03a400640a587de16c201dc3f9071a3522019c4c700650036483800d19ee00ec006816d08fe11f401d8437001a257c33186510cbe120c21385ff014a161409689a713421794665412d80760034052842512be04b40e7819106aa25f20c8c651014a109c32c848109060c12052c42702da00c432c8651032218fc1128bc5014a127400b8baa839f197c21386510bfe257c33186590902120c2c281cf060b0cdc24e8bc50c7d073e4c88993131a15fc2f288be825b197c01d84270ca217fc212800d02da11b44af8663065206440e78305087610d44d789ad0b0a04b42bf85e3117d04b64d688ed12be198c328847f090616142bf87e3115622ec09683af0d5d0c1633186510902120c45485850659073e1a6834513050646212836a801b003447f407b837212c4687403b801a1964328803b0c7a190c2668bc511fd00ee0068cf711fd00360068d5500f6244c03d8459001a257c32c8651032218f448c8d6f120614b40dc837309620c3c01d81cf082e0c1c488830906e207a45df41cf87de120423f890b08620c0c3898b910db60dd4484403b9ade240c2588d6b121600ac01d83390812) (ReplayFast.packedGroup 6 0x1cde0b6873580de3192343c02d0d0d1cce1eb83cb0ed91ade01680d30d0f1a1c18d46998326061468e4691804e1a2233ec40907ea2c122d7c40508060fc4583423f847e2cea2cbc4bb063512ae33d8d068947195c32042e58b5e0a441724343804e3452187c61305ae301a13cc6550c81005613c8014861b294452683f716090ab61f88a4884f309e44688a270e8109e653588d104f211343a283d70e6a0c3418783c50fb21d0a13cc279055a1d3206ac59701a90c460d58bff02e50c2e1538124855b0f043a54279861a0c3c13c87d90e6d09e61eb8a270e9d09062e8827881ab035415682410d6e2ea2029c6990d22014a180c67d05f50b3e0fa81e4803b10c431c842c802b2344255801d09460c041858015061a0c3c18889d515662b241a18abd158200fc01387330fe607a4167873d03921cec1278a8501aa08f4684821516aa1a045d4806514ea088450242cf93aa0c2c18683430fe607a45598027157a0c4456482cf09760ff468f42cf91a20c2c1868343094600540e489d50fe607a45598027157a00741878ad9162e346415882cf0d2a1ce408286e5154a0fbc2138317044e1dd258bcb2b0fe52c26559838f15812c0632a864b0c052bfe3008afd8caa18fa513c30d061e289a57ac27303c91fce2518015038d0b5633c82d50fe62fc2579c67918c12b9e58c8b0907fa2c7a535c30d062234da513c56d076d28966b68b1501c62d7a2d2c5a507c928861508c46943f06ac6684a1d873a1e5a50cc58b0b1a137460b45358a6a14dc33449b787320e8450f42fd936e0bf2509c56f136127ae3d384530f41279e30f8625086518c631586310865279648a82a893c319d4303477d8b7a17042564133879a1df2091c1ab0266048a4e2c20f0416150c15e49bd9aca18124dbc185047126d60168318936702c405583808d6312d426a86b0936319dc2c648438c9a19742c641ff855a34b40ff428d851a210a4d7c10d0aa507462ca825903a103c661c80f0912f0b0c44b89f483370d740cd845a935b2b94506821b14f5268e0d98c468f3f00f40f580588ed71e7c3b544198832268a283c507124126a64a28c0506fd269e25384a10a31269620f83e0934716744d0c45d07d5267601c8320923f174448f499b85460be2152c67d0549266621183e080bb0bb40c3818f05d6089c02e82e2932f129c250851e890308f457342db890232320d7c1af05b5265621985310861264e2c980d319f52646211898f89960c9a4c6c2dd05f10dd61ba80c68cc7195c331864f09322e4a4c5cabb073a28324c4c5390705261e281850f095921ee1cd887a930b12e425a84bb1641260e1d1839b143d1296252849f0a35260626084dd06ce147a4bfcc130b0d0236014814d011925f626a84f290f70e741cc8a2a8e0b14b42aa423f90f627b40a889fa83a3135413681ed09ea1c1436280cd03a2002411f497b806a2e8a4b5c03912d506e60dc80630d011b6665786d892f310d467649778b9e10fa2bbc2f10aee19a24b8c1ad013605e209fc13f12e10b6e16d8c8a854b0a9417d49758b3a2f3a4b9c037064d25c609d801e8c2b185430c84ac864b00dc192437386e6146426e83bc92df02c4064496d8062071a4b5c4cf064525a6034806f0dd525962e78bce92bf17b41b284f892b3088c66640578046015a22bc03d08ad255601c8b4c91972d6c2618c87113f07e4092454f896e153a3ccc8cb0f320f1c44f49518b7a170417b494f85de174433449498ab631ba4a2c0791a7d24f628384fb095924ee0098d2e92732cbc0f3479f810a1e7a49bc5d7088924d615b8c9c9263129424f851e925f168c12644478ba619a42d28446816702cc11b492d882e315a495c21f125307e45ad49278b36166433446cf83ee3052172c1a50cde1b3c17242c18c260b02492c4bd0a31248e2b08588924317342e584ac8f0f15743c341198bb6046248fc2a10e55246e2888d528e4b140448d466d8b860d321a2c66d05221c941a2491b8a1a2e5a0bac6750c79017631d817480b716f41a6400180ba000402d48f789760ba42ca8d4689af0ea426b48b795b22b7c2018aba866f0cdc45b88f589ca19a2416c0c114190cb65e58174826703fc07c82f1183606740998c7a85eb10cc196842c859f0a745a242cb834a0bd2163c2cb058e20b4162882e858f0b3c163884c859720c4165885488c3118447b88f49017202c55a8adf082a2902364c6c905c9246655a8acb07fe290248bc47b0c89245616e8c7c9227195c32585868e1713f42848b968233046424d86f90dfe1c2a488c64b0caa17fa486c6570c96162a45cc50709f62e5a457c10d04fd13fe27f850b172d03de33d858c81e303dc00280f090f7053c0a98a3690530c344864585804a1612339c0290ce5154601385508f5718443d546ff89d21bfa407c2d9199114f629e88af089222e2144c80f051220a444c428985120a5443d4829851a21b240fc829103d13662c084d8921f0e8c1c48a12921b138425643c987920e6c1d183891439235e46b839b0746284246bcaf3073a2862244c48906310ece1d988d6916b234c2f485ed15c522be229853d916a113c457446191ea10242058a4687a314f41be43c987920e2c1ce8b008793288c1c38a2687870f441e483c31189050e03b84610285242e25d802d082a30b42dd480b9016291c2078a389017)) (q (ReplayFast.packedGroup 6 0x72c0ef81b110c6019a57bc92117ea187c334491b8a22210c48d4a9f851e0a543bf4a158c2219a24eec6570c8524de4ee836315ed047e08f8091011500360ef800c8093012409048739716305a020ca71153a296454f8041154120f600d8d42825719bc095481b903621cc41e4447888e24dc256490f87320e7450a43e387c62d7a376c2ed03390a36142828c8a671df431f40498092043c19f43ad83de2dd21c3c1c30382127458c40af97fe22d2033c0af187d01061c3853300ce0eb4376804090e7073443948e7921e239a645c1c3099a17fa63dca9d06b6273221dc1c30382127c0088380851b10ec3bf8295051927d61ae89d891d32aa44e681ef14b1225e44b88e913e931de26d85dc98e7251c479835d12b931be33b863e98db085c53b4c5d941208745704c538a62292a557caaf073a0e1c5004a7394e627f410d8ab8989312d42588ab8987327dc1d18a8a985b176413d427d836609f2614c5d918cd2d866608b609843122c5e24c1d971a049260dcc87024930563fb8120982712645c94c01982a334a5ffc02f02492ff62618c8697f3130c5e24bf78cba193c30149a989ba24da1a9c9a906c20d4c4f142b78caa0ada5fac9210bfd08362a1820c856f151c2ec420d856e08325f6c6770b0d082e105820d0022127c0e44bdd924e171c24e85dc8deb18a437a4ba98382070c0078ba88baf00340f242db85b6175c2564bcd8952084244ac3c711292f0e0c98185024d1bd631986688bb317642ea84ac88d304fc23445fb97360f3437a45f58bea17ec3344bb7971234da435c86b050e224a5dac4ff0c851f7e0c3819901950e360658199071903d66a380f488e311c43ef4757810e02143ab41d18bce12cc0e84bad83f20dba5d5c6770e1618fa5d4c49d03c92bd62738af4974b35940924b979aae04925c8c1f516b52c8e33a863e8c97195432586008b0b102c2c286870dca00245914b3d8aa2179459e86dc849309242564b8b92421db25c2c67905f92de631589268e5b1794204872d0aa12dde49384ac96eb00f426a8d2296df1d840504b6b9aa61814262892096d3036c00f4b5d8cea1d3c31e4b5582121a8a34fc13f08cd0ce6326865d0b1506260698189086a0ce434f41418282344a34bcd1703721a5a2d1c5a3049d15062a08384969b1854234413d827a2d1609c801e8b97180c2e5824e967b1a1427b4aaf93fa0e2c55748eb91d62b141c38ab88c0f0bbc086819c8ae70a842e8867519b2278430185010a1a145c3be876d0ae6181a057c1b1015e067259dc2b31629011e3f9809e8087011c021819c81cf039c2d48d38910712cc44142e9882a0ba45db8596900f134c0ac819c900b01d40ce443b850a20143bf828b100d04b6096843a824704b4091492f825a24ba29ac12d0a69287e0968a1e802b04b400a4577825a15da223c12d088d0ebe09683ae8ec304b43b04927825a249a19bc12d066d24e60968938929f04b44a744d3825a134a24cc12d0931168e09685a281c304b407046fd825a1bf2323c12d0c8d1db6096876c8bf304b42fc4b31825a2daa2c7c12d0b1d035e09680d68cd304b4334419d825a0672597c2e1026e11e464d48e583563002463c9210c0521d6096843b06750016005800501111eb63d688c7078e1e9a41fc44f107e073443a444d889a2392391c0c1073a1c8a596c36909ba146a592c4a10a351b9e25d86e696471a5447a4b2184422eea58fc4a70b8d26ae0fc8bbe83ef07dc6a7412d9ac604b44d54b19801e078a26bc21b09ad2c5e26181f502510b3e26f82ce9617137419f4b0789be1472096c71702592c161b280590323064407740f1805a03c22dcc5b91583125c5d748f784be23da18ec4b5005a0c7222bc45708b52af625484a10ac9181e15085d1123e181c26f81e3024a2d1458849e98cee2c9238bc4c313d107fe2ca84b70a5a16e438b8b55019a07fa535c0b501721f62526c1f917690f6e20f83da862b17941ac83150e5b1b8436e87010d0a1cb2524c3ab1571289e08481208877012421d407980f21514107400d97ea137c00640978172007a048c091012e04224f4c1f9025126a64f483571619013626f84dd009a007a062c0f9018913e6170817a89ef13e424684f691eb009402c412389c223d200ac01502451df600a877c8f0f00543c349a3802a32e2283c0150a0d261e00a89868c2b005430a497f802a25fa09fc015027d13fe00a84fe8e4b005439248b9802a22e2490c0151241254600a8c72929300544a8470b802a1c2a49ec0151279234600a8948916b00546524243802a090a17bc01505ed116600a8458840700541014887802a32d2432c01519ad076600a81d88fe7005463d47d9802a33123ccc01516151dd600a8c128e4f00543934647802a191a3b6c015175905f600a817c8e9f00545cb4111802a0442084c0150211045e00a8116803f005400f44ad802a12b2059c55713520f44059473b8cf61cea3a5c02b062d19f6250874a8cc7101433e405d99ee017221bc6650cc509a621b8798811f023c134429b8536268a02dc5cb00b51d3600a8c1a81db0a1c076474b894e21923a2c281116909a629f8268822b175408a47438172221a119cc0504651d0655183f915391206162828309011cf616082e28e7714445ba40c5802a06c407f8c7b19ae02440624739802a031c61880ad18d9) (q (ReplayFast.packedGroup 6 0x6413743578ab616bc331840f06ad198e2d788cd161d180e4b286f905510b6e08784430c9a0b6a2adcae70cc62c4c1f98b1c88cb04dc23242db8caa197416d40e581ca050a091c5bf0c3e048c3c340df81be093a1abc3fb160504ce09984468517262423e8bd682670f2c099428982c22dba143c28905160a1c394835685170a1c4c18289850e19ec27d8289051616042ad88d10a0e180c67289268abf1854235451382de30321abcb09051730041434289850e144c4f9428785121dac1ab81fb024a03fc41f855f038d0a0e143828b05220a0c43e45bb804e00f468a4287851621bc143889c89e7069c3aa428d807a13542794289851220fc13e835703f60a343b5428985120d5c2be812503f62a5454b89cb15221c8c6218a9a85131dac1ab81fb04fa211c2dd890911ba0a24146c55b0abe228c146476b86ae1daa144c1fb04fa3374481872b07520a22423c08b194e20fe1ab8b0881ab2a345638a7b15a2095406a45d59a522c9a145c77f10aa0a2c42343758e9e18fa1abc8a7119617541ba851504fa20fc1ab4875825a067443a80b5003d0d5e0458356953f27ec06089cc86eb09f4453851506ea30fc2ea883f91da20fa1bacc3f042a08a41108374914f2d6c2b08a9e8bab1cac2ea84db11a20ce2451c5d90e552266146894085cb22344508797114e228c1728858909f027404a8b54907f213c41f4845913214cc429480580e2201241fc77f108a0a2c428483381b60eba3abc75710651dae0fd89f28eaf1d5c3b5435797aa0d5c41f879686eb0dd41ab8a9113962a6453780270a5a1a2261fc4c3177130be3ba858a920f17344834c018a262a7a5ffc00f17452e6e5228a31043627b21abca9106ae272a584c1fb153d254632a895089e72fac2794a9f91be162250bc5bf0b8a12b23dac761013d1ebe3da87ae91bf2e9c09248dd939e07ac52d482196122b5a15acb9b056920560188ba09013285c40a88090522208246dc3c711b6114c22488de8f6b114c22487b491b723741e3844f11b520a6414860492eb234c414c6f102490e2e08782db071619744ba8828937b00dc2694983937a04923b2c7651305285e54f8893052621424f9c6af024927c624c84ac920f173c19e45bb8b76241c0f881eb13e526ee33481230bb9206655c8a9d043a27f202ac02700a9150e29f85430bf116ee50b89bb03de27c22dac6ff06d1154e2dd84910b69110637c8819087e1104273855294a3137428e430d8b462e2406d842e855b294418684070559223e1ee888e97370f341e0878e89c330042708af6949315745ff41838316060a50ac90512ce0ba449f4a0191a61dfa15bc65d056d268651b8aad04be29fa055c0ab15ae086453a45ff8ba217fa4cac531095226824c9ca4315c6097c54446ed886210cc4ca845d1ae5038e5a3859f01bf038c06f86ed0499238e51a8a9b04be29f243dc87b13fa292455a44d789ae29ba300c6750c0115d65fb85748af719e450a45418af6249a22fc54108be253a462c993005a00ac4f647a597361e941e388c48ecb0f341e5876490c30f0c471472f97361cba223c86107ae1de21c5cc4d088d0e261c4838b14150e261d1838914012b164698cc687170e2c56248c1829a2302463c675118d300602d878697ff158c57b4b8b8e7e0e041bf86190be92dae23c817a8aaf333c2ab48378e6620da183c30714fd2cf61de8b258cba195c2d582f696372a9410e8a04961b129c59248cd87f22c6a45bc7a107ae2332202c8b7080a2acc2078ad295ef19d457b44058812101455a48d38e8a234c54b85e515352bc617b83bc94231e6411c499393fa00a451c4983904a0f5c3af495f8bb22542491c6ff09d208ca47bcaa515b2099c51f487195762b1c1c88a0c8307060c0b9458586b61612396c35d0e591c8e1ac8b3c8ae70bbc2b946b786ae1c8a1a7c34f1a31112e086887083ff09740ff42e588960b921ffc3ff0d6d0ba601682e89183105447b44d78056135a33ec4a90cf922ee01a892280db0884036405d9ab2017244ac45d082e127c1c1801b09420faa43cc2b30942087c24f88bb042100360e5800c8db3009c36c44018802264a076c2cd01d921ae0f8895e868b06a41a2432d83560cb215ac8950f1909264c18b0d073a28a209cc139049109ee46083c70f4102ae56b8a8515b207fc53a408b811621e460c80ab0ac2162405585610362022c086887910d60ad450884fd04f50ad624e80ab0ac206c4045810d04f7325c43c886b01160ce415a4111822209ea508cc010a3d248e49984a1038d21e604581b1021a21e4055490f921e30bc505490f87460e7455c4885802e078a43cc73901b60482436c2d7162a0072435c8230115213e4358283109d14ce148828710d90dd654c839b152102be487853307422842045c0ab0116024c1ba81b1015d092612482be9083258c1d488fc8e53156c5b5408b81160dd4394483f95220e744fc4533921e2bc222ac9db06b62aea226c8850efd0dd61ba81f9124602aa124c20704920af208bc11708850dd605581b5089a0dd41548451917217f4603444d97b6031a1bac0ab0ac206d433b858712260aa42b4856b0a650bd622a883e839b21040e6887880eb01d410940e1885a038417a40c58a7a114422a844c81570dd461880c7015602b463587d9018a34c216dc2db0cd12dd6490866c80cf) (ReplayFast.packedGroup 6 0xb6c152856100b61bc41f081f919c2048a16dc56100b62454152862b0aba13144f282ef05b6120429185c7064e0fc42538b188a031df4490850113c1079e00681e689030a94091c12306d902be0578bd50ef21e143c684810f1104e600d813904251ece27e84e906d511d61f08bac854b0a942b084748f530ae46998b4487830f041e687a88c8f06ac51340fd81fa191a2b1c0f90c8d0a962b18561054a05722b1c55d0ac6231a3d2cb0b06d11e6e0b685d48f0f0f1c22788c28bcf16fc30f862b0ea911de5888c6711350f8e0f685e687870f0c23b41ff843207fa09dc13b07c515ee175857a8a7f14fc3c344d989b221ca3c9c64d17b9019e4d7806683130fdc0c4478f805e201a09bc13709422fca18ac4b308120c52399c733106d11d623a895508ea232c1b7478784621eca3b7c29d188d1cce39983cd0edd1e064998811021a287a3b5c1831865179e2f388828c8f072c0ef86468cdb11ec3cd447588ea19b44c6447582ba11d46af81248eb72cb41b744758eb61dac663446f88ea11bc3fc476b844606fc595815d05de234c5e081f50cb23044451864d0cba3204419475b82ba04945e0822302661d6c38a867d826619f438c475b97ca32f233eccc7052222f2130c2610cf91d4e09481248e5300d42694715951e2a6c12e8a7c84c31c54523826115591c561318265146d19f65478a9b04ce28d2336c91502b910fe38a843e8c63027c03580690b1d0f9e1f38936898f131c5c681568bb3066433286ea87cf0d7c1b089de82bb016c0ae855d0cea131c5df81f917e90f6e0f78a2e82bb057413ccbbf00b50576113805b04f207e4114822307c2055c5e58be5198e04cc0ae85fb11ed0f3e1dd86ff079d0ec662f823684f309e46af4333969e282209bc3e7026e0ec20a9c153141109e638b8278861b29ac1de42bb83ae221a13cc22700b60f6c01b84c7064e0c8c6bd84a301f60a7408d81f304f23494186824b149e007c3a1837084f3131c2ec827906660dc213cc2790575176625185d88bf72aa42f28aac8bb309e427582ba87e30fc415445d3802616ae69c84a704dd157e176824a827f04fc2af43c5956e290c57186e7151106761e28792824718ac091405b80b623c42d5805b068213740ce89248b570d5402d419d80b60d04153819c88970fcc56842db8c3e304a02dc9150452031c2d582db05c2016c38b822916d605ec0ab863508c22e840088989155e22da1f6cc59001e2e8216dc2db05ae016c38b822317962f9216dc3ed00b616ac2258717044e2e8400985730bfa177c125815d05b5112e25e8b7b171e2c3415484db0896004c0e345ab83f2016a1f6c3ed07962cca02dc91500b50f961f28a4a8a7b00440e344f9813a289a0bcccad08b501d60bc8be300e913ce156891915920fe4559405b8446016a270c8cf089e232223bc861079622aa231c095013a06ac3f98a26888b212442882c90f85016e114805a87e317643bb43cf87720edc05c84e287632fcc1f384a716990b9649182e4873307cc5ce43718bf61e92172c727094e08ca16dc9a1155a28dc4858a9c8347068c27942bb8f0e1d3c2d5415d8f920f2c3a9415788f613e20a1cc4507420e644fe4119831a06140b940e587e22ac2039c74d046d016e02d82e5054e01cc62f8c6919c215742b1836f079e0464230853d0c3e18ac1c5407385ca0a9c02d81bd044e047408d80c70aba158c1b781190a7a01cc06e8105165e2f1c2f584a70ba61114072815d10ea251c3e588fc81cb05e42028b43155e2282039cbcf0cc20b6a02dc2e503e607a402d822700e620d42b1855d16ea2f2c64c8ce113ce18c41f7836f023203940a18635071608fc3f2844f0fc1050e218898b1712055c39487e511260b444d040b590ca31a2039c2e50ac604040f983ef03d2089c03985bf0c6a18ac210836f01ca2abc231876b024629ac578407385ca016c2ae810103e60fbc0f4822706de0394557807308ee0dc44c48c8f016a118c2c740738856128c5c482bb00e503963ee888d10b20b441d8407382022abc07284630b1e050c0398d4288c7251c1e8c39d11f90ec652c89cd0c3a2a72172c05b05ca158c094855d038e0aa4009867517ea33845e586350c3e17d41c58d2116be0dbc4a483d1155e1e02172c56300b615745ba82a882af17945218ab714122a244608aa880b70a7402d41198762281450e8ab280b715742b185d905de04a408c866d069a016c2708af7038e18d430f894906d6126c00884f90eb61e041c08463051504662b18129044e0a040868bcb02422f940d8867d0f1e04641b7853d05ca26dc0ab467d8ac604a408681210362089c5e58be5038e003c009855d0bb20bbc31889e70cd21e3c27187770cfa112a3c7cc0506de09a21e2c3c507ae1e3a3e5c39d07d910b65a48b890859025e05a8096859b214c3ea82cd11011e6e08084f88f2f0b143e543ed87da2cdc452479187961f223a9c4470f920f5c3a9878c8287040406e8a6b0b1e050c375478b815a1f62251c64f094509e632682788f0321841ef89490f2e2e645244777915e0aa23b5c8ff191d1d6e1f28bef107a1e023aac00d0f0d1ca642e83d70eed1c8e0b281208cc7165c25d8c2a833b12f4528416582ca05740ce45af8f221d6c164878a879f22cc45083cf0f35055e1ee81568b4b32f440885a711c1156e30885a4881f))))) (q (q (q (ReplayFast.packedGroup 6 0x1d427e818303f21a8a03ac2e10a1608ac0d7807500e2030c05c87f28187031c1b8407585c2142c026864504560ddc5a981af0dd603241b8404d8a420b840618b3f0a1614ec27e822b009a145c0fa8239035a328c03a41ad8a4219b2061c2e109fa142c290822b08f225140de899109fa013428b84bf08f6171c2cf880f0c5a148417085050e9e142c0d78215028a07e4115843f035a31e40618b990a8110fe28b84bf0b8e1664651859d07923394334843f0a8715e41b8443f8682084c02f843f0c8e150c4f54647940a2b5c55984b90729150e1eb87028a4313f404a809d035607e445a404d897e142c27e82e1009a19d428185fd0e9e190c3a0804d0a160b8427e85210bfa08ac6728542809b06bc026866d0e4d01360d7804d08f61c9a026c1af012a027425f851905c206ac3238bfb009a05da323c1010e4d14862de89868a17010428540338066315a285c1af015f0b8405744fd835e0b8427e809b0a1602be0578b348a1713f404a809d177e06bc28584bf0c8e058429085c302121de2323c4fd013a142c04a86470bfa2d52323c1af177e142c25f85218eb61482285c2e109fa0274322816d012a191a27fc64d15f913f61708ba70ed5131e3168621124e27c2019c033098d0fb65fd834a863f027419341af85c219dc2b0831f0e16190c23d83e109fe0b8418f870b180e142427e85150a2206bc1f684ad0b3e2e8440a800f0306142c1f88c9718b1142e61681e5050d0fb6170831f0e16301c33b85610c8611ec2888ca2863f158433b82e107da2ed4285847b063e0e321f6c4ff0ea22f641f64751902a055a1f6c751192e0fb23a8c2e1050e11444cb8cf10ac20b844868c6e87cb044c1f244ff89fe1bc409844ff8ac20b8463784ff174d04c61c68ba6809b0634098804c8e8305b44274075835601d239cc6f3099a2dda325c63d0c96183c30689868bd717ac5e3860d0c79135e54c89f909ae2a42325c64b0c7914fe49a853f0cd11c4667a87110e091b061e6882a8d5b24f4488464f87de2fbc1ab440f894212742078d388c8319dc25f861f0ab216045bc89f080772bac5768aef00762ba2024c08b009103d62ca80d101e917763df83cb079a1f0404587508b431e941b7455594460d6c4df424b8496093400d8bcc872b00ac1ca8c848a77193c4ee44d385ba2e1204fc041013d11d63348271125d10f628a8bd9071b07e40fa828686430424108820f0e9a287a183c25f0d8106c611181b118a906d61118c888363088c264853b03f2284a0d0c56100b504ae47c8ab8824f0c1c556411f9576276c1ae8ae281db27d455c40cb806e02c205aca0d07522aea058c4c1064502b62bf83ac812712dc2588ae280cf10f427285a10bb9010604980ad0082031c05880670cb6194c05a80f919de1902058c041015a019c0b58b9881332c3467840938082031c04d8d68812307cc5dd4067808202d40d8806701fe03e406380910125019e0338041016a06c4056811b01fe03e4063809390ca1e3a033c0410362047a020c7df01da010403384c1016a06c4065897318bd019e0d88067016a06c40458127018e024c04c8a2709a602c41e14127836a049c1b480410362032c62d8c630e72317c58580dd0c05049e0fc8041808203b606380b51a6202b60d88c14808306c402080678fee049a020c0ed0256031c04c80b506420d5404981b10196317c0568b6910c608941108129093a127c1c68067136606d42aa8040825703b41b7836d016a06c40658c5b18c6317c4b9849d067e1d0439c40ed816a06c4045882318ea0a8c15380c70196218c0568c5f0d5a041406e84750642016c1aa807d044a08842aa87a902562ce445987e3112221dc44488bf034203b23c2c71719c11de609385fd0de62e4a3aac6210bf115565f88445888a155416887968e8303740da86028e4f269c67842f5807a0bd2145c47d051621ea1edca4307b6270238fc52d024104ae3bf885b10a21f0c22288490e8204aa38cc70d0e090c9626583248de7127458f447188e2223a2f3c94718e628522dacc49130a2ada2aac87f0fa5048625b85550e3e0b9a05ac0b503621fdc61887df02421d843c5456998f62a9217ac055004e24720e6c2f5039902d605a88348967193432a8c93084e18fa237c4bb16e5040e2598d40816b03ec08180b4876711bc1d944ab95722b9454582e914890126024871706dd0a6638589128093111c25587f50cee10c42c4858b170613f428485690b6a0a641f884470cfe16245b284fd036601241b445a383de2b8a255c51119ba12aa24dc49b176d15de28b836e888f2eb4223455f93da283412f89f6833b06741eb86f28abb157c2d1453394d228bc12f8a548a032904543825f15bd0a26051802f051112063ed844f0fad111e1198c5485b7356c63e42a583de297a13cc9b903de27ba119c227015d00560c980148287113c3d141238ade138a057c0af054a13140a1855d0c3e18ac09185c707c205f42ce8bcf094e088c1198368828713142f385bf04461c9a091c77d124215da057c55d054a13140918501054a048c16d8279090224542b08635098a088c11483e10b8e167c5e48143015e111c38c88450a662a7c162888a8903157450b85e70a0a07ea16dc62b0c3e15742628c291146167c3aa427982460a94621812482471584152805b0de2048c18582788247) (ReplayFast.packedGroup 6 0x28f45c480e704d628bc1b089c085f312b43a785350c850b6e29680230d110b461d18a088597225420b83270022004c4ca42c981a2165435242c788f611e43b942bf80821fa215cc35b07fd0ad6020802e855f00cc4aa42898cba0a220ccc19905a1059e0138166852f197415a41a9862623aa0d1c1a90082068a05ec0bd11b50a26330879282eb1df40ba42858b8605d213ec3e50b19098e402820e83ff0a9c30241dd8436294a0d6cbe911e9064e0c9858904fa245449441a5806e107c61d419398fe31c46ad418b92e604920aec04102b901fe03f86808303060433c82db05460bea0c0c2dd0cf2318462a41618182275a014c02906321b943538161072905b6014808d029a058600580ee82b307bc1a14155898606b209fc35d096a1bbc00386d8822b010422340fd871a1622050c677032a02842c6808b01cb15b413440a1814206541b740a18ac2255204dc01100de04fa01dc99f120900be0368045014601146b2816b02da05840ac8c8709422ff45dd895506ea00bc144893b0142064c037810102361e04303810f17de1814235864f08ca266c16382830075025653f8aad04b22a3a022c047044a266c022406b81fa0394559404588860254023806b0e2e06fc1ba811b023a1e3c08a8463063e01141b5809a822b02542ea40d594b2273401e80d4812b01ac1ba82f880d70254017806b08cd03f61fc8403159101ae0358429084e08841148225042a03f45558a71154e27342b48a9d0a5a0e9434840fd84422f0466a809508860b22055c35b015503564e68aab153a15a4055c4b9068502560178161012a22d2035c229044a12f401782250442011c055806b01aa2ab45478a7f04b229c40df844300fa03a407e810501ba2a8c08a83fd07f62ec46118aa6822b21343bd885510d21f1c1578671059606940aa40fd844a2ab41148aab096e011c0f483ef155a16545478259154a17a43bf85b70c0a1c7458b868d052e2962035c0ab008e06fc1108225005e062c03580fd01560604035c0db044a2ab402381bf03d200bc65e8b1504a2129c2548115012a01ac13188a3139a2a940fa85fb155218141d98aa718461cb454e418b81b600bc0ee40ab808e0884112802f0156036c0c581dd832e02542d28285057d062e0558047037e08841148225005e12cc48b86450e6a1fa461183e919b22f3c09e8cbd039a1cac41081f511a61dfc3e8844d090103f60ac80950b4a03f4640895e8303011c0df8221044a0dd401781dd0302062c3da40d597820ae2055c2250452088402381bf03fe085424383ef04aa12cc48b86450e6a0fa466c80ab19ce035225ec16d0c89121e11482250f3619120ffca9b0c8a308c1f481fe88d7091415c44679a520412131c61508d61cdc23341ff94de2a6453e8a9115260ff40ff404784c6046c0178375023a1d842218717177e121c02383750f1e01141b58b34890f0dd413182f9823a00bc08d81010f69098e110826311763354131802f01b6089411088bb12da12841278285021a0dd40c087b4850b00bc04a88e10ac62542131c02f1742310c302828484ab1c5412a826315190a16110822518862efc1aa88d305f21dfc38a828510122dc4608892306d5110e1148589036200bc5d0443f850e2efc0d881fa857f045412841dd857e077430b8810885f324c29d876c88570dd4017863087db010405143e981ba1d221bac04107d20dd432d865302da34121f4c3e90cca31944b4837087d3199432983e919ee161a1f4c6650ca60f960ca858a86eb310c1ba81f919c90dd61f2804106e90f961a0832518e50dd66b28c4303d208a40ef895d11e6258c01e84b10de2251c1a1838f074a253439b895685db077c17682ef05d624fc4a1826d0f722032192c42906490d860f786b30cbd09161768181031a04d439441dd8572186c12284ad03ba228a1a4c02b090d0cf624d83e885cb2efc266821f05ca0daa19dc33b0822102c569433b947e100c5204133808204ca178ca811472097c55d42d180e214fa166cb490b950b263c881cc827b04f45f242c58b8611ec21742b58c9a09c42ae42958cde0a5436441cd859a07343e682c50f89073616482d1109507162158b8d085d06560d88195011608cc0e28a4d088d07160458195046627ca0d7c7ad056a0a542f041958ac225ac0ca84bd038a06bc320862709b2184432a860d0c4a1374601897b174623c4219817b00220f9414588a0838b06542c18535126217dc4f941af8b0612f459884990a0e147a0cac561032a14440d882ef05d60aa417582ef113106560d88953032a19842c0808b039a13ec1a4833d088607142ec81af0a72077c17782f1090a255c496894716da0f4440d41c5897a071419d433d97fe0cf21a4c199077a09a20e6c1b10b06254c0ef819505de0bc42c08c17143226a44a5881f069207320d8c51512d60e320d7c36111e506b60fa8b0682fb0d9c4b5416786b61e7a0abc041046502b606080ac822f06c44ac40c983f22e82063c64d0cfe1dda061cca30b8e05f42ce811681370f0c4b78b3480670b8406180330466026c0638d7b0dd225c2063c0c3006608cc04d82e102320322061c2e10186132c063815719fa0fb418f4157818e055c1f040c78de2030e170891707c101d65a98bec809b0b84285804d0c8a01d40b3816d012a13e205cc6750a06143c1ba407585c2)) (q (ReplayFast.packedGroup 6 0x7a4266896d04f2328410a8cdf00262efc5e881fd0c121b9434e86a706ba12d40f7802914c618d431c841911d20f240b64029874e053c01441fd83fa0f6c20588ac83fb07a462181df081222b20f6c1f103d629920dbc2a5159901ee0f48bbf139e01ec4ed8c4307b606dc20589d4836f275c0f489c303da24240db819113b106de4eb81e900f6276c66f803104f2328410a8c4307b62efc4e784b50752194436f870d036e23a410f8705138d06de0f48bbf139e1944372869d0d4e0ea4650821502d901ee0f489d7177e273c2d681fd07b610541028013006209e40db89d90752194403d86df092e16442ca85930e1a27244e9825105561ad44e38b3b11d208745d741b793ae16b40fe83db040a00c413c81e9177e273c20a84b518aa356c10a822311d2271c0a68063073a0d2203dc9d70b5a07f41ed8205006209e40f489c3177e273c20a84b5060613540db83a90ca21b6c37086df019a01ec35487010e1a271c29589d1040e2f840e182ab060e272443c88e904ce0f92103c215040d08160f48bbf139e071c0e084c9042a276410289b90442271c1cd871e840b07a44e189d7038e13244ec81c1042a2efc4e78415060613541d486510db61b8436f87010e1a081403d89c7040f087c4748267076508160f481c1038e13244ec8bbf139e0ea432886df0e1a085456041fd83d2275c5df89cf03be1abc6af821517ce27640fb82790752194436f870d158207a44eb8bbf139e00ac1aa88ad0bca198a0fbc0470d5d077e4ed85a314d1076e52a89c903de2a220e8c01f040a07220e5c1f3081e071a0acc24303b6056209cc4ad0426185c09c418f83ea303a0c3c041166905ce020875682bb00ec13140758ac201d20acc207040a257a04ac255012902a616c8803102e209440082c3102607f462586d10d7602a4020875e80bb133c594403b80760f840b9865b0ca6056402e863d00761094670415982e600ec0ac894112aa1e1432d865305d607dc0ae863e82e700ec0b9842919c105ce1f0803a82b30a04672403b85de0b9c0ef8159128207b427689470396061c0c7807d18e607ec479803b08ae259c1748d0b188605cc176403b928e00ac0ac894105ce12d40ef81d107c624fc38482531a4a1b8c01d831a82b301040ac894704ea0f4417384ed00fa0dd40518d691a5605142f3427584ea06844a3884102b3077c1738947096a13b463988f3007a0562177c27511f90ba64a38d7d00ba2102173cce112ba1c5c67242cf896a32aa13ac37519c108b668b808900c208b20fbc0a100e906465df81a118a9051e1f08999039e008420e842907de2b5c5df81e912aa29144ec8ae114ce2b740a38acf007a0b0c2f180d30322053c5a54097812e0ee20e6c0c11415067e20e87bc832300945824147828e2b82063c03d01d61794063415186ca2b5a0a3c9d9148a2aac5338add15ae2b3c012803d02a203ac0698190808f010402340eb86ca23d202bc03d06ca179402b80c797d2105a05fc0410ecd008601081f9177e2ae2010c9d9017e07e45df8717004203ac0638ad706b612aa063c71703f2338405f8b5b102a2efc26185ad0bfa031c16e804d0c7218bc31183f10552304c1778ad710f612043f887eb068a1f12063c5fd03f22d6c40a8bbf098608ac06383f10eee0aa465182070a8a09d41a58aab07920732063c5fd03f21c5c6708b5b0192004440a822b028e033c0638c26828f14ec64987770ace134c16a8c8281d707dc38b81f919c2051c5ad80c9002620545df84c3059e08545728ad701d6067c1ad840b10f62aac3a586e50d4e1a740b642cf83ee008425d8a67007a1ada0fbc1f9102a282a010c147017e032400781f9102a2efc38b84df059e07dc62c826b004228a42aa8a0f08160ba40688687145a12445c986c70ade096c50d892b076100860fc8b5b0192008405f8147073a085414b8ad708161b5c37286a70d3a0b4e35080ee852f0d6c56b41478e2e2912067c4c303f217f414b40bf8e2e29140fc8bbf15ae02fc067814713c60d4c373414784be03443618b670dc2154455c40cf828e033a14bc437094a131a067c1f9102a033c555414783f22d6c40a82c31696053c572863915b902fe05f8a8b0e2e07e467080c900262d6c40a84c3028e2b940cfc2d71ad9051e1f480eb15f6053451640eb852e167c31686210cd21dd460940bf83f2205405f80cf829a282a05fcaab15162b5c4ec80c9001e004c0fc85ab12562d6c0108815177e2d2c17a81470502067c05f80831572258453c8a6705ce0c0c01e86db0372033c07580d302fe2b3c36a8b1505e60b4c42942f5881a2ae4533835b09760bd21c6c4150719105e0f78882880707e45d943ff87520f921fdc40d004a0b221fcc35d03de1ac21f4c3e902a2053451543e99436053c57c43e5843a0ece25b85b8875b1794532438d8b2a0e3207bc19501ed0e36237859686c32b8c2ca8a88863f314c4054319807a07bc013835d075a153437743138eb6130c1b742fb96b6322a177c2ef0bb61bf2073ca3f099e28e4073871b0dc615444e040e786260bec18984cf147228fc20484af0bca16b41ac85530b62098424a859301cd0c4e2678a39147e1024519859502050bee43c8a31099e28e451f8409095e132452285e5093e16c42c98a3d162a0aac35a89ed17b607a418a83a5071e29045b68a3a81cf) (ReplayFast.packedGroup 6 0x4d63008a00822303945dc831081fb010c059847b087a1624059847b008610f41f080e50cee11e400a863b0c4a13242ac8cf716ae060c007801103f6079c4c48c2d01fa0984557885e816702cc07281248167005407280431aae191460682d9190e12844998c67190e12740b1815b03fa122a03dcb690221005600a81ab00f6010c17081bd0946219c03e401580f60394021819906a202cc00a82348167010c072807b026a0664059864517c21eac09281ab02d6056c08080f901fe1d340fb813712aa21ec20288c9119e113c46c4135835601ec09a8c9505b208240af817705fe1fca0cccd5700f6039467b88e4802b08dc0eb801482bf184c18240b38cea192a03dc0b30cee01ea059c0b3077604be0208370816711e41bb8c05016503f6163880a81cb04bc33b82af008607e402080fd0b1a111c072412f855e061c5d680428153144c27f4043860e1abc1838b5b05be010c33a82ba808704bc1a282d9060e01041a4895518aa07040e180110026127c250821104a22d8c021847908f60e0c1f583c91496217c3d080c10abd010e18381c100260d1416c81c309420944008849f042212740078c550692010c020848306a230342c3827f03ba30141b84043860e31540218657068a01041a8816902be08b4002876516ca1782021c345060e0b7c11d8c55008618a40f28199046a2eec002895510f602a20ccc655041a066411c41e5860e2ea2021c307068a0b6416f823b18aa18f40c8816902e211e40af823d09ce010c0f2423d800a25540e081c30022127c1c18211079208d4054423b98aa161a097c34505b20c1c16f834b047619d40978bdb0382070c5ad800f093a08f43ff80050bfe079211ecb5b0cea177c14787fd0bfe2d6c4c98c5512aa2ea43fd8533047a135454089c91872066a147c1c3093a07040078b5b0cea0a3c00288e303ca09cc17d412f868a0b6458a82eb068a0b6458a823b060e0b7c09782c5106104be183834505860b6458a823b18961b4436682c5025d0bae1758a4a84770b7c15d412f85b220bc161823b162a04bc23f883a86970c1c02086c10ed10d261838bba868b0c1c5dd876a860f0b840268075006609a6020836f1669046608c818304d108ce020823316690b1e1638a4a853f06cc61b4245832a116412284db0c56187c0c8424588b212fc4928307095905666c28b49099a310c6b28035048a148c14f815919a90cde192812486430d6425a831a860f14dc0e942f981ba13ba17ac4bb0b2e2df436e84950e0d0bce01584b91a69033631780cc85df317c1de407181fe03e44078c950f0201c419042ed92262e02175c3ef07c10ba608d82ab04550b9e0d58c09144d0aee61a8c32845b010c116403b992613ac01d82f8819f00ec06742b9807610ba155c03b10090a9601d873884fb00ec3204279807611d213ac03b137909a601d872284c700ec3aa41658076059212ec03b0715095601d89ba84a700ec5c540e180760382121c03b0de908b601d85d6844700ec2fa40438076010a096c03b0259081e01d83ae840b00ec19b41fd807624e20fbc03b0d9507b601d849883bf00ec37e41dd80761cc20edc03b0ed9074e01d85f8836f00ec2c740d78076035a0c8c03b0cd105fe01f83428277006c65185c702760e120a5c03b100a084a0a4c0110a5d04866c28124820f247c5c882a10ba22782078c25b04ba291a073c3c3011609a2066c03b0c46304a03ec2bb134501ee6208195170501b62b6827c80c319dc5b2405180a2290a02ac58906e101460738a46808f0104036400983260aa2002c1e900f62efc5e88009000a282467b8b2100622eec5708a7719be085429681df008e0f6c1cd8120800b002403d81e903da2424002819115c1001602888e900f60024532803d12b607a45df8bd103fa009c25c821d0ca20ea436d86e50dc21b7c36286a70d3a1c04386816d07b604a462184a103be0ffc5d7848f04ba124c24b85270a522a242d888110cd609ac0e980c10d3a000c002822d011205240a586bf0d7a01840bf86490b92041a028c07d001201ec0f48bbf17a207f46ad8ae10ca21b6c066805501e229dc5a8805081e307a40e080110386127c35783db1942002443c821103b60d844c982ab0d71014632886e50d3a0ea40138d1700a20b6a02ac6510dbe1c341d484b9042a087c3828a76801301ec0f48bbf17a207f40f784b50c121b8436f87010e1a00241ed86af1abe310c10a8a6703be015413c83a9175e123c24b84f10b6101560f4800903ee0f6a004c07b03d22efc5e881fd0c121b7c386835d03de08140ef800913de33dc5ed8b211776299c4748a53042a099c296890b09e2153a004c20503be01ec0f48bbf17a207f430486e50d3a1a5436d835d096a07bc11180f111d2356c5338009009e1b9c52a805501a606dc59d8b1509a2294a02ac027060607a410381b90486070a004c1e91ab6299c004820703861b9c02a8a55000e21e40ee86d8848721e4529400980120152078c35d096a099c0a680f0844708140ef807b03d22efc5e881fd0c121b9435381ef07520e441d38a6714ba298c2648d5b0a72071c47480110cce14c40db420580f607a45df8bd103fa1824372869d0db612d40f784cd194225b413c820514be034c10388e9029a0ae44564207842a009c1818227043e299c52983a90372013c68b420580f6))) (q (q (ReplayFast.packedGroup 6 0x320c10380ff16c20aa2084c4dd11e102be006805b83622052006c05b0cee15f425f85fd125200840988215001a18e4311887b0242123c1a0870f015e0fbc67984f2815f1b8c4628317156a28e408489fc801b24a4006822a812b21ec0b4400d8192004400789290cee06c425f85fd067224344f48c97015e077c00684730b3e0b541f8405b80b6065402d863502262b6c55b8095022618d456d805b0c6e2aa404581a1022902561d380951411045600a80f70146054a02dc113022a04dc31b811300b618d42628aa91aca07246b4801102f608fc504811718da177205ec041017a1eba0e5c1cb001e174a0eec0410e65075e62f86ea828305044a241b9802a10aa0d5c267146503c607889a0834f09dc395401f803e075c4d141a5804e0fe20d1c41b05f1063e261818e833f132c0cf40b3884202ca0cec65d08ed066601284008313086c388409b84321c6200bc0170135021e1318cf08107020c3b880870eb902fe05f83cd104d060e089844682d7060c0b58189130205da0c4c1b102ed060e045816b02ee13040d88183152a04945e18973170e107c3d68d370f0e050a0c1c193011606bc5e18b8682ef05ac0898589008225d4663416f8f32138a0b5c8290082046428b851106ce0dc4260812517861bc42ba83bc8233046419b860482cf08fc0b34169847e03da0b3c17b01ed05961998a048287050c3d34163802a0b8a035c06b15962b4c1f98ab482bf15bc2b5856d110a1cfa02ac04100a9056e1e0827a8227044c4b54097876e025c06d8b24822304442a840678cba019c1df415994d631aa05bc365016d052e1b28882828b010438940b381ba02ca088c6e50d2a059a042c4c309ba0442041c083010a177209dcae115ca179456b4137848a16f44d3402f808200bc09240ad804612c41b180ac826b2a8454e838f155504860f681108233130460e411382ae2552088c51f03621462084c69b177a053c1d582d2809f013c0dc41018202041e01a8124820306c45d040458082011207fc235043e0bf207ec1b10b1103de07e80f7020e03fc3dd81010fd61724045875902121f541e387e70ada069c14a84ed1361041e08087eb089e03da07fc0fd15e61f5407f80f702021fac2e481a3089e17bc337860b0da61c842f884ed0b5a0f7423680a105d903fe07f87d501ee2bcc3dd82930f8903fe07f80f6820304040834109832603f207bc0fd02121f9c04587590fe203dc1e987dc81ef15b407b873a8213022c1e38758820f1f7402083d30eb1040608080410eb2041c1eb87ee820f34dc08381a506d606c45d3410798be01043ac810f078e313c3f3410180821d6419883c70fcd03fe14887c481fb1fbc02083d70eb103e6270845308922352072c5930311031e1338265068202dc2f280c7177e07a44aa8b4b0afe13dc384869300022f540e789ee818f0d0405b825f04ca13b44fc89f706d60e644f740b783de031a059c035002a0412057c4bf0cee09f461740a980821d9204ec9770b3a044a04ac08b0ac2011203ec33b1472101c5594071861a0bba022c015014500660388639015201f400c809d13e5006603885c30b8a01142cf827100661dd400c875a80fb01f416b8d85165501f603885c5012901c600c807d008a0dbc2cf8071194101f62cf82d704a2004c4c7804500fa12fc1b7407d8b3e0b5c12680450ae6171a022c07d015e041c31c86230c6e01f41428159133a17045e280b30b3e18bc057894f05ee0b5c58a8045055a0e4c47688a0816701f405780b305ae041a059c6370032167c03e85c10c5e188c057894f05ee18e41428b15144a011446c40af8b3e02ba03ec59f00fa02be67c824f05ae004c5ef40a9803210b204ec2d7024101f62cf809d099a01f42e3409d8032167c26685c7013a0b5c6c2886c813b133404acc87165501f626681c318862efc43640458c7218bc2cf8251144a011200cc62f00fa188c00c827902410066265859f00fa094400982f70646093458a86f90032215c1b680950b3e01f41288013049a3614311862f03da132c1938b2b172902562cf807d1b0a132c31786230eea09e4092407d85ae255203ac72f0f6e0a440ce40718a2e33c2026c4bf03da1472006c00d03c5011600d838508be127c09d40338c5e188c0c84015806600546b48045006600546b2832c808b00cc00a8639008a06ac6b28118808b00cc6b480148067010c1708015008206ac0198045009a19b40bd822b030607843168ca3054a052c2b78542809b027417082e7008b010c0198015008204043798ca3008a03fc07c8101009a0b8400a822b099a310c0ac880f00e21fcc0848213016e059429d807c80e308ac0d5801705d2080461487ec80670134019836f002a16f4021804d0cea01042e0897f1669010e2b08232802b010400a82e1009a01d4057801501ca0b840268075008213fc3008ac4802b01c4059801502de0394021809480e300540728d5717fa02a409a4043990e128424f807112650056059847b08f2039402080fd002a18ec55e8261008604441f5801316ad04464aa8a4a808721a41eb877a802b03940218605002a044416c820b016611ec1f0816902e2039409b404382b6005408882d9041602cc0b481710086145c0a2415b808203f459a414581ca11ec1f0813780860b7c0a2846109ae1dbc141411181ca098427f81110986) (ReplayFast.packedGroup 6 0x31240768ab9148a26d4372869d0d2a276401281f306560794505821500b200a40038add011a18e4555400380f603b455c8125148a01b404e811903e62a2c0018a0b02422f6c57281b91555000e09289d900f601b404e8119151607cc62480ed157229144da86e50d3a02240318a790dce079410a821f000605345554089948a01ec55c89d9004a022410a86e703c9027603d8c4901da13b455c89d914ce001437d407b824a29144ec8021028e073c5708ae514ce02dc56b406d9572243c0d4806180620054037403f95720d1c01f8ae5097605fa01fc03f068e009c56b834f06861a3c34a848d0d061b9467586d7086a29140598ace80b700f46248ab901da0d0a02ac04d03090026004817480932b5455989d5034a2982004c0e316b6038c5df80a100b6002403683c88013064c03d80e3177e02e403080490116015438b851100f6038c004823f00c22efc03680a100aa00342848ba1015e24ac11e830f1496003c15b8243013a05a205cc06101cd01ee0c980b902d601ec080836e81730184036805b01c6028447381af123601ee03680e3087e0f3c073406d8cee01b403d80e3177e039c05c8049809200341b740b980f6038c05c8381093e076c30c84a9019e08f412985c6819f039c03d80e301720e0424f81c7001e076c0c98bbf08ba180c2d040b981c62efc0088ba106de039a03dc0b9019e038c143815f0202039c421828701c61ecc60f8125187a01ec0f140cf81c62efa05cc0e30875029e00a8172813b038c091406f80de027a043c2b30496082c43c81c303aa058a026c019010e04dc27f804d01720d32043c04d0032010c098404d8032010c59186130c1a2c04488860f0d5a1c9402189290986065c0aa80cf0d32284200cc6750b8617040d3804d0032010c04386430572184439284dd013a156c4ce806a810f00640068125003206342f9815b006616f42e087990cea188c0f680a7008601340d385c3002a2c4401a80b108d217ac03540198032170404381c7009a19d4153804317a6190a00cc5c1010e07240e385bd0b86005433a80190c4604e458882a703f630640f38bc303b104e62e080870616071a043c0350072013403e81a6809b16f42e0817b027219d43108141009a18e4043863507ce2ce407e414182721704094814103160dba09cc187031615da043c5bd0b82021c3ba82f7025d021e31c862104460c043108223024a188433a81d30446253c31c85c3002a04e4588818b17820af41b786210cea06442e785cd03a6088c31a85c3002a111404381b2834f170c0c681590796022a0c6c5bd0b8205ee3ba817b0319043608681a6831b02841004117831a045a0a5c5e5029506e601681b8828f04dc0a3423f81420a6211ec0a1170106060c088b0804304dc01041b5814206d2106c00d05c904e606d82cc80531044014401b803604e20f7c25f059103d612f80f4829707bc0a540f784be0fea041c4b90631015602180548103020c07b883901020832062c25d0189010e0218137172d08261b983c2819f08ac0678c82821f043c62f8c4e819f0044064407b806a221c00d807a810f16f42e086390412033c04389070d5500ee29d803a84770dac0c3423988aa2b6211bcabb074a2b7a020c0410cf901d602080748107010404141438082050a11ac041087106be02081ae846701042d7422d80821cd210cc0410f05084e0208762842301043d7420d80821e9a104c94916a5081e2bf82d0840b130c28d42018cf625fa0fec0a10ac903be01680ef16ce1b8418e86f715c1068610f81a083ef00d407f405b80b605d20f2cca115c90186050806081fb0f7c07e40a38082089405141e19a7a0e5c2958c9083bf010466341cb87520b6a0e2c3f70115014e029832e834321e40e44197806203220c2cca3054905d60508588823307cc0e540fd80821e72071c0a101f9037e09b84c9044e306a058c0df023a02c437880df023a18141b38041030a2fdc1de837081bf077c09281a10232005406f8bc306ce130402089a504ea10a459e837081bf037c01b8015032e038c06f818b0852107c30284c1038a038c06f842917ee18140208367061a0dc2071c18b01be0a8440885a7026e129c254817481bf062c62f8a2101c6049409b80df094e12845ae40e39442038a0c5c18b03bf0a9c5df418b83163404092418b8c0a108c265818a805700ac24441db86fa0dfc24f853c8373096c1c641798af611f2001c1790005015e0f78056813b173c04e41b38d562f4c10240b1864a00dc05886048363185434f41a18de218120cac8e304ca09645194141801a0492070c5570281033e4a481da819b15c437540998b360af204ac0410371003625f8095135607e44b684ed0019025638b81f90bfa026415d84bf12da04dc4d580cd019e025204cc71703f2317c4d585fd053e064c14d81b3019e2404586809918ee15ec0704183808234a20bdc8b903a505a658a877682b72524019415980821ec41e6808a826f028409b818682a7135416741378082060a098c67501722bfa045c131026e022c036815a826f19dc098c041116d01f619d807d156904b61ae8b7e824313344b64117825a0ed419f411582b22bc207fc015032d02be494856101fe2eac0d884ed177e02ba07fc92908a206c44cb86770ac203242618403102a0044009877502421b3c26d822b0c26)) (q (ReplayFast.packedGroup 6 0x1a44f7402b805e00242a4802b00a600c402d84b100be018c1d18a0d02ca0e24103835f059603f450183f502b210944f689b9018e0662031c3a30062281202fc9990055016e1688053805615241d1803107120b2c5018d0113da26e40128a05007205f4064899113fe27e4506826501c900ae1d180310055011e0188177026e000c0498ae31412275c0118039008e290c0298adb0756053c209818901ea29dc54481a10c89014e0238a4313ae00c4504816102ee073c532803d12aa08540188a0900462b8c09b80030126078456182cb15aa2b3407b830901a619cc55482d115121a5c0278a76808f133c6118ad5090a2b6a018c01712a900b6089857f000500ae1cf8a06805300a401586af17fa07fa015c0090056061c0148955175a1aba015c029002a0fb4015802d01022ff43a2402d941a28144aa86af17fa27f40f48a090e5a26e2015c3ed13f202045fe88d2805300244aa802104d1009e00481de804304942308021032e04dc218890f0115008600480c9002600840fc84c30022003c5c4802709ba0a841024027801216a424d833d0dda061c2d082f703ad00860158029004e0bc40ca8bf9125612ec49480210abe085417983a90dbe1c340168705146100b612f89c9039629b2015c355024a0024261834103f2042428e40298052014c08f800b80522aec0298ae3096a00ac0168261004e2ab409b8119000629a40058017006205144ed8ac7007a0e3c1a1400b80062b8c5238abb096a283405a82f3043a053436f83950136002c02f806514f62b1c2a2831f01dd00b6016802f8086000a016c047005600a455d8a47005a2f6c051802f03e605c44ed8a69046e202c30e402d94f614b42a48abb005a26b405a8688808f291c0278a8d04ae011c54d404f843e021a023c02b00522aec0298ae3096a04dc00189db009e29a401e8343008e02d2027c9db043e00ac0148abb00a62b8c25a8a4703e602445d48387023207045068273045e004449a8191009e018a015c0291576014c57184b5148e00b40f4800500b6009c5468bdb1ab6095c0688a0d00062a6c1d489db0056087c64f81c1175208bc0088273126a0644027846101dd013e0138a47029e18cc280402b8006283417986db07520c0c4d68a7b009e00aa02dc053000a2b8c08c8a9b03e2276a029c0291576291c26189db00a625b45ad8a0d042a08e402d80b505e6072c3728a7b08c21a9c34e821f02da2ab202dc0030042089c130405393b600a455d81e903f207d41308c2114d200f402988710086000c0558ad880a7276c534803d0986014c00182270a7207f2029ca0d13b62aec25c86b68053291c02d84c113b6009401c8bbf12aa03240f481f5002e098454d8a69141a089c10f8029007a29ec416805280b7291c4ed8bbf03d22b8c0218ad900b6000c049806914d2073c092406986ca135401e81ad09e9016e46981cf13b601845718ad906ca291c002804300060094049857f0519012e034846100961aac02d406983e6234a025c00908c2056446981370006012c274826f042615fc1ea83c480c7161456c406194c20eb4534405b86d6207202bc009030d005e00b80150306015c00482bf12da205424e81e3000a02a200bc009045208940188017037e0054037809f00d204bc02d86ea80bb0024099405b848e0bda02bc017044200c403982030f2901363a78547095900fe004812e804f268407881ab1519005e1128027009a005426680310b8e1bcc2ce801708fa00fa00bc015002e027a01fc057056a00fa02bc06100ba08a4475808a807f0f8403e4027802a088401882250452009c3228b5309fe017403782bf011604d409e800902b205e41eb8232804f0f8415a8460800f08744dc400393b2000c02d86f10006016c2668007004e2b8402b8d0d007e2a6202dc007004e04ea02bc027000a299c570806d00b500fe2f68ad6800f000c15a8a0b0046009c5708007007e2ae40368c4908b61b843808063153207c4167849500f62b9402b8a8b014a07da02bc07b00ae2b9203dc02715c200fc55c806d00c62a640f88003056a282c6b28215039a04fa031c03f00da2ae400182b51416008c01a802715c2001c0318ae518860ca40f4815314cd018e01f806d004e2b8455c845b0dba1a14003841714ce0464545805795ae16540138ae1007e01b455c845b0dc21c0462484090b6100fe00182b51416009c570803f1532073c0a38a6715ca2b5c0e68056807f009c140817680530a04013800303f604a2013c027000601b426782b51846282c1d08adc804f0024003800300522ae401380211532055453381eb007e07dc1f7861c807f002400380270052008454c815514ce07ac01f8abf010a000c15a8a0b1516090413680c10431009e00182b5004e008454c4027839a00a455c8007004e018c1f783170dca1a540018ad7000201ec0f48c4315c901ee0018111162e299a031c02915ae0da400480291572000c04583f308122b3c5728d1b066204ba014c0030982308c56e848515ad001e14b8ab90682000c065815115c1000e092800300422b82001c07b00da01ec07684ed157204944ec80030256001c545811914ce001430e400780f603b455c8a4500061b9c57240038006276400381e902420732003c07b189203b455c8a45136a1b9434a89d9004a001c533803d0259001e09285ad00f6) (q (ReplayFast.packedGroup 6 0x6401281570006049406d88df000e042c3a1802c8007002c00688df03d2055c00c8025002e00141a089cb00062a440098a57097216ea004c00b00120036006800b801e002c01d836e801f002c1858bbf06dd002e005828102ee0dba005c01b001606f40df81e9002e055c009800f002a2a5400e81490022030c07c401d8016006c0078a9502ae005c00981e9002210a41b74011952e2a6c0bb83151521003e092800b82ae006c0f980170016003c5d68003004e00440b28061003e02b44ed400b80360a740df801702ae2eb41b68053001600741f0842302cd00761f086230c5e00fc2df801c8017055c00b801b175a000c0f9805d0682002c013801f82ca018402385e5015a275200ec10f05ee0952008c005008d003600680050e2e004200dcbbf0035006628b850d0ea50046010805c801300240838ba10a2e015a004cbc30022130c0044011898608940028369007e0cc4008804300320094451898d0061006654a88d717aa050a008c00506d204945e18015007e12a40028331019a0dec1bc822d00220a2c6b0808b08fa328c1ab4005935600044c6896b177e145c00289ab06ce00545e18125006e269469b8019152a007410880bd01fe2f5466783bd033a308200ec96b135604940218367098200fc0388115084a1d1a00cc96b13562efc5e1851706ce00b401883bd0cba07d432c400580722e844b583e10086000401c800506ce130444f89a50de210940708097007d004e01588d6802323ec3ec4007800a06fc0de81d0800b005c115400180320854022821500022ff410a800112520492000c215009200a409b895500060d54003826b05420a741588ca10d5e07040e1801508c22f2c008805100020874002811904e60f14093873d11de090c219802f046a13c40254005805204dc00182150092001c14e8ca10d5e070c0288001043a0a8400280230bf602fa003c029042a255409b8035000e35942668ca11796317c0e482a7054600440098b47003e058c1608c5f042a00f403c820f1152328c019801d00ce00fa01eccb7121e0dbc020401f842a225c4e2852501322842003c215005200d4002895506aa04dc00180490b6a007c462846100462064003831b009a1b945c4869508620164017803d0a9a016c52c4023800a00a409b8003042a25540248023009a013c5cd89ad16a200041d48314809b118446285b5000a0d5400183c5009a015453480610a660bd202ac31b0dba1a144be854d00aa18740f789da809b272461c861d14a900d60f98ba8804729cc55d89cf156e28e40278c251501007e10a802912aa0d5409b8049006a1abc5ac811b023a321c0f4849f00be007c4fe8abb139e296c55b8023007a2fac0a5401f83d2007c4d68b510e5a2d8a00fc215121e0aac047815d003e037407d804d0115017e0f481371032243c02d80d48053049410a8d6511a61814014877e809b10242254049940a018c06f800315aa12c44ea80650682012454a81f1009a05dc4698ad9156609240cd82f3092a1b843808b410b660fbc20283fd08c209640fb81a31505013610a8ba4809301941a08a0513aa008c03180df0006086c53a8ad5042a25545598249009e0c0c1798a850db61b8c0dd804915b235946508a3f03e603440268a60809306ec10a895515660c0c56a84b10b2a1b9c51f8b5914c2017c0244065940a08544aa8355014d018e5028b1b154a000c10b81b514e9017e26a854b0d15001e00389cc80b7000c10e8c5d062a283202aca4714860c5451c4001842a24a400040538056243a026c083007a01fa004c00904110106004886080770024058403180120102017c00902b100b60048074804b00240c7401b80120c4a00cc00903b9003e04a8015026e00d42668d650032003c21386390c5a04143798ca30456015408e80d70462006a007c009001a003c2668019004a171c214823a804b04dc0068035065213346b2800f004a006405980150502129c254859b0b7e2c440d8802d0c5e1bc41b588f100d60314238402d801200d400a85bf020a047406b8d650b3e03640a4859b095204dc3e780bb025d009616e81810cf2166c01d400f826e003c016802f0b7e133417b80251aca046c08e87d9036e0aac03b822b009a1394019402f80120cd40c3402d801e10a46218bad01cd0096007800914d604ba007c0191aca310c2668035002a04dc0a481f7020a030c3798ca3023a0a7406c80d705121d3c5cf811700661f3a000ca05141226e40078001000a27bc02d80b70d2a2834372860913fa00c40898a03000612c401785df033d003e20589fd004a003c0bb40259412102c4fe8113000612c44dc8365004a00144f7802d0519003e20581cf13f900060048053140626e4504805f000210740168158800316742668a0513720d944fe84b5000227e419481f30232003c57a816f13ee0344605825b006627ea000c02506421b7434286e50d2a12d41b281f110d60f5c000405f940a28241b28025141a059461289f7023227e40bb826503e20bd44fe405380a6073c0bb405393fa282450280e9118a0c8436d86e10e02014c50686e50d2a1a9c341812501a60f645028a09137225e407989ff00b607cc08c86ff0882314465089f7041a096c4fd405b941200144f7803d01d5014e5028593020500c60188a07090a2812018c42300560714502402f9372) (ReplayFast.packedGroup 1 0x100ae00344c6800b001a00640018025000a304401840058016003400c8025024a036c002810d19790016005800d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18971 : (runProg 6 (evenMask 217) (s18971,get4 s18971 0) p18971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h48 h68 h76 h82 h88 h90 h102 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u104 := (R u40 Z2030 40)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s18971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5199 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1052,(R (R Z6951 u24 24) u88 88),Z1052,Z1052⟩,Z2146,Z3119⟩,⟨⟨Z261,(R Z5654 u102 102),Z261,Z261⟩,⟨Z1394,(R (R Z7491 u24 24) u88 88),Z1394,Z1394⟩,(R u127 (R u79 Z2446 79) 127),Z3317⟩,⟨⟨(R u76 Z498 76),Z6108,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1659,Z7746,Z1659,Z1659⟩,Z2681,Z3767⟩,⟨⟨(R u79 Z742 79),Z6548,(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z1920 u102 102),Z2886,Z4827⟩⟩,⟨⟨⟨Z35,Z5275,Z35,Z35⟩,⟨(R u82 Z1108 82),Z6997,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2172,(R u126 Z3209 126)⟩,⟨⟨(R Z296 u102 102),(R Z5754 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u76 Z1430 76),(R (R Z7514 u24 24) u88 88),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u113 Z2527 113),Z3413⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z6260,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R Z1760 u102 102),Z7852,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2698,Z3860⟩,⟨⟨(R u15 Z761 15),(R Z6656 u108 108),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u40 Z1939 40),(R u113 Z2952 113),(R Z4869 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5471,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1260,(R (R Z7091 u24 24) u88 88),Z1260,Z1260⟩,(R Z2237 u108 108),(R u126 Z3226 126)⟩,⟨⟨(R u40 Z366 40),(R Z5789 u102 102),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1499,(R (R (R Z7541 u24 24) u88 88) u108 108),Z1499,Z1499⟩,(R u113 Z2570 113),Z3543⟩,⟨⟨(R u79 Z660 79),(R (R Z6354 u24 24) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1818,(R u113 Z2743 113),(R Z4556 u102 102)⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R (R Z6734 u24 24) u68 68) u88 88),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,(R u48 (R u40 Z2032 40) 48),(R u126 Z3002 126),Z5085⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5556 u90 90) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1300,(R (R (R Z7315 u24 24) u88 88) u108 108),Z1300,Z1300⟩,Z2339,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z447 65),Z5835,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u126 Z1546 126),(R (R Z7564 u24 24) u88 88),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u113 Z2632 113),Z3637⟩,⟨⟨Z708,(R (R Z6393 u24 24) u88 88),Z708,Z708⟩,(R u40 Z1836 40),(R u126 Z2794 126),Z4776⟩,⟨⟨(R Z965 u81 81),(R (R Z6843 u68 68) u108 108),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2108,Z3079,Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5225 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1063,(R (R Z6956 u24 24) u88 88),Z1063,Z1063⟩,Z2150,(R Z3123 u108 108)⟩,⟨⟨Z270,Z5669,Z270,Z270⟩,⟨Z1399,(R (R Z7498 u24 24) u88 88),Z1399,Z1399⟩,(R u48 Z2467 48),Z3326⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6120,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7759 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2685,Z3799⟩,⟨⟨(R u79 Z746 79),Z6568,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u40 Z1927 40),(R (R Z2908 u88 88) u104 104),(R Z4840 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5301,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1121 82),(R Z7029 u108 108),(R u82 Z1121 82),(R u82 Z1121 82)⟩,Z2182,(R u126 Z3213 126)⟩,⟨⟨(R u15 Z308 15),Z5762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1442 u90 90),(R (R Z7519 u24 24) u88 88),(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u113 Z2534 113),Z3430⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z6292,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,Z1765,(R u49 Z2705 49),Z3868⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z6676 u108 108),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,Z1943,(R u113 Z2958 113),Z4876⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5522 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,Z7131,Z1280,Z1280⟩,(R u48 Z2243 48),(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5796 u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1503,(R (R (R Z7552 u24 24) u88 88) u108 108),Z1503,Z1503⟩,(R u113 (R u82 Z2574 82) 113),Z3566⟩,⟨⟨Z679,(R (R Z6364 u24 24) u88 88),Z679,Z679⟩,(R u40 Z1823 40),Z2753,(R Z4593 u102 102)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R (R Z6793 u24 24) u68 68) u88 88),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,(R u48 (R u40 Z2041 40) 48),(R u63 Z3024 63),(R Z5112 u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5569 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1311,(R (R Z7319 u24 24) u88 88),Z1311,Z1311⟩,Z2345,(R u127 Z3263 127)⟩,⟨⟨Z459,Z5855,Z459,Z459⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7633,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2636 113),Z3644⟩,⟨⟨Z713,(R (R Z6400 u24 24) u88 88),Z713,Z713⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),(R u127 Z2834 127),(R Z4785 u90 90)⟩,⟨⟨Z970,(R (R Z6876 u68 68) u108 108),Z970,Z970⟩,Z2133,Z3087,(R Z5158 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5245,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1074 u81 81),Z6972,(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2154,(R u127 (R u126 Z3153 126) 127)⟩,⟨⟨Z275,Z5714,Z275,Z275⟩,⟨Z1407,(R (R Z7502 u24 24) u88 88),Z1407,Z1407⟩,(R u49 Z2511 49),Z3352⟩,⟨⟨(R u79 Z550 79),Z6148,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7764,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2690,Z3817⟩,⟨⟨(R u79 Z750 79),Z6596,(R u79 Z750 79),(R u79 Z750 79)⟩,Z1931,Z2912,Z4852⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5366,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1171,(R (R Z7068 u24 24) u88 88),Z1171,Z1171⟩,(R Z2186 u108 108),(R u126 Z3217 126)⟩,⟨⟨(R u79 Z335 79),Z5769,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1470,(R (R Z7525 u24 24) u88 88),Z1470,Z1470⟩,(R u49 Z2542 49),Z3465⟩,⟨⟨(R u79 Z645 79),Z6316,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1796,(R u49 Z2717 49),Z3886⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6696,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z1989,(R Z2986 u62 62),Z4886⟩⟩,⟨⟨⟨Z160,(R Z5532 u90 90),Z160,Z160⟩,⟨(R (R Z1286 u81 81) u90 90),Z7159,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u48 Z2253 48),(R u127 Z3251 127)⟩,⟨⟨(R u1 Z414 1),(R Z5802 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1512,(R (R Z7556 u24 24) u88 88),Z1512,Z1512⟩,Z2594,Z3614⟩,⟨⟨Z690,(R (R Z6380 u24 24) u88 88),Z690,Z690⟩,Z1828,Z2776,Z4752⟩,⟨⟨Z941,(R (R (R Z6798 u24 24) u68 68) u88 88),Z941,Z941⟩,(R u48 (R u40 Z2047 40) 48),(R u127 Z3051 127),Z5136⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5606,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,(R (R Z7400 u24 24) u88 88),Z1371,Z1371⟩,(R u48 Z2352 48),(R u63 Z3273 63)⟩,⟨⟨(R Z482 u12 12),(R Z5960 u68 68),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7648,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2665,Z3668⟩,⟨⟨Z717,(R Z6432 u108 108),Z717,Z717⟩,Z1873,(R u127 Z2846 127),Z4797⟩,⟨⟨Z990,Z6920,Z990,Z990⟩,Z2137,Z3096,(R Z5163 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5266,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1085,Z6980,Z1085,Z1085⟩,Z2168,(R u127 Z3164 127)⟩,⟨⟨Z285,(R Z5723 u102 102),Z285,Z285⟩,⟨Z1425,(R (R Z7510 u24 24) u88 88),Z1425,Z1425⟩,(R u49 Z2521 49),Z3373⟩,⟨⟨(R u79 Z557 79),Z6168,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1735,(R Z7833 u108 108),Z1735,Z1735⟩,Z2694,Z3847⟩,⟨⟨(R u79 Z754 79),Z6616,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u40 Z1935 40),(R u113 Z2940 113),Z4860⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5388 u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1180 u88 88),(R (R Z7085 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2198,(R u126 Z3222 126)⟩,⟨⟨(R u79 Z344 79),Z5777,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1494,(R (R Z7529 u24 24) u88 88),Z1494,Z1494⟩,(R u49 Z2547 49),Z3524⟩,⟨⟨(R u79 Z656 79),Z6336,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1813,(R u113 Z2732 113),Z4152⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2025 u104 104),(R Z2990 u62 62),Z5060⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5542 u90 90) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1292,(R (R Z7309 u24 24) u88 88),Z1292,Z1292⟩,Z2303,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z437 65),(R Z5814 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨Z702,(R (R Z6388 u24 24) u88 88),Z702,Z702⟩,Z1832,(R u126 Z2781 126),(R Z4759 u102 102)⟩,⟨⟨Z950,(R (R (R Z6804 u24 24) u68 68) u88 88),Z950,Z950⟩,Z2083,(R u127 Z3062 127),Z5145⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5615,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,(R (R Z7409 u24 24) u88 88),Z1389,Z1389⟩,(R u126 Z2384 126),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u76 Z486 76),(R Z6016 u68 68),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1653 u88 88),Z7728,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2673,Z3758⟩,⟨⟨Z721,Z6492,Z721,Z721⟩,Z1911,(R u127 Z2852 127),(R (R Z4817 u90 90) u102 102)⟩,⟨⟨(R u82 Z1011 82),(R (R Z6947 u24 24) u88 88),(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z2141,Z3108,Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5213 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1053,(R (R Z6953 u24 24) u88 88),Z1053,Z1053⟩,Z2147,(R Z3120 u108 108)⟩,⟨⟨Z262,Z5656,Z262,Z262⟩,⟨Z1395,(R (R Z7495 u24 24) u88 88),Z1395,Z1395⟩,(R u127 (R u79 Z2447 79) 127),Z3318⟩,⟨⟨(R u76 Z500 76),Z6112,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7754 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2682,Z3773⟩,⟨⟨(R u79 Z743 79),(R Z6552 u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z1922 u102 102),Z2896,Z4828⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5277 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1109 82),Z6999,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z2179,(R u126 Z3210 126)⟩,⟨⟨(R Z297 u102 102),(R Z5755 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u76 Z1437 76),(R (R Z7516 u24 24) u88 88),(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u113 Z2528 113),Z3417⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z6276 u108 108),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,(R Z1761 u102 102),Z2699,Z3861⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z6660,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u40 Z1940 40),(R u113 Z2953 113),(R Z4870 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5510 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1273,(R (R Z7092 u24 24) u88 88),Z1273,Z1273⟩,(R Z2238 u108 108),(R u126 Z3227 126)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z5790 u102 102),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1500,(R (R Z7543 u24 24) u88 88),Z1500,Z1500⟩,(R u113 (R u82 Z2571 82) 113),Z3553⟩,⟨⟨Z669,(R (R Z6358 u24 24) u88 88),Z669,Z669⟩,(R u40 Z1819 40),(R u113 Z2744 113),Z4560⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R (R Z6765 u24 24) u68 68) u88 88),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,(R u48 (R u40 Z2035 40) 48),(R u126 Z3003 126),(R Z5105 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5557 u90 90) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1301,(R (R Z7316 u24 24) u88 88),Z1301,Z1301⟩,Z2342,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z449 65),Z5838,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1547 u90 90),(R (R Z7565 u24 24) u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u113 Z2633 113),Z3639⟩,⟨⟨Z709,(R (R Z6394 u24 24) u88 88),Z709,Z709⟩,(R u40 Z1837 40),(R u126 Z2797 126),Z4777⟩,⟨⟨(R Z966 u81 81),(R Z6846 u68 68),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2128,Z3082,Z5154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5235,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1070 u81 81),(R (R Z6957 u24 24) u88 88),(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2151,(R u63 Z3140 63)⟩,⟨⟨Z271,(R Z5678 u102 102),Z271,Z271⟩,⟨Z1401,(R (R Z7499 u24 24) u88 88),Z1401,Z1401⟩,(R u48 (R Z2477 u47 47) 48),Z3327⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6132,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7760 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2686,Z3810⟩,⟨⟨(R u79 Z747 79),Z6572,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u40 Z1928 40),(R (R Z2909 u88 88) u104 104),Z4842⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5331 u90 90) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u88 88),Z7032,(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R Z2183 u108 108),(R u126 Z3214 126)⟩,⟨⟨(R u79 Z328 79),Z5765,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1447,(R (R Z7520 u24 24) u88 88),Z1447,Z1447⟩,(R u113 Z2537 113),Z3454⟩,⟨⟨(R u15 Z621 15),(R (R Z6296 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1783,(R u49 Z2706 49),Z3881⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6680 u108 108),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z1944,Z2961,Z4880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5523 u90 90) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z7132 u108 108),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2245,(R u127 Z3248 127)⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z5797 u102 102),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1505,(R (R Z7553 u24 24) u88 88),Z1505,Z1505⟩,(R u113 Z2575 113),Z3587⟩,⟨⟨Z685,(R (R Z6366 u24 24) u88 88),Z685,Z685⟩,(R u40 Z1825 40),Z2757,(R Z4600 u102 102)⟩,⟨⟨Z917,(R (R (R Z6794 u24 24) u68 68) u88 88),Z917,Z917⟩,(R u48 (R u40 Z2044 40) 48),(R u127 Z3045 127),Z5128⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5598,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,Z7395,Z1341,Z1341⟩,Z2347,(R u63 Z3269 63)⟩,⟨⟨Z465,Z5914,Z465,Z465⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7635,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2645,Z3661⟩,⟨⟨Z714,Z6412,Z714,Z714⟩,(R (R Z1868 u68 68) u108 108),(R u127 Z2837 127),Z4789⟩,⟨⟨Z978,(R Z6881 u68 68),Z978,Z978⟩,Z2134,Z3088,(R Z5159 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5249 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u81 81),Z6974,(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2155,(R u127 (R u126 Z3154 126) 127)⟩,⟨⟨Z276,Z5715,Z276,Z276⟩,⟨Z1409,(R (R Z7506 u24 24) u88 88),Z1409,Z1409⟩,(R u49 Z2514 49),Z3357⟩,⟨⟨(R u79 Z551 79),(R Z6152 u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1712,Z7765,Z1712,Z1712⟩,Z2691,Z3823⟩,⟨⟨(R u79 Z751 79),Z6600,(R u79 Z751 79),(R u79 Z751 79)⟩,Z1932,(R u49 Z2920 49),Z4856⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5373 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),(R (R Z7082 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R Z2188 u108 108),(R u126 Z3219 126)⟩,⟨⟨(R u79 Z340 79),Z5771,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1478,(R (R (R Z7526 u24 24) u88 88) u108 108),Z1478,Z1478⟩,(R u49 Z2543 49),Z3498⟩,⟨⟨(R u79 Z646 79),Z6320,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1797,(R u49 Z2719 49),Z3934⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6700,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z1990,(R Z2987 u62 62),Z4887⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5533 u90 90) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1287 u81 81),(R (R Z7293 u24 24) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u48 Z2254 48),(R u127 Z3252 127)⟩,⟨⟨(R u1 Z415 1),(R Z5804 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1528,(R (R (R Z7557 u24 24) u88 88) u108 108),Z1528,Z1528⟩,(R u49 Z2597 49),Z3616⟩,⟨⟨Z691,(R (R (R Z6382 u24 24) u88 88) u108 108),Z691,Z691⟩,(R u40 Z1829 40),(R Z2777 u62 62),Z4756⟩,⟨⟨Z943,(R (R (R Z6800 u24 24) u68 68) u88 88),Z943,Z943⟩,(R u48 (R u40 Z2048 40) 48),(R u127 Z3056 127),Z5138⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5608 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,(R (R Z7401 u24 24) u88 88),Z1376,Z1376⟩,(R u48 Z2361 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5974 u24 24) u68 68) u88 88),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1627 u24 24),Z7650,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2670,Z3697⟩,⟨⟨Z718,Z6436,Z718,Z718⟩,Z1885,(R u127 Z2847 127),(R Z4813 u90 90)⟩,⟨⟨(R u82 Z998 82),Z6929,(R u82 Z998 82),(R u82 Z998 82)⟩,Z2138,Z3099,Z5170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5268 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,Z6990,Z1086,Z1086⟩,Z2169,(R u127 Z3165 127)⟩,⟨⟨Z287,Z5729,Z287,Z287⟩,⟨(R u76 Z1426 76),(R (R Z7511 u24 24) u88 88),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u49 Z2524 49),Z3378⟩,⟨⟨(R u76 Z594 76),Z6236,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1736,(R Z7836 u108 108),Z1736,Z1736⟩,Z2695,Z3848⟩,⟨⟨(R u79 Z755 79),Z6624,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u40 Z1936 40),(R u113 Z2943 113),Z4861⟩⟩,⟨⟨⟨Z88,Z5398,Z88,Z88⟩,⟨Z1235,(R (R Z7087 u24 24) u88 88),Z1235,Z1235⟩,Z2204,(R u126 Z3223 126)⟩,⟨⟨(R u79 Z346 79),Z5780,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1495,(R (R Z7530 u24 24) u88 88),Z1495,Z1495⟩,(R u49 Z2549 49),Z3536⟩,⟨⟨(R u79 Z657 79),Z6344,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1814,(R u113 Z2733 113),(R Z4384 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6719 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2027 u104 104),(R Z2991 u62 62),(R Z5064 u102 102)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5544 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1294,(R (R Z7310 u24 24) u88 88),Z1294,Z1294⟩,Z2304,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z440 65),Z5817,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1540,(R (R Z7561 u24 24) u88 88),Z1540,Z1540⟩,(R u113 Z2622 113),Z3632⟩,⟨⟨Z703,(R (R Z6389 u24 24) u88 88),Z703,Z703⟩,Z1833,Z2783,Z4761⟩,⟨⟨Z951,(R (R (R Z6805 u24 24) u68 68) u88 88),Z951,Z951⟩,Z2095,(R u127 Z3063 127),Z5146⟩⟩,⟨⟨⟨Z244,(R Z5623 u102 102),Z244,Z244⟩,⟨Z1390,(R (R Z7410 u24 24) u88 88),Z1390,Z1390⟩,(R u126 Z2393 126),(R u127 Z3295 127)⟩,⟨⟨(R u76 Z489 76),(R Z6028 u68 68),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1654 u88 88),Z7732,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2678,Z3762⟩,⟨⟨Z722,(R Z6516 u108 108),Z722,Z722⟩,Z1913,Z2855,(R Z4819 u90 90)⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R (R Z6948 u24 24) u88 88),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,Z2142,Z3110,Z5195⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5222 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1057,(R (R (R Z6954 u24 24) u88 88) u108 108),Z1057,Z1057⟩,Z2148,(R Z3121 u108 108)⟩,⟨⟨Z263,Z5660,Z263,Z263⟩,⟨Z1396,(R (R (R Z7496 u24 24) u88 88) u108 108),Z1396,Z1396⟩,(R u48 (R u40 Z2465 40) 48),Z3320⟩,⟨⟨(R Z510 u90 90),(R (R Z6114 u24 24) u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7755,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2683,Z3793⟩,⟨⟨(R u79 Z744 79),Z6556,(R u79 Z744 79),(R u79 Z744 79)⟩,Z1923,(R Z2906 u104 104),(R Z4829 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5282 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1119 82),Z7012,(R u82 Z1119 82),(R u82 Z1119 82)⟩,Z2180,(R u126 Z3211 126)⟩,⟨⟨(R Z298 u102 102),(R Z5758 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u76 Z1439 76),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u113 Z2530 113),Z3418⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z6280,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,Z1762,Z2700,Z3864⟩,⟨⟨(R u15 Z766 15),Z6668,(R u15 Z766 15),(R u15 Z766 15)⟩,Z1941,(R u113 Z2955 113),(R Z4873 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5511 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1274,(R (R Z7093 u24 24) u88 88),Z1274,Z1274⟩,(R Z2240 u108 108),(R u126 Z3228 126)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5793 u102 102),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1501,(R (R Z7544 u24 24) u88 88),Z1501,Z1501⟩,(R u113 Z2572 113),Z3557⟩,⟨⟨Z671,(R (R Z6360 u24 24) u88 88),Z671,Z671⟩,Z1821,(R u113 Z2745 113),Z4580⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z6777 u68 68),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,(R u48 (R u40 Z2038 40) 48),(R u126 Z3008 126),(R (R Z5106 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5563 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1304,(R (R Z7317 u24 24) u88 88),Z1304,Z1304⟩,Z2343,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z450 65),Z5841,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7566 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2634 113),Z3641⟩,⟨⟨Z710,(R (R Z6396 u24 24) u88 88),Z710,Z710⟩,Z1838,(R Z2802 u102 102),Z4781⟩,⟨⟨(R Z967 u81 81),(R (R Z6851 u68 68) u108 108),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2130,Z3085,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5236,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1071 u81 81),(R (R Z6958 u24 24) u88 88),(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z2152,(R u127 (R u126 Z3151 126) 127)⟩,⟨⟨Z272,(R Z5708 u102 102),Z272,Z272⟩,⟨Z1403,(R (R Z7500 u24 24) u88 88),Z1403,Z1403⟩,(R u49 Z2509 49),Z3328⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6136,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7761 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2687,Z3813⟩,⟨⟨(R u79 Z748 79),(R Z6584 u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z1929,(R (R Z2910 u88 88) u104 104),(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5333 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),Z7036,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R Z2184 u108 108),(R u126 Z3215 126)⟩,⟨⟨(R u79 Z331 79),Z5766,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1452,(R (R Z7521 u24 24) u88 88),Z1452,Z1452⟩,(R u113 (R Z2540 u81 81) 113),Z3456⟩,⟨⟨(R u15 Z622 15),Z6300,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1788,(R u49 Z2707 49),Z3884⟩,⟨⟨(R u79 Z786 79),(R Z6684 u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u40 Z1978 40),Z2965,Z4881⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5525 u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1283 u81 81) u90 90),Z7133,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u48 Z2247 48),(R u127 Z3249 127)⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z5799 u102 102),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1506,(R (R Z7554 u24 24) u88 88),Z1506,Z1506⟩,(R u113 (R u82 Z2576 82) 113),Z3589⟩,⟨⟨Z688,(R (R Z6370 u24 24) u88 88),Z688,Z688⟩,Z1826,Z2769,Z4628⟩,⟨⟨Z922,(R (R (R Z6795 u24 24) u68 68) u88 88),Z922,Z922⟩,(R u48 (R u40 Z2045 40) 48),(R u127 Z3049 127),(R Z5129 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5599 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R (R Z7398 u24 24) u88 88),Z1343,Z1343⟩,Z2348,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z478,(R Z5934 u108 108),Z478,Z478⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7637,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2647,Z3663⟩,⟨⟨Z715,Z6420,Z715,Z715⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R u127 Z2840 127),(R Z4790 u102 102)⟩,⟨⟨Z979,(R (R Z6887 u24 24) u88 88),Z979,Z979⟩,Z2135,Z3091,(R Z5160 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5258,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z6978,Z1076,Z1076⟩,Z2156,(R u127 Z3162 127)⟩,⟨⟨Z281,(R Z5717 u102 102),Z281,Z281⟩,⟨Z1412,(R (R (R Z7507 u24 24) u88 88) u108 108),Z1412,Z1412⟩,(R u49 Z2515 49),Z3359⟩,⟨⟨(R u79 Z555 79),Z6156,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1733,(R Z7788 u108 108),Z1733,Z1733⟩,Z2692,Z3830⟩,⟨⟨(R u79 Z752 79),Z6608,(R u79 Z752 79),(R u79 Z752 79)⟩,Z1933,(R u49 Z2921 49),Z4857⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5383 u102 102),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1177 u88 88),(R (R Z7083 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2191,(R u126 Z3220 126)⟩,⟨⟨(R u79 Z341 79),Z5772,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1481,(R (R Z7527 u24 24) u88 88),Z1481,Z1481⟩,(R u49 Z2544 49),Z3517⟩,⟨⟨(R u79 Z647 79),Z6328,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1798,(R u113 Z2727 113),Z4012⟩,⟨⟨(R u79 Z792 79),Z6712,(R u79 Z792 79),(R u79 Z792 79)⟩,Z2022,(R Z2988 u62 62),Z4892⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5535 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1289,(R (R Z7307 u24 24) u88 88),Z1289,Z1289⟩,(R u48 Z2259 48),(R u127 Z3253 127)⟩,⟨⟨(R u1 Z426 1),(R Z5805 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u126 Z1530 126),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u49 Z2598 49),Z3618⟩,⟨⟨Z692,(R (R (R Z6384 u24 24) u88 88) u108 108),Z692,Z692⟩,(R u40 Z1830 40),(R Z2778 u62 62),Z4757⟩,⟨⟨Z948,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z948,Z948⟩,(R u40 Z2049 40),(R u127 Z3057 127),(R Z5139 u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5611,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1377,(R (R (R Z7406 u24 24) u88 88) u108 108),Z1377,Z1377⟩,(R u48 Z2363 48),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z484,(R Z5992 u68 68),Z484,Z484⟩,⟨(R Z1630 u24 24),Z7665,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2671,Z3703⟩,⟨⟨Z719,Z6444,Z719,Z719⟩,Z1894,(R u127 Z2849 127),(R Z4815 u90 90)⟩,⟨⟨(R u82 Z1000 82),(R (R Z6932 u24 24) u88 88),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2139,Z3101,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5270,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,Z6993,Z1096,Z1096⟩,Z2170,(R u127 Z3166 127)⟩,⟨⟨Z290,Z5736,Z290,Z290⟩,⟨(R u76 Z1428 76),(R (R Z7512 u24 24) u88 88),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u113 Z2525 113),Z3380⟩,⟨⟨(R u76 Z603 76),(R (R Z6238 u24 24) u88 88),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1737,Z7839,Z1737,Z1737⟩,Z2696,Z3849⟩,⟨⟨(R u79 Z757 79),Z6628,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u40 Z1937 40),(R u113 Z2946 113),Z4865⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5464 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1236,(R (R Z7089 u24 24) u88 88),Z1236,Z1236⟩,Z2229,(R u126 Z3224 126)⟩,⟨⟨Z353,Z5781,Z353,Z353⟩,⟨Z1496,(R (R (R Z7534 u24 24) u88 88) u108 108),Z1496,Z1496⟩,(R u113 Z2568 113),Z3540⟩,⟨⟨(R u79 Z658 79),Z6348,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1815,(R u113 Z2738 113),Z4432⟩,⟨⟨(R u82 Z902 82),(R Z6728 u68 68),(R u82 Z902 82),(R u82 Z902 82)⟩,(R Z2028 u104 104),(R u126 Z2992 126),Z5078⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5548 u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1295,(R (R Z7312 u24 24) u88 88),Z1295,Z1295⟩,Z2326,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z441 65),Z5821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u126 Z1541 126),(R (R Z7562 u24 24) u88 88),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨Z704,(R (R Z6390 u24 24) u88 88),Z704,Z704⟩,Z1834,(R u126 Z2788 126),Z4766⟩,⟨⟨Z952,(R (R Z6834 u68 68) u108 108),Z952,Z952⟩,Z2096,Z3068,(R Z5148 u102 102)⟩⟩,⟨⟨⟨Z247,Z5636,Z247,Z247⟩,⟨Z1392,(R (R Z7489 u24 24) u88 88),Z1392,Z1392⟩,(R (R Z2396 u102 102) u112 112),(R u127 Z3297 127)⟩,⟨⟨Z492,(R (R Z6046 u24 24) u88 88),Z492,Z492⟩,⟨(R Z1656 u88 88),(R Z7736 u108 108),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2679,Z3763⟩,⟨⟨Z723,Z6536,Z723,Z723⟩,(R Z1918 u102 102),Z2859,(R Z4823 u90 90)⟩,⟨⟨Z1025,(R (R Z6949 u24 24) u88 88),Z1025,Z1025⟩,Z2144,Z3112,Z5196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5224 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1058,(R (R Z6955 u24 24) u88 88),Z1058,Z1058⟩,Z2149,(R Z3122 u108 108)⟩,⟨⟨Z267,Z5661,Z267,Z267⟩,⟨Z1398,(R (R Z7497 u24 24) u88 88),Z1398,Z1398⟩,(R u48 Z2466 48),Z3324⟩,⟨⟨(R Z536 u12 12),(R (R Z6116 u24 24) u88 88),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7758,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2684,Z3794⟩,⟨⟨(R u79 Z745 79),Z6564,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u40 Z1925 40),(R Z2907 u88 88),Z4836⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5283 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1120 82),Z7014,(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z2181,(R u126 Z3212 126)⟩,⟨⟨(R Z299 u102 102),(R Z5759 u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u76 Z1440 76),(R (R Z7518 u24 24) u88 88),(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R u113 Z2531 113),Z3420⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z6288,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,(R Z1763 u102 102),(R u49 Z2701 49),Z3866⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6672,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,Z1942,(R u113 Z2956 113),(R Z4874 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5514 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1277,(R (R Z7094 u24 24) u88 88),Z1277,Z1277⟩,Z2241,(R u126 Z3229 126)⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z5794 u102 102),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1502,(R (R Z7545 u24 24) u88 88),Z1502,Z1502⟩,(R u113 Z2573 113),Z3560⟩,⟨⟨Z676,(R (R Z6362 u24 24) u88 88),Z676,Z676⟩,Z1822,Z2750,(R Z4592 u102 102)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R Z6779 u24 24) u68 68) u88 88),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,(R u48 (R u40 Z2039 40) 48),(R Z3015 u90 90),(R Z5108 u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5564 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1307,(R (R Z7318 u24 24) u88 88),Z1307,Z1307⟩,Z2344,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z452 65),Z5845,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7567,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2635 113),Z3642⟩,⟨⟨Z712,(R (R Z6398 u24 24) u88 88),Z712,Z712⟩,Z1847,(R u63 Z2815 63),Z4782⟩,⟨⟨(R Z969 u81 81),(R (R Z6875 u68 68) u108 108),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2131,Z3086,(R Z5157 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5238 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u81 81),Z6969,(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2153,(R u127 (R u126 Z3152 126) 127)⟩,⟨⟨Z273,Z5710,Z273,Z273⟩,⟨Z1405,(R (R Z7501 u24 24) u88 88),Z1405,Z1405⟩,(R u49 Z2510 49),Z3351⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z6140,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7762 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2688,Z3816⟩,⟨⟨(R u79 Z749 79),Z6588,(R u79 Z749 79),(R u79 Z749 79)⟩,Z1930,(R (R Z2911 u88 88) u104 104),Z4851⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5356,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,(R (R Z7054 u24 24) u88 88),Z1168,Z1168⟩,(R Z2185 u108 108),(R u126 Z3216 126)⟩,⟨⟨(R u79 Z334 79),Z5768,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1464,(R (R Z7523 u24 24) u88 88),Z1464,Z1464⟩,Z2541,Z3460⟩,⟨⟨(R u15 Z634 15),Z6312,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1789,(R u49 Z2712 49),Z3885⟩,⟨⟨(R u79 Z787 79),(R Z6688 u108 108),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u40 Z1984 40),Z2981,Z4883⟩⟩,⟨⟨⟨Z147,(R Z5529 u90 90),Z147,Z147⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z7158 u108 108),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u48 Z2248 48),(R u127 Z3250 127)⟩,⟨⟨(R u1 Z408 1),(R Z5800 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1511,(R (R Z7555 u24 24) u88 88),Z1511,Z1511⟩,(R u113 (R u82 Z2577 82) 113),Z3613⟩,⟨⟨Z689,(R (R Z6372 u24 24) u88 88),Z689,Z689⟩,Z1827,(R Z2775 u62 62),Z4684⟩,⟨⟨Z940,(R (R (R Z6796 u24 24) u68 68) u88 88),Z940,Z940⟩,(R u40 Z2046 40),(R u127 Z3050 127),Z5135⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5601,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,(R (R Z7399 u24 24) u88 88),Z1369,Z1369⟩,(R u48 Z2350 48),(R u63 Z3271 63)⟩,⟨⟨(R Z481 u12 12),Z5950,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7639,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2652,Z3666⟩,⟨⟨Z716,Z6428,Z716,Z716⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),(R u127 Z2841 127),Z4796⟩,⟨⟨Z980,(R (R Z6918 u24 24) u88 88),Z980,Z980⟩,Z2136,Z3094,(R Z5162 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5259 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1084,Z6979,Z1084,Z1084⟩,Z2167,(R u127 Z3163 127)⟩,⟨⟨Z284,(R Z5722 u102 102),Z284,Z284⟩,⟨(R Z1418 u12 12),(R (R Z7509 u24 24) u88 88),(R Z1418 u12 12),(R Z1418 u12 12)⟩,(R u49 Z2518 49),Z3372⟩,⟨⟨(R u79 Z556 79),Z6164,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1734,Z7813,Z1734,Z1734⟩,Z2693,Z3842⟩,⟨⟨(R u79 Z753 79),(R Z6612 u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1934,(R u49 Z2932 49),(R Z4859 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5387 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1179 u88 88),(R (R Z7084 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2197,(R u126 Z3221 126)⟩,⟨⟨(R u79 Z343 79),Z5776,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1482,(R (R Z7528 u24 24) u88 88),Z1482,Z1482⟩,(R u49 Z2546 49),Z3521⟩,⟨⟨(R u79 Z648 79),(R Z6332 u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1812,(R u113 Z2731 113),Z4028⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6715 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2024 u104 104),Z2989,Z4901⟩⟩,⟨⟨⟨Z164,(R Z5539 u90 90),Z164,Z164⟩,⟨Z1291,(R (R Z7308 u24 24) u88 88),Z1291,Z1291⟩,Z2300,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z434 65),(R Z5809 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u49 Z2610 49),Z3619⟩,⟨⟨Z695,(R (R Z6386 u24 24) u88 88),Z695,Z695⟩,(R u40 Z1831 40),(R Z2779 u62 62),Z4758⟩,⟨⟨Z949,(R (R (R Z6803 u24 24) u68 68) u88 88),Z949,Z949⟩,(R u48 (R u40 Z2050 40) 48),(R u127 Z3061 127),Z5142⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5614,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,(R (R Z7408 u24 24) u88 88),Z1388,Z1388⟩,(R u126 Z2380 126),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R Z485 u12 12),(R (R Z6012 u68 68) u108 108),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1631 u24 24),(R Z7724 u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2672,Z3756⟩,⟨⟨Z720,Z6448,Z720,Z720⟩,Z1896,(R u127 Z2850 127),(R Z4816 u90 90)⟩,⟨⟨Z1005,(R (R Z6946 u24 24) u88 88),Z1005,Z1005⟩,Z2140,Z3106,Z5176⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5271,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1107 82),(R Z6996 u108 108),(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z2171,(R u126 Z3208 126)⟩,⟨⟨(R Z295 u102 102),(R Z5753 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1429,(R (R Z7513 u24 24) u88 88),Z1429,Z1429⟩,(R u113 Z2526 113),Z3412⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z6256,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R Z1759 u102 102),(R Z7845 u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2697,Z3854⟩,⟨⟨(R u15 Z760 15),(R Z6654 u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u40 Z1938 40),(R u113 Z2947 113),(R Z4868 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5467,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1259,(R (R (R Z7090 u24 24) u88 88) u108 108),Z1259,Z1259⟩,(R Z2236 u108 108),(R u126 Z3225 126)⟩,⟨⟨Z354,Z5786,Z354,Z354⟩,⟨Z1497,(R (R Z7537 u24 24) u88 88),Z1497,Z1497⟩,(R u113 Z2569 113),Z3542⟩,⟨⟨(R u79 Z659 79),(R (R Z6350 u24 24) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1817,(R u113 Z2739 113),Z4516⟩,⟨⟨(R u82 Z903 82),(R Z6729 u68 68),(R u82 Z903 82),(R u82 Z903 82)⟩,Z2029,(R u126 Z2997 126),(R Z5079 u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5552 u90 90) u102 102),Z194,Z194⟩,⟨Z1298,(R (R Z7314 u24 24) u88 88),Z1298,Z1298⟩,Z2330,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z446 65),Z5826,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u126 Z1542 126),(R (R Z7563 u24 24) u88 88),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u113 Z2624 113),Z3635⟩,⟨⟨Z707,(R (R Z6392 u24 24) u88 88),Z707,Z707⟩,(R u40 Z1835 40),Z2792,(R Z4775 u102 102)⟩,⟨⟨(R Z964 u81 81),(R Z6836 u68 68),(R Z964 u81 81),(R Z964 u81 81)⟩,Z2107,Z3071,Z5150⟩⟩,⟨⟨⟨Z250,Z5653,Z250,Z250⟩,⟨Z1393,(R (R Z7490 u24 24) u88 88),Z1393,Z1393⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3299 127)⟩,⟨⟨(R u76 Z496 76),(R (R Z6048 u24 24) u88 88),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1657 u88 88),Z7744,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2680,Z3765⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z6540,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R Z1919 u102 102),(R u40 Z2871 40),(R Z4824 u90 90)⟩,⟨⟨Z1048,(R (R Z6950 u24 24) u88 88),Z1048,Z1048⟩,Z2145,(R Z3118 u108 108),Z5197⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18971 ok18971)
